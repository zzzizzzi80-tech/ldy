// San11Release 8.1.0 c085e59e959780245a953a9918fde546a3b9a0b635c115fb5c29fb78fb438af2
// Self-contained Windows PowerShell 5.1 / .NET Framework utility.
// Up to 30 small brightness templates are stored locally. Close the console window to stop.
using System;
using System.Diagnostics;
using System.IO;
using System.Collections.Generic;
using System.Drawing;
using System.Drawing.Imaging;
using System.Text;
using System.Runtime.InteropServices;
using System.Windows.Forms;
using System.Threading;

public sealed class San11SpaceV3 : Form
{
    const int SPACE = 0x20, F8 = 0x77, LEFT = 1;
    const int WH_KEYBOARD_LL = 13, HC_ACTION = 0;
    const int DOWN = 0x100, UP = 0x101, SYS_DOWN = 0x104, SYS_UP = 0x105;
    const int DO_CLICK = 0x8000 + 41;
    const int MOUSE_DOWN = 0x201, MOUSE_UP = 0x202;
    const int NORMAL = 0, COORD = 1, BLOCK = 2;
    const uint PRESS = 2, RELEASE = 4;
    static readonly IntPtr BlockKey = new IntPtr(1);

    delegate bool WindowCallback(IntPtr hwnd, IntPtr data);
    delegate IntPtr KeyCallback(int code, IntPtr msg, IntPtr data);
    [StructLayout(LayoutKind.Sequential)]
    struct Bounds32 { public int x1, y1, x2, y2; }
    // MOUSEINPUT is the largest member of INPUT's union on both x86 and x64.
    [StructLayout(LayoutKind.Sequential)]
    struct MouseEvent {
        public int dx, dy;
        public uint data, flags, time;
        public UIntPtr extra;
    }
    [StructLayout(LayoutKind.Sequential)]
    struct Input { public uint type; public MouseEvent mouse; }

    [DllImport("user32.dll")] static extern bool EnumWindows(WindowCallback call, IntPtr data);
    [DllImport("user32.dll")] static extern bool IsWindowVisible(IntPtr hwnd);
    [DllImport("user32.dll", CharSet=CharSet.Unicode, ExactSpelling=true)] static extern int GetWindowTextW(IntPtr hwnd, StringBuilder s, int max);
    [DllImport("user32.dll")] static extern IntPtr GetForegroundWindow();
    [DllImport("user32.dll")] static extern uint GetWindowThreadProcessId(IntPtr hwnd, out uint pid);
    [DllImport("user32.dll")] static extern short GetAsyncKeyState(int key);
    [DllImport("user32.dll")] static extern bool GetCursorPos(out Point p);
    [DllImport("user32.dll")] static extern bool ScreenToClient(IntPtr h, ref Point p);
    [DllImport("user32.dll")] static extern bool GetClientRect(IntPtr h, out Bounds32 b);
    [DllImport("user32.dll")] static extern IntPtr WindowFromPoint(Point p);
    [DllImport("user32.dll")] static extern IntPtr GetAncestor(IntPtr h, uint flag);
    [DllImport("user32.dll", SetLastError=true)] static extern IntPtr SetWindowsHookExW(int type, KeyCallback call, IntPtr module, uint tid);
    [DllImport("user32.dll")] static extern bool UnhookWindowsHookEx(IntPtr h);
    [DllImport("user32.dll")] static extern IntPtr CallNextHookEx(IntPtr h, int code, IntPtr msg, IntPtr data);
    [DllImport("user32.dll", SetLastError=true)] static extern bool PostMessageW(IntPtr h, int m, IntPtr w, IntPtr l);
    [DllImport("user32.dll", SetLastError=true)] static extern uint SendInput(uint n, Input[] data, int size);
    [DllImport("kernel32.dll", CharSet=CharSet.Unicode, ExactSpelling=true)] static extern IntPtr GetModuleHandleW(string name);
    [DllImport("kernel32.dll")] static extern IntPtr GetConsoleWindow();
    [DllImport("kernel32.dll")] static extern IntPtr OpenProcess(uint access, bool inherit, uint id);
    [DllImport("kernel32.dll")] static extern bool CloseHandle(IntPtr handle);
    [DllImport("advapi32.dll")] static extern bool OpenProcessToken(IntPtr process, uint access, out IntPtr token);
    [DllImport("advapi32.dll")] static extern bool GetTokenInformation(IntPtr token, int info, out int elevated, int size, out int ret);

    static uint Pid(IntPtr h) {
        uint id;
        return h != IntPtr.Zero && GetWindowThreadProcessId(h, out id) != 0 ? id : 0u;
    }

    // Query only the elevation flag. No process memory, input log or file access.
    static int Elevation(uint id) {
        IntPtr proc = OpenProcess(0x1000, false, id);
        if (proc == IntPtr.Zero) return -1;
        IntPtr tok = IntPtr.Zero;
        try {
            if (!OpenProcessToken(proc, 8, out tok)) return -1;
            int value, length;
            return GetTokenInformation(tok, 20, out value, 4, out length) ? value : -1;
        } finally {
            if (tok != IntPtr.Zero) CloseHandle(tok);
            CloseHandle(proc);
        }
    }

    sealed class TargetWindow {
        public IntPtr h;
        public uint id;
        public string label;
        public override string ToString() { return label; }
    }

    // The hook and the Form run on one STA message loop. The callback only
    // checks the selected key, PID, foreground window, pointer and press/release state.
    // Clicking and UI updates happen after the hook returns.
    readonly KeyCallback callback;
    IntPtr hook = IntPtr.Zero, uiHandle = IntPtr.Zero;
    TargetWindow target;
    readonly uint myPid = (uint)Process.GetCurrentProcess().Id;
    int myLevel, level = -1, key = SPACE, mode = NORMAL;
    int presses, sent, failures, lastError;
    int sequence, waiting;
    IntPtr queuedRoot;
    Point queuedPoint;
    bool leftHeld;
    int releaseTries;
    readonly System.Windows.Forms.Timer pulse = new System.Windows.Forms.Timer();
    readonly System.Windows.Forms.Timer watch = new System.Windows.Forms.Timer();
    readonly Input[] pressData = MakeInput(PRESS), releaseData = MakeInput(RELEASE);
    static readonly int inputSize = Marshal.SizeOf(typeof(Input));

    static Input[] MakeInput(uint flags) {
        Input[] a = new Input[1];
        a[0].type = 0;
        a[0].mouse.flags = flags;
        return a;
    }

    const int SAVE_MARK = 0x8000 + 42, W = 48, H = 24;
    [DllImport("user32.dll")] static extern bool ClientToScreen(IntPtr h, ref Point p);
    class Mark {
        public int x,y;
        public byte[] pixels;
    }
    const int Limit = 30;
    List<Mark> marks = new List<Mark>();
    readonly bool[] functionHeld = new bool[3];
    readonly string folder = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "San11RewardClick");
    string DataFile { get { return Path.Combine(folder,"screens-v6.bin"); } }

    Mark ReadMark(BinaryReader reader) {
        Mark t=new Mark();
        t.x=reader.ReadInt32(); t.y=reader.ReadInt32(); t.pixels=reader.ReadBytes(W*H);
        if(t.pixels.Length!=W*H || !Similar(t.pixels,t.pixels)) throw new InvalidDataException();
        return t;
    }
    void LoadMarks() {
        if(File.Exists(DataFile)) {
            using(BinaryReader r=new BinaryReader(File.OpenRead(DataFile))) {
                int count=r.ReadInt32();
                if(count<0 || count>Limit || r.BaseStream.Length!=4+count*(8+W*H)) throw new InvalidDataException();
                for(int i=0;i<count;i++) marks.Add(ReadMark(r));
            }
        } else {
            for(int i=0;i<2;i++) {
                string f=Path.Combine(folder,"title-"+i+".bin");
                if(!File.Exists(f)) continue;
                try { using(BinaryReader r=new BinaryReader(File.OpenRead(f))) marks.Add(ReadMark(r)); }
                catch { Console.WriteLine("기존 등록 파일을 읽지 못했습니다. F"+(8+i)); }
            }
        }
        Console.WriteLine("저장된 화면  "+marks.Count+"/30");
    }
    void Commit(List<Mark> next) {
        Directory.CreateDirectory(folder);
        string tmp=DataFile+".tmp";
        using(BinaryWriter wr=new BinaryWriter(File.Create(tmp))) {
            wr.Write(next.Count);
            foreach(Mark t in next) { wr.Write(t.x); wr.Write(t.y); wr.Write(t.pixels); }
        }
        if(File.Exists(DataFile)) File.Replace(tmp,DataFile,null);
        else File.Move(tmp,DataFile);
        marks=next;
    }

    byte[] Sample(IntPtr h,int x,int y) {
        Bounds32 b;
        if (!OurGame(h) || GetForegroundWindow()!=h || !GetClientRect(h,out b) ||
            x<0 || y<0 || x>b.x2-W || y>b.y2-H) return null;
        Point p = new Point(x,y);
        if (!ClientToScreen(h,ref p) || GetAncestor(WindowFromPoint(new Point(p.X+W/2,p.Y+H/2)),2)!=h) return null;
        using (Bitmap image = new Bitmap(W,H)) {
            using (Graphics g = Graphics.FromImage(image))
                g.CopyFromScreen(p.X,p.Y,0,0,new Size(W,H),CopyPixelOperation.SourceCopy);
            byte[] buf = new byte[W*H];
            for (int j=0;j<H;j++) for(int i=0;i<W;i++) {
                Color c=image.GetPixel(i,j);
                buf[j*W+i]=(byte)((c.R*3+c.G*6+c.B)/10);
            }
            return buf;
        }
    }
    static bool Similar(byte[] a,byte[] b) {
        if (b==null) return false;
        int light=0, dark=0, mismatch=0, extra=0;
        for(int i=0;i<W*H;i++) {
            if(a[i]>=150) { light++; if(b[i]<115 || Math.Abs(a[i]-b[i])>65) mismatch++; }
            if(a[i]<100) { dark++; if(b[i]>160) extra++; }
        }
        return light>=18 && dark>=100 && mismatch*10<=light && extra*10<=light;
    }
    bool RewardVisible(IntPtr win) {
        if (marks.Count==0 || !OurGame(win) || win!=GetForegroundWindow()) return false;
        try {
            Bounds32 r;
            Point p=new Point(0,0);
            if (!GetClientRect(win,out r) || !ClientToScreen(win,ref p)) return false;
            int x=r.x2,y=r.y2,right=0,bottom=0;
            List<Mark> available=new List<Mark>();
            foreach(Mark t in marks) {
                if(t.x<0 || t.y<0 || t.x>r.x2-W || t.y>r.y2-H) continue;
                if(GetAncestor(WindowFromPoint(new Point(p.X+t.x+W/2,p.Y+t.y+H/2)),2)!=win) continue;
                available.Add(t);
                x=Math.Min(x,t.x); y=Math.Min(y,t.y);
                right=Math.Max(right,t.x+W); bottom=Math.Max(bottom,t.y+H);
            }
            if(available.Count==0) return false;
            // One transient screen read for all samples. No full frame goes to disk.
            using(Bitmap image=new Bitmap(right-x,bottom-y)) {
                using(Graphics g=Graphics.FromImage(image))
                    g.CopyFromScreen(p.X+x,p.Y+y,0,0,image.Size,CopyPixelOperation.SourceCopy);
                byte[] buf=new byte[W*H];
                foreach(Mark t in available) {
                    for(int j=0;j<H;j++) for(int i=0;i<W;i++) {
                        Color c=image.GetPixel(t.x-x+i,t.y-y+j);
                        buf[j*W+i]=(byte)((3*c.R+6*c.G+c.B)/10);
                    }
                    if(Similar(t.pixels,buf)) return GetForegroundWindow()==win;
                }
            }
        } catch { }
        return false;
    }
    void RegisterTitle(int index,IntPtr win) {
        if(!OurGame(win) || win!=GetForegroundWindow()) return;
        try {
            List<Mark> next=new List<Mark>(marks);
            string action;
            if(index==2) {
                next.Clear();
                action="전체 초기화";
            } else if(index==1) {
                if(next.Count==0) { Console.WriteLine("삭제할 등록이 없습니다."); return; }
                next.RemoveAt(next.Count-1);
                action="마지막 등록 삭제";
            } else {
                if(next.Count>=Limit) {
                    Console.WriteLine("30개 모두 등록됨. F9로 마지막 등록을 삭제할 수 있습니다.");
                    System.Media.SystemSounds.Hand.Play(); return;
                }
                Point p,client;
                if(!GetCursorPos(out p) || !Inside(win,p,out client)) return;
                Mark t=new Mark();
                t.x=client.X-W/2; t.y=client.Y-H/2;
                t.pixels=Sample(win,t.x,t.y);
                if(t.pixels==null || !Similar(t.pixels,t.pixels)) {
                    Console.WriteLine("고유한 밝은 제목 가운데에 커서를 놓고 F8을 누르세요.");
                    System.Media.SystemSounds.Hand.Play(); return;
                }
                foreach(Mark old in marks) {
                    if(old.x==t.x && old.y==t.y && Similar(old.pixels,t.pixels)) {
                        Console.WriteLine("이미 등록된 위치와 제목입니다."); return;
                    }
                }
                next.Add(t);
                action="화면 추가";
            }
            Commit(next);
            Console.WriteLine(action+" 완료  "+marks.Count+"/30");
            System.Media.SystemSounds.Asterisk.Play();
        } catch(Exception ex) {
            Console.WriteLine("등록 변경 실패  "+ex.Message);
            System.Media.SystemSounds.Hand.Play();
        }
    }

    // 0: pass, 1: swallow repeats and release, 2: first down, 3: block only.
    int held = 0;
    int Gate(bool down, bool inGame, bool blockOnly) {
        if (!down) {
            bool owned = held == 2;
            held = 0;
            return owned ? 1 : 0;
        }
        if (held == 1) return 0;
        if (held == 2) return 1;
        if (!inGame) { held = 1; return 0; }
        held = 2;
        return blockOnly ? 3 : 2;
    }

    bool OurGame(IntPtr window) {
        return target != null && Pid(window) == target.id && Pid(target.h) == target.id;
    }

    int returnKey;
    NotifyIcon tray;
    bool picking;
    string HotPath {get{return Path.Combine(folder,"map-hotkey.txt");}}
    static bool Allowed(int combo){
        int k=combo&65535;
        if((combo & ~0x7ffff)!=0 || (k>=119&&k<=122))return false;
        if(k==115 && (combo&(int)Keys.Alt)!=0)return false;
        return (k>=48&&k<=57)||(k>=65&&k<=90)||(k>=96&&k<=107)||(k>=109&&k<=135)
            ||(k>=33&&k<=40)||k==45||k==46||k==8||(k>=186&&k<=192)||(k>=219&&k<=222);
    }
    static int CurrentMods(){
        return (GetAsyncKeyState(16)<0?(int)Keys.Shift:0) |
               (GetAsyncKeyState(17)<0?(int)Keys.Control:0) |
               (GetAsyncKeyState(18)<0?(int)Keys.Alt:0);
    }
    static string KeyName(int combo){
        if(combo==0)return "미지정";
        return new KeysConverter().ConvertToString((Keys)combo);
    }
    sealed class KeyPicker : Form {
        public int chosen;
        Label value=new Label(),hint=new Label();
        Button save=new Button();
        public KeyPicker(int current){
            chosen=current;
            Text="삼국지11  |  지도 복귀 단축키";
            FormBorderStyle=FormBorderStyle.FixedDialog;
            StartPosition=FormStartPosition.CenterScreen;
            MaximizeBox=MinimizeBox=false;
            TopMost=true;
            Font=new Font("Malgun Gothic",10);
            ClientSize=new Size(460,238);
            Label title=new Label();
            title.Text="지도 복귀에 사용할 키를 눌러 주세요";
            title.SetBounds(20,16,420,28);
            value.SetBounds(20,52,420,54);
            value.TextAlign=ContentAlignment.MiddleCenter;
            value.BackColor=Color.FromArgb(25,48,72);
            value.ForeColor=Color.White;
            value.Font=new Font(Font.FontFamily,15,FontStyle.Bold);
            value.Text=KeyName(current);
            hint.SetBounds(20,117,420,57);
            hint.Text="예시   F2, Home, Ctrl + Q\r\n스페이스바와 F8~F11은 기존 기능에 사용합니다.";
            save.Text="저장";
            save.Enabled=current!=0;
            save.SetBounds(238,185,98,36);
            save.DialogResult=DialogResult.OK;
            Button cancel=new Button();
            cancel.Text="취소";
            cancel.SetBounds(344,185,96,36);
            cancel.DialogResult=DialogResult.Cancel;
            AcceptButton=save;CancelButton=cancel;
            Controls.AddRange(new Control[]{title,value,hint,save,cancel});
        }
        protected override bool ProcessCmdKey(ref Message msg,Keys data){
            int k=(int)(data&Keys.KeyCode);
            if(k==27||k==13||data==(Keys.Alt|Keys.F4))return base.ProcessCmdKey(ref msg,data);
            if(k==16||k==17||k==18)return true;
            if(!Allowed((int)data)){
                hint.Text="이 키는 사용할 수 없습니다. 다른 키를 눌러 주세요.";
                save.Enabled=false;
                return true;
            }
            chosen=(int)data;
            value.Text=KeyName(chosen);
            hint.Text="저장을 누르면 다음 실행부터도 이 키를 사용합니다.";
            save.Enabled=true;
            return true;
        }
    }
    void PickKey(){
        if(picking)return;
        picking=true;
        try{
            using(KeyPicker picker=new KeyPicker(returnKey)){
                if(picker.ShowDialog()!=DialogResult.OK)return;
                returnKey=picker.chosen;
                homeHeld=false;
                Directory.CreateDirectory(folder);
                File.WriteAllText(HotPath,returnKey.ToString());
            }
        }catch(Exception ex){Console.WriteLine("단축키 저장 오류 "+ex.Message);}
        finally{picking=false;ShowKey();}
    }
    void ShowKey(){
        string text="삼국지11 지도 복귀  "+KeyName(returnKey);
        Console.WriteLine(text);
        if(tray!=null)tray.Text=text;
    }
    void InitKeys(){
        tray=new NotifyIcon();
        tray.Icon=SystemIcons.Application;
        tray.DoubleClick+=delegate{PickKey();};
        ContextMenu list=new ContextMenu();
        list.MenuItems.Add("지도 복귀 단축키 변경",delegate(object sender,EventArgs e){PickKey();});
        list.MenuItems.Add("업데이트 확인 및 재시작",delegate(object sender,EventArgs e){
            if(!picking){RefreshRequested=true;Application.ExitThread();}
        });
        list.MenuItems.Add("도우미 종료",delegate(object sender,EventArgs e){if(!picking)Application.ExitThread();});
        tray.ContextMenu=list;
        tray.Visible=true;
        int read=0;
        try{if(File.Exists(HotPath))int.TryParse(File.ReadAllText(HotPath),out read);}catch(IOException){}
        if(Allowed(read)){returnKey=read;ShowKey();}else PickKey();
    }
    public static bool RefreshRequested;
    bool homeHeld,updateHeld;
    const int CHECK_UPDATE=0x8000+44;
    IntPtr OnKey(int code, IntPtr message, IntPtr data) {
        if (code == HC_ACTION && target != null) {
            int vk=Marshal.ReadInt32(data);
            if(!picking && (vk==(returnKey&65535)||vk==0x7A)){
                bool home=vk!=0x7A;
                int msg=message.ToInt32();
                bool isDown=msg==DOWN||msg==SYS_DOWN;
                bool owned=home?homeHeld:updateHeld;
                if(owned){
                    if(!isDown){
                        if(home)homeHeld=false;
                        else {updateHeld=false;PostMessageW(uiHandle,CHECK_UPDATE,IntPtr.Zero,IntPtr.Zero);}
                    }
                    return BlockKey;
                }
                IntPtr fg=GetForegroundWindow();
                if(isDown && OurGame(fg) && GetAsyncKeyState(91)>=0 && GetAsyncKeyState(92)>=0 && CurrentMods()==(home?(returnKey&0x70000):0)){
                    if(home){homeHeld=true;San11Navigation.Home(fg);}
                    else updateHeld=true;
                    return BlockKey;
                }
            }
            int i = vk-F8;
            if (i>=0 && i<3) {
                int k = message.ToInt32();
                IntPtr game = GetForegroundWindow();
                if ((k == DOWN || k == SYS_DOWN) && OurGame(game)) {
                    if (!functionHeld[i]) PostMessageW(uiHandle,SAVE_MARK,new IntPtr(i),game);
                    functionHeld[i]=true;
                    return BlockKey;
                }
                if ((k == UP || k == SYS_UP) && functionHeld[i]) {
                    functionHeld[i]=false;
                    return BlockKey;
                }
            }
        }
        if (code == HC_ACTION && target != null && Marshal.ReadInt32(data) == key) {
            int m = message.ToInt32();
            bool down = m == DOWN || m == SYS_DOWN;
            bool up = m == UP || m == SYS_UP;
            if (down || up) {
                IntPtr win = GetForegroundWindow();
                bool fresh = down && held == 0;
                bool active=fresh && OurGame(win) && (San11Navigation.Space(win)||RewardVisible(win));
                int result=Gate(down,active,mode==BLOCK);
                if (result == 0) return CallNextHookEx(hook, code, message, data);
                if (result >= 2) {
                    ++presses;
                    lastError = mode == BLOCK ? 1 : 2;
                }
                if (result == 2) {
                    // Never click another app or queue several mouse presses.
                    if (leftHeld || waiting != 0 || (GetAsyncKeyState(LEFT) & 0x8000) != 0) {
                        lastError = 3;
                    } else if (!GetCursorPos(out queuedPoint)) {
                        lastError = 4;
                    } else {
                        queuedRoot = win;
                        waiting = ++sequence;
                        if (!PostMessageW(uiHandle, DO_CLICK, new IntPtr(waiting), IntPtr.Zero)) {
                            waiting = 0;
                            lastError = 5;
                            ++failures;
                        }
                    }
                }
                // Suppress the original down, repeats and up, even if clicking failed.
                return BlockKey;
            }
        }
        return CallNextHookEx(hook, code, message, data);
    }

    protected override void WndProc(ref Message m) {
        if(m.Msg==CHECK_UPDATE){
            RefreshRequested=true;
            Application.ExitThread();
            return;
        }
        if (m.Msg == SAVE_MARK) {
            int i=m.WParam.ToInt32();
            if(i>=0 && i<=2) RegisterTitle(i,m.LParam);
            return;
        }
        if (m.Msg == DO_CLICK) {
            if (waiting != 0 && m.WParam.ToInt32() == waiting) {
                waiting = 0;
                DoClick();
            }
            return;
        }
        base.WndProc(ref m);
    }

    static bool Inside(IntPtr hwnd, Point p, out Point client) {
        client = p;
        Bounds32 b;
        if (!ScreenToClient(hwnd, ref client) || !GetClientRect(hwnd, out b)) return false;
        return client.X >= b.x1 && client.X < b.x2 && client.Y >= b.y1 && client.Y < b.y2;
    }

    void DoClick() {
        IntPtr root = queuedRoot;
        if (mode == BLOCK || !OurGame(root) || GetForegroundWindow() != root) {
            lastError = 6;
            return;
        }
        if (leftHeld || (GetAsyncKeyState(LEFT) & 0x8000) != 0) { lastError = 3; return; }
        Point p = queuedPoint;
        if (mode == NORMAL) {
            Point now;
            if (!GetCursorPos(out now) || Math.Abs(now.X-p.X)>5 || Math.Abs(now.Y-p.Y)>5) {
                lastError = 7;
                return;
            }
            p = now;
        }
        IntPtr hit = WindowFromPoint(p);
        Point client;
        if (hit == IntPtr.Zero || GetAncestor(hit, 2) != root || !OurGame(hit)
            || !Inside(root, p, out client) || !Inside(hit, p, out client)) {
            lastError = 4;
            return;
        }
        if (GetForegroundWindow() != root) { lastError = 6; return; }
        if (mode == COORD) {
            // Same client coordinate for down and up. Does not move the pointer.
            IntPtr lp = new IntPtr(unchecked((client.Y << 16) | (client.X & 65535)));
            bool ok = PostMessageW(hit, MOUSE_DOWN, new IntPtr(1), lp);
            if (ok) {
                ok = PostMessageW(hit, MOUSE_UP, IntPtr.Zero, lp);
                if (!ok && OurGame(hit)) ok = PostMessageW(hit, MOUSE_UP, IntPtr.Zero, lp);
            }
            if (ok) { ++sent; lastError = 8; }
            else { ++failures; lastError = 5; }
        } else {
            if (SendInput(1, pressData, inputSize) != 1) {
                ++failures;
                lastError = 5;
                return;
            }
            leftHeld = true;
            releaseTries = 0;
            pulse.Start();
        }
    }

    void ReleaseClick() {
        pulse.Stop();
        if (!leftHeld) return;
        if (SendInput(1, releaseData, inputSize) == 1) {
            leftHeld = false;
            ++sent;
            lastError = 8;
        } else {
            ++releaseTries;
            if (releaseTries < 3) { pulse.Start(); return; }
            leftHeld = false;
            ++failures;
            lastError = 9;
        }
    }

    string status = "";
    void Report(string line) {
        if (status == line) return;
        status = line;
        Console.WriteLine(line);
    }

    San11SpaceV3() {
        callback = OnKey;
        myLevel = Elevation(myPid);
        pulse.Interval = 40;
        pulse.Tick += delegate { ReleaseClick(); };
        watch.Interval = 500;
        watch.Tick += delegate { CheckGame(); };
    }

    void BeginAuto() {
        uiHandle = Handle;
        LoadMarks();
        InitKeys();
        Console.WriteLine("시계 옆 도우미 아이콘 더블클릭으로 단축키 변경  /  F11 업데이트 확인 및 도우미 재시작  /  바깥 클릭 자동 취소 없음");
        Console.WriteLine("F8 화면 추가  /  F9 마지막 삭제  /  F10 전체 초기화 / 이 창을 닫으면 종료됩니다.");
        watch.Start();
        CheckGame();
    }

    TargetWindow FindGame() {
        TargetWindow found = null;
        int high = 0;
        IntPtr console = GetConsoleWindow();
        EnumWindows(delegate(IntPtr h, IntPtr unused) {
            if (!IsWindowVisible(h) || h == console) return true;
            uint id = Pid(h);
            if (id == 0 || id == myPid) return true;
            StringBuilder title = new StringBuilder(260);
            GetWindowTextW(h, title, title.Capacity);
            string caption = title.ToString().Trim().ToLowerInvariant().Replace(" ","");
            string name;
            try {
                using (Process p = Process.GetProcessById((int)id)) name = p.ProcessName.ToLowerInvariant();
            } catch { return true; }
            if (name.Contains("editor") || name.Contains("launcher") || name.Contains("tool")
                || name.Contains("trainer") || name.Contains("config") || name.Contains("server")) return true;
            bool gameName = name.StartsWith("san11") || name.StartsWith("sam11")
                || name.StartsWith("삼국지11") || name.StartsWith("三國志11") || name.StartsWith("三国志11");
            bool gameTitle = caption.StartsWith("삼국지11") || caption.StartsWith("三國志11")
                || caption.StartsWith("三国志11") || caption.StartsWith("san11");
            if (!gameName && !(gameTitle && (name == "pk11" || name == "romanceofthethreekingdoms11" || name == "rotk11"))) return true;
            Bounds32 r;
            if (!GetClientRect(h,out r) || r.x2-r.x1 < 400 || r.y2-r.y1 < 280) return true;
            int score = (gameTitle ? 4 : 0) + (h == GetForegroundWindow() ? 2 : 0) + 1;
            if (score > high) {
                high = score;
                found = new TargetWindow();
                found.h = h;
                found.id = id;
                found.label = name + ".exe";
            }
            return true;
        },IntPtr.Zero);
        return found;
    }

    void CheckGame() {
        if (target != null && Pid(target.h) != target.id) {
            ClearHook();
            watch.Start();
        }
        if (target != null) {
            if (lastError == 5 || lastError == 9)
                Report("클릭 전송 실패. 게임과 이 파일의 실행 권한을 확인하세요.");
            else if (lastError == 8 && status.StartsWith("클릭 전송 실패"))
                Report("연결됨  " + target.label);
            return;
        }
        TargetWindow choice = FindGame();
        if (choice == null || Pid(choice.h) != choice.id) {
            Report("삼국지11을 기다리는 중입니다. 게임이 실행되면 자동으로 연결합니다.");
            return;
        }
        level = Elevation(choice.id);
        if (level == 1 && myLevel == 0) {
            Report("게임이 관리자 권한입니다. 게임과 이 파일을 같은 권한으로 실행하세요.");
            return;
        }
        held = (GetAsyncKeyState(key) & 0x8000) != 0 ? 1 : 0;
        presses = sent = failures = lastError = waiting = 0;
        target = choice;
        hook = SetWindowsHookExW(WH_KEYBOARD_LL,callback,GetModuleHandleW(null),0);
        if (hook == IntPtr.Zero) {
            int error = Marshal.GetLastWin32Error();
            target = null;
            Report("키 연결 실패. 재시도 중입니다. Windows 오류 " + error);
            return;
        }
        Report("연결됨  " + choice.label + "  /  등록 화면, 포상 창 및 2단 메뉴에서 스페이스바 사용");
    }

    void ClearHook() {
        watch.Stop();
        waiting = 0;
        if (hook != IntPtr.Zero) {
            UnhookWindowsHookEx(hook);
            hook = IntPtr.Zero;
        }
        pulse.Stop();
        if (leftHeld) {
            if (SendInput(1, releaseData, inputSize) != 1) SendInput(1, releaseData, inputSize);
            leftHeld = false;
        }
        target = null;homeHeld=updateHeld=false;
    }

    public static void Start() {
        if (inputSize != (IntPtr.Size == 8 ? 40 : 28))
            throw new InvalidOperationException("Unexpected INPUT size.");
        string last = "";
        for (;;) {
            bool first;
            string reason;
            using (Mutex instance = new Mutex(false, @"Local\San11SpaceClick_OnlyOne", out first)) {
                if (!first) {
                    reason = "기존 SpaceClick 창이 열려 있습니다. 기존 창을 닫으면 자동으로 시작합니다.";
                } else {
                    using (Mutex outside = new Mutex(false, @"Local\San11OutsideClickV1", out first)) {
                        if (first) {
                            RunHelper();
                            return;
                        }
                        reason = "기존 OutsideClick 창을 닫으면 자동으로 시작합니다.";
                    }
                }
            }
            if (reason != last) {
                Console.WriteLine(reason);
                Console.WriteLine("이 창을 닫으면 대기를 취소합니다.");
                last = reason;
            }
            Thread.Sleep(800);
        }
    }
    static void RunHelper() {
            using (San11SpaceV3 form = new San11SpaceV3()) {
                try { form.BeginAuto(); San11Navigation.Begin(); Application.Run(); }
                finally {
                    form.ClearHook();
                    if(form.tray!=null){form.tray.Visible=false;form.tray.Dispose();}
                    form.watch.Dispose();
                    form.pulse.Dispose();
                }
            }
    }
}

public static class San11Navigation {
    [StructLayout(LayoutKind.Sequential)] struct PT {public int x,y;}
    [StructLayout(LayoutKind.Sequential)] struct RC {public int l,t,r,b;}
    [DllImport("user32.dll")] static extern bool SetProcessDPIAware();
    [DllImport("user32.dll")] static extern IntPtr SetThreadDpiAwarenessContext(IntPtr context);
    [DllImport("user32.dll")] static extern IntPtr GetForegroundWindow();
    [DllImport("user32.dll")] static extern bool GetCursorPos(out PT p);
    [DllImport("user32.dll")] static extern IntPtr WindowFromPoint(PT p);
    [DllImport("user32.dll")] static extern IntPtr GetAncestor(IntPtr handle,uint flag);
    [DllImport("user32.dll")] static extern bool GetClientRect(IntPtr h,out RC r);
    [DllImport("user32.dll")] static extern bool ClientToScreen(IntPtr h,ref PT p);
    [DllImport("user32.dll")] static extern short GetAsyncKeyState(int vk);
    [DllImport("user32.dll")] static extern uint GetWindowThreadProcessId(IntPtr h,out uint pid);
    [DllImport("user32.dll",CharSet=CharSet.Unicode)] static extern int GetWindowText(IntPtr h,StringBuilder title,int max);
    [DllImport("user32.dll")] static extern void keybd_event(byte vk,byte code,uint flags,UIntPtr extra);
    [DllImport("user32.dll")] static extern IntPtr GetDC(IntPtr h);
    [DllImport("user32.dll")] static extern int ReleaseDC(IntPtr h,IntPtr dc);
    [DllImport("gdi32.dll")] static extern int SetStretchBltMode(IntPtr dc,int mode);
    [DllImport("gdi32.dll")] static extern bool StretchBlt(IntPtr dst,int x,int y,int w,int h,IntPtr src,int sx,int sy,int sw,int sh,uint op);
    static void dpi(){
        try { SetThreadDpiAwarenessContext(new IntPtr(-4)); } catch(EntryPointNotFoundException) { SetProcessDPIAware(); }
    }
    static bool down(int key){return GetAsyncKeyState(key)<0;}
    static bool game(IntPtr hwnd){
        if(hwnd==IntPtr.Zero)return false;
        uint pid; GetWindowThreadProcessId(hwnd,out pid);
        try {
            string name;
            using(Process p=Process.GetProcessById((int)pid))name=p.ProcessName.ToLowerInvariant();
            StringBuilder buf=new StringBuilder(300); GetWindowText(hwnd,buf,300);
            string t=buf.ToString().ToLowerInvariant().Replace(" ","");
            bool named=name.StartsWith("san11")||name.StartsWith("sam11")||name.StartsWith("삼국지11")||name.StartsWith("三國志11")||name.StartsWith("三国志11");
            bool title=t.StartsWith("삼국지11")||t.StartsWith("三國志11")||t.StartsWith("三国志11")||t.StartsWith("san11");
            return (named || (title && (name=="pk11"||name=="romanceofthethreekingdoms11"||name=="rotk11"))) && !name.Contains("editor") && !name.Contains("launcher") && !name.Contains("sire") && !name.Contains("config") && !name.Contains("tool") && !t.Contains("editor") && !t.Contains("에디터");
        } catch {return false;}
    }
    static Rectangle area(IntPtr h){
        PT p=new PT();RC r;
        if(!GetClientRect(h,out r)||!ClientToScreen(h,ref p)||r.r<600||r.b<400)return Rectangle.Empty;
        return new Rectangle(p.x,p.y,r.r,r.b);
    }
    static bool over(IntPtr h,PT p){return GetAncestor(WindowFromPoint(p),2)==h;}
    static Scan capture(Rectangle rect){
        int w=Math.Min(1200,rect.Width),h=(int)Math.Round(rect.Height*(double)w/rect.Width);
        Scan s=new Scan();s.w=w;s.h=h;s.px=new byte[w*h*4];
        using(Bitmap bm=new Bitmap(w,h,PixelFormat.Format32bppRgb)){
            using(Graphics gr=Graphics.FromImage(bm)){
                IntPtr dc=gr.GetHdc(),src=GetDC(IntPtr.Zero);
                try{
                    if(src==IntPtr.Zero)return null;
                    SetStretchBltMode(dc,4);
                    if(!StretchBlt(dc,0,0,w,h,src,rect.X,rect.Y,rect.Width,rect.Height,0x00CC0020))return null;
                } finally {if(src!=IntPtr.Zero)ReleaseDC(IntPtr.Zero,src); gr.ReleaseHdc(dc);}
            }
            BitmapData data=bm.LockBits(new Rectangle(0,0,w,h),ImageLockMode.ReadOnly,PixelFormat.Format32bppRgb);
            try{Marshal.Copy(data.Scan0,s.px,0,s.px.Length);} finally{bm.UnlockBits(data);}
        }
        return s;
    }
    // Pixel buffer is a local client-area snapshot. No image is written.
    sealed class Scan {
        public int w,h;
        public byte[] px;

        int[] ex=new int[10000],ey=new int[10000],ez=new int[10000],ed=new int[10000];
        int count;
        bool gold(int k) {
            int b=px[k],g=px[k+1],r=px[k+2];
            return r>=72 && r<=232 && r-g>=-4 && g-b>=7 && r-b>=18 && g>=50;
        }
        bool dark(int k) { return px[k]+px[k+1]+px[k+2] < 224; }
        void add(int x,int y,int end,int dir,int hits,int step){
            int height=end-y+1;
            if(height<Math.Max(24,w/55) || hits*step*100<height*69 || count>=10000)return;
            ex[count]=x; ey[count]=y; ez[count]=end; ed[count]=dir;count++;
        }
        public bool panel(int l,int r,int t,int b,bool main){
            int width=r-l, height=b-t;
            if(l<0 || t<0 || r>=w || b>=h || width<30 || width>360)return false;
            if(main && (height*10<width*17 || height*10>width*41))return false;
            if(!main && (height*10<width*4 || height>width*5))return false;
            int pad=width/10, total=0, low=0, bright=0,lines=0,last=-999;
            int gap=Math.Max(2,width/18);
            for(int y=t+2;y<b-1;y++){
                int letters=0;
                for(int x=l+pad;x<r-pad;x++){
                    int k=(y*w+x)*4;
                    total++;
                    if(dark(k))low++;
                    if(px[k]>96 && px[k+1]>96 && px[k+2]>96){letters++;bright++;}
                }
                if(letters>=Math.Max(2,width/24)){
                    if(y-last>gap)lines++;
                    last=y;
                }
            }
            return total>0 && low*100>total*68 && bright*1000>total*7 && lines>=(main?5:2);
        }

        int ratio(int u,int l,int t,int r,int b,int kind){
            int n=0,ok=0;
            for(int y=h/2+t*u/100;y<h/2+b*u/100;y++){
                for(int x=w/2+l*u/100;x<w/2+r*u/100;x++){
                    int k=(y*w+x)*4;
                    int blue=px[k],green=px[k+1],red=px[k+2];
                    n++;
                    if(kind==0 ? dark(k) :
                       kind==1 ? red>105 && green>105 && blue>95 :
                       kind==2 ? red>68 && red-blue>40 && red-green>15 :
                       blue>32 && blue-red>10 && green>red)ok++;
                }
            }
            return n==0?0:1000*ok/n;
        }
        public bool dialog(){
            for(int u=Math.Min(w/3,h/2);u>=58;u-=Math.Max(1,u/55)){
                if(ratio(u,-91,54,-55,70,2)<155 || ratio(u,-51,54,-16,70,3)<105)continue;
                if(ratio(u,-89,54,-57,69,1)<32 || ratio(u,-48,54,-18,69,1)<32)continue;
                if(ratio(u,-91,-67,-56,-54,1)<20 || ratio(u,-94,-67,-45,-54,2)<42)continue;
                if(ratio(u,-91,-44,91,33,0)<705 || ratio(u,-91,-44,-54,-29,1)<23)continue;
                if(ratio(u,-53,-39,-20,1,2)<95 || ratio(u,51,-42,89,13,1)<12)continue;



                return true;
            }
            return false;
        }
        // City sidebar: label rows, gaps and equipment columns, relative to client centre.
        bool label(int scale,int l,int r,int offset){
            int x0=l*scale/100,x1=r*scale/100;
            int cy=h/2+offset*scale/100,dy=Math.Max(1,scale*2/100);
            if(cy-dy<0 || cy+dy>=h || x1>=w)return false;
            int lit=0,low=0,n=0;
            for(int y=cy-dy;y<=cy+dy;y++){
                for(int x=x0;x<x1;x++){
                    int k=(y*w+x)*4;
                    n++;
                    if(dark(k))low++;
                    if(px[k]>96&&px[k+1]>96&&px[k+2]>96)lit++;
                }
            }
            return lit*100>=n*6 && low*100>=n*39;
        }
        public bool city(){
            for(int scale=58;scale<=Math.Min(230,h*46/100);scale++){
                if(!label(scale,16,36,-63)||!label(scale,16,36,74))continue;
                int hits=0,gaps=0;
                for(int i=0;i<7;i++){
                    if(label(scale,16,36,-84+11*i))hits++;
                    if(!label(scale,16,36,-79+11*i))gaps++;
                }
                if(hits<5||gaps<5)continue;
                for(int i=0;i<6;i++){
                    if(label(scale,14,37,39+11*i))hits++;
                    if(!label(scale,14,37,44+11*i))gaps++;
                }
                if(hits<10||gaps<9)continue;
                int weapons=0;
                for(int i=0;i<3;i++){
                    if(label(scale,13,25,-6+11*i)&&label(scale,55,72,-6+11*i))weapons++;
                }
                if(weapons>=2)return true;
            }
            return false;
        }
        // Right-hand field unit panel, with a name and stacked stat rows.
        public bool battle(){
            for(int u=55;u<=Math.Min(230,h*55/100);u+=2){
                int rows=0,spaces=0;
                for(int j=0;j<12;j++){
                    int dy=-65+j*12;
                    int lit=0,low=0,n=0;
                    for(int y=h/2+dy*u/100-u/40;y<=h/2+dy*u/100+u/40;y++){
                        for(int x=w-92*u/100;x<w-42*u/100;x+=2){
                            int k=(y*w+x)*4;
                            n++;
                            if(dark(k))low++;
                            if(px[k]>95&&px[k+1]>95&&px[k+2]>95)lit++;
                        }
                    }
                    if(low*100>n*66 && lit*100>=n*3)rows++;
                    if(low*100>n*75)spaces++;
                    if(j-rows>=3)break;
                }
                if(rows>=9&&spaces>=8)return true;
            }
            return false;
        }

        public bool find(){
            count=0;
            int step=w>=1250?2:1, off=Math.Max(2,Math.Min(7,w/385));
            int skip=Math.Max(3,off*2);
            for(int x=0;x<w;x++){
                int a=-1,b=-1,c=-1,d=-1,n=0,m=0;
                for(int y=0;y<h;y+=step){
                    int k=(y*w+x)*4;
                    if(!gold(k))continue;
                    if(x+off+2<w && (dark(k+off*4)||dark(k+(off+2)*4))){
                        if(y-b>skip || a<0){if(a>=0)add(x,a,b,1,n,step);a=y;n=0;}
                        b=y;n++;
                    }
                    if(x>=off+2 && (dark(k-off*4)||dark(k-(off+2)*4))){
                        if(y-d>skip || c<0){if(c>=0)add(x,c,d,-1,m,step);c=y;m=0;}
                        d=y;m++;
                    }
                }
                if(a>=0)add(x,a,b,1,n,step);
                if(c>=0)add(x,c,d,-1,m,step);
            }
            // A tall command list and an attached second list, either side.
            int best=0;
            for(int a=0;a<count;a++){
                int l=ex[a]; if(ed[a]!=1)continue;
                for(int z=a+1;z<count;z++){
                    int r=ex[z],span=r-l;
                    if(span>620)break;
                    if(span<Math.Max(66,w/20) || ed[z]!=-1)continue;
                    int top=Math.Max(ey[a],ey[z]),bot=Math.Min(ez[a],ez[z]);
                    if(bot-top<Math.Max(19,span/7))continue;
                    if(Math.Max(ez[a]-ey[a],ez[z]-ey[z])*2<span)continue;
                    for(int mid=l+span/4;mid<r-span/4;mid++){
                        int hits=0;
                        for(int y=top;y<=bot;y+=step)if(gold((y*w+mid)*4))hits++;
                        if(hits*step*100<(bot-top)*65)continue;
                        int t1=ey[a],b1=ez[a],t2=ey[z],b2=ez[z];
                        bool left=(b1-t1)*10>=(mid-l)*17 && (b1-t1)*10<=(mid-l)*41;
                        bool right=(b2-t2)*10>=(r-mid)*17 && (b2-t2)*10<=(r-mid)*41;
                        if(!left && !right)continue;
                        if(!panel(l,mid,t1,b1,false)||!panel(mid,r,t2,b2,false))continue;
                        if(!(left&&panel(l,mid,t1,b1,true)) && !(right&&panel(mid,r,t2,b2,true)))continue;
                        int score=hits*step+span+b1-t1+b2-t2;
                        if(score<=best)continue;
                        best=score;
                    }
                }
            }
            return best>0;
        }
        public bool map(){
            // The idle map has a red return badge with a white arrow at the lower left.
            int lim=Math.Min(100,Math.Min(w/8,h/6));
            for(int u=16;u<=lim;u+=2){
                int red=0,white=0;
                for(int y=h-u*9/10;y<h-u/5;y++){
                    for(int x=u/5;x<u;x++){
                        int k=(y*w+x)*4;
                        int b=px[k],g=px[k+1],r=px[k+2];
                        if(r>104 && r*10>g*18 && r*10>b*16)red++;
                        if(r>160&&g>148&&b>140)white++;
                    }
                }
                if(red*100>u*u*15&&white*100>u*u*2)return true;
            }
            return false;
        }
        public bool changed(Scan old){
            if(w!=old.w||h!=old.h)return false;
            int diff=0,total=0;
            for(int y=4;y<h;y+=5)for(int x=4;x<w;x+=5){
                int k=(y*w+x)*4;
                total++;
                if(Math.Abs(px[k]-old.px[k])+Math.Abs(px[k+1]-old.px[k+1])+Math.Abs(px[k+2]-old.px[k+2])>78)diff++;
            }
            return diff*1000>total*3;
        }
    }
    static readonly Stopwatch watch=Stopwatch.StartNew();
    static volatile bool working;
    static IntPtr request;
    static IntPtr spaceWindow;
    static long seen;
    public static bool Space(IntPtr win){
        return !working && win!=IntPtr.Zero && Interlocked.CompareExchange(ref spaceWindow,IntPtr.Zero,IntPtr.Zero)==win
          && watch.ElapsedMilliseconds-Interlocked.Read(ref seen)<270;
    }
    public static void Home(IntPtr win){
        if(!working)Interlocked.CompareExchange(ref request,win,IntPtr.Zero);
    }
    static bool safe(IntPtr win,Rectangle rect){
        return win==GetForegroundWindow()&&area(win)==rect&&!down(1)&&!down(2)&&!down(16)&&!down(17)&&!down(18)&&!down(27)&&!down(32)&&!down(91)&&!down(92);
    }
    static void back(IntPtr win,Rectangle rect){
        for(int i=0;i<100 && (down(16)||down(17)||down(18));i++){
            if(GetForegroundWindow()!=win)return;
            Thread.Sleep(15);
        }
        if(rect.IsEmpty||!game(win)||!safe(win,rect))return;
        Scan before=capture(rect);
        for(int n=0;n<6;n++){
            if(before==null||before.map()||!safe(win,rect))return;
            if(n>0 && !game(win))return;
            if(GetForegroundWindow()!=win)return;
            keybd_event(27,1,0,UIntPtr.Zero);
            try{Thread.Sleep(48);}finally{keybd_event(27,1,2,UIntPtr.Zero);}
            Thread.Sleep(175);
            Scan after=null;
            for(int j=0;j<4;j++){
                if(!safe(win,rect))return;
                after=capture(rect);
                if(after==null||after.map())return;
                if(after.changed(before))break;
                Thread.Sleep(85);
            }
            if(after==null||!after.changed(before))return;
            Thread.Sleep(95);
            if(!safe(win,rect))return;
            Scan settled=capture(rect);
            if(settled==null||!settled.changed(before))return;
            before=settled;
        }
    }
    public static void Begin(){
        Thread t=new Thread(Loop);t.IsBackground=true;t.Start();
    }
    static void Loop(){
        dpi();
        while(true){
            try{
                IntPtr win=Interlocked.Exchange(ref request,IntPtr.Zero);
                if(win!=IntPtr.Zero){
                    working=true;
                    Interlocked.Exchange(ref spaceWindow,IntPtr.Zero);
                    try{back(win,area(win));}
                    finally{working=false;}
                }
                IntPtr h=GetForegroundWindow();
                if(game(h)){
                    Rectangle rect=area(h);
                    if(!rect.IsEmpty){
                        Scan s=capture(rect);
                        if(s!=null&&(s.battle()||s.dialog()||(s.city()&&s.find()))&&h==GetForegroundWindow()){
                            Interlocked.Exchange(ref seen,watch.ElapsedMilliseconds);
                            Interlocked.Exchange(ref spaceWindow,h);
                        }else Interlocked.Exchange(ref spaceWindow,IntPtr.Zero);
                    }
                }else Interlocked.Exchange(ref spaceWindow,IntPtr.Zero);
            }catch(Exception e){Console.WriteLine(e.Message);}
            for(int i=0;i<10&&Interlocked.CompareExchange(ref request,IntPtr.Zero,IntPtr.Zero)==IntPtr.Zero;i++)Thread.Sleep(11);
        }
    }
}
