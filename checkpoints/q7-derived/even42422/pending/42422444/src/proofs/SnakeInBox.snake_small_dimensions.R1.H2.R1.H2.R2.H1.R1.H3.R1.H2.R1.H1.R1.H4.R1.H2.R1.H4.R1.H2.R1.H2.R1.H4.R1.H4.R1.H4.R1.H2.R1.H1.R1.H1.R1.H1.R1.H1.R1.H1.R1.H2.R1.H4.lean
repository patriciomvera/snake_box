import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31713 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3178857) (lf 115459056353306) (lf 286731)) (node (lf 100617059377319) (lf 7895990173451506008088) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495245659191222284) (lf 9372026971011221946454) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139654084813006) (lf 135249057988616) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 7527046286980976582788) (lf 1080943082922598416) (lf 130849266532388) (lf 7527046286980976582788)) (node (lf 1378131176279400482) (lf 9371783744745506291740) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12544308438262711230484) (lf 891801246435426318) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204713140443) (lf 7748524300655548481548) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 30238650343447) (lf 1135001672419213347) (lf 945853785262669874) (lf 30238650343447)) (node (lf 12416524441) (lf 9150503881753393463326) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844770185298) (lf 10805411876) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3211529) (lf 891790798793261070) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 9371630615761105649680) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 7896107278036934131756) (lf 1564861) (lf 1564861)) (node (lf 1056863) (lf 1126008769299300422) (lf 1056863) (lf 1056863)) (node (lf 3359023) (lf 7248609300) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188989885655154697) (lf 3441009) (lf 891797396399898650) (lf 1188989885655154697)) (node (lf 101166882300070) (lf 9372026936926361485336) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027448463) (lf 74775447896072) (lf 14027448463) (lf 14027448463)) (node (lf 68727597867093) (lf 9076743914961557405704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938927759) (lf 1080947480969371672) (lf 137450094542886) (lf 96217938927759)) (node (lf 64325524299797) (lf 9371927859933582409756) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415315) (lf 141299189956628) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792886373586534460) (lf 78067741655054) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118208171532435) (lf 1080962874132160564) (lf 1126008766681907270) (lf 118208171532435)) (node (lf 9224227824150620029082) (lf 6862963506918730334248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 1125991177113255974) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 1107963581578510350) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615939724) (lf 6420223621556246741008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 1777825) (lf 130852689133676) (lf 1777825) (lf 1777825)) (node (lf 3473729) (lf 747680004066017302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 945847186716147748) (lf 900812294652559497)) (node (lf 11142328850567662002214) (lf 9297870667660967264284) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436448785) (lf 1157503178955145228) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 945832893064839180) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361882121) (lf 810734797835231262) (lf 135251876560946) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 7527046288075924013086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1157540563022135318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578889967) (lf 693632410356760590) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 84628054252200188107210760) (lf 1117004865827602467) (lf 1108000964973789266) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9371927866530652176424) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 2105452) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 91262015537172) (lf 3522841) (lf 3522841))) (node (node (lf 87421577519247) (lf 9372080975723843518480) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468216364308684866) (lf 9150666023434607001652) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8255283307) (lf 9126969352) (lf 8255283307) (lf 8255283307)) (node (lf 3359055) (lf 130851950936086) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 891810587452260388) (lf 42334217805837)) (node (lf 7583703087) (lf 7379508363183486566428) (lf 7583703087) (lf 7583703087)) (node (lf 12470404365078758056002) (lf 88520082128908) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140754200477912) (lf 945832893064970252) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013723795) (lf 1116985074618228776) (lf 15972810856) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8855247890182446678046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 891801247240732698) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 8781397854696597929998) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 1135039055815114787) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 7896017206044386557996) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 97867340283954) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 16778215444) (lf 3522847) (lf 3522847))) (node (node (lf 1319065) (lf 8043492068447412797464) (lf 1319065) (lf 1319065)) (node (lf 13490512009) (lf 9371927876426256826426) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845393964) (lf 945830694041714696) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3490139) (lf 1071939182069088278) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 10335715354) (lf 1204357)) (node (lf 12215238823) (lf 7896017195049270280216) (lf 12215238823) (lf 12215238823)) (node (lf 1810637) (lf 9298276025712291807322) (lf 1810637) (lf 1810637)) (node (lf 139654017433774) (lf 801715507710803976) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 25840603766799) (lf 1143993478645571600) (lf 137447141638180) (lf 25840603766799)) (node (lf 100617462112403) (lf 8043699236229295472668) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 141296774479886) (lf 1761367) (lf 1761367)) (node (lf 139654890217658) (lf 891789699818504204) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1252030385236410391) (lf 900815587818102830) (lf 1071954575231877170) (lf 1252030385236410391)) (node (lf 67624059232283) (lf 8855392005370522796062) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696388745191374874) (lf 141304022384676) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326217) (lf 945833994053369870) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 7379400270195359711248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105535) (lf 9371864818334892130348) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 141301337981010) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195187) (lf 7785512980) (lf 3195187) (lf 3195187)))) (node (node (node (lf 84122371432581) (lf 3539313) (lf 8781596019677272358938) (lf 84122371432581)) (node (lf 101166882300040) (lf 6420178592157042720796) (lf 101166882300040) (lf 101166882300040)) (node (lf 16040845519) (lf 747686057956655112) (lf 16040845519) (lf 16040845519)) (node (lf 1675407239156768820) (lf 74774576201736) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113811198828687) (lf 711654507528044572) (lf 9224263840848648126502) (lf 113811198828687)) (node (lf 103366442524850) (lf 6346436652957855711262) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804250415255) (lf 10805379092) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606779068) (lf 891790796242714638) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 963857191877664914) (lf 981884780365135907) (lf 1071965570750857286) (lf 963857191877664914)) (node (lf 1548349) (lf 9150368779262130241576) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 17248436274) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 891795194289242132) (lf 3277077) (lf 3277077))) (node (node (lf 34636696870935) (lf 7895981161854204739600) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758963845) (lf 9371783754641110941742) (lf 13758963845) (lf 13758963845)) (node (lf 876611) (lf 141303217029230) (lf 876611) (lf 876611)) (node (lf 3162439) (lf 945838390623109142) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1812062219) (lf 3473785) (lf 91267250044964) (lf 1812062219)) (node (lf 105015105872015) (lf 6862945485923151052828) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 1157507577001721868) (lf 14027448525) (lf 14027448525)) (node (lf 139654621749462) (lf 6567716507153875517452) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 82209907429036952849072136) (lf 927828389891956766) (lf 13288439878) (lf 82209907429036952849072136)) (node (lf 105015642841255) (lf 8043555122140730982430) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1071945232067444758) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 7748326143371455447054) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972865490711134344) (lf 1080977167783411779) (lf 9224444009022999085138) (lf 972865490711134344)) (node (lf 16980091037) (lf 9372062974519473537064) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 950305) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7248052244) (lf 3277083) (lf 3277083))) (node (node (lf 7010483411371519295630) (lf 6641530511643681980440) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117661570236615) (lf 8043618185729653817398) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129722712141) (lf 1071931485487005704) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162451) (lf 7305712376390724501526) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9887797121271134789642) (lf 3441023) (lf 1071954575231434788) (lf 9887797121271134789642)) (node (lf 7583703057) (lf 9150395794262824747036) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1071945231396356108) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754200232120) (lf 747674511742386188) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14161436819) (lf 819749694678155308) (lf 15972810860) (lf 14161436819)) (node (lf 3825639449) (lf 9150404802561591132190) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 1157560354500165658) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 115458251046926) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426366930954) (lf 1135043453861691427) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325175) (lf 9297969755648862617644) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 1107983375673507890) (lf 14967070927) (lf 14967070927)) (node (lf 3260709) (lf 97863783038996) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 14698537165) (lf 9372062984415078187066) (lf 14698537165) (lf 14698537165)) (node (lf 69826572574767) (lf 1125974681820889096) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408225) (lf 1071939182471790614) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1122437) (lf 3244397) (lf 7748434236359582302234) (lf 1122437)) (node (lf 57727112241161) (lf 7896026202248525037592) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 9372063014101892137072) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 9224173752363426136072) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43433863667727) (lf 783709901133471768) (lf 97867675353126) (lf 43433863667727)) (node (lf 102266662445202) (lf 8043735265026314502172) (lf 102266662445202) (lf 102266662445202)) (node (lf 65426781003847) (lf 84671052595220) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 945832894810177548) (lf 2072701) (lf 2072701))) (node (node (lf 1252047979033116695) (lf 1116988373152940067) (lf 945864780647383110) (lf 1252047979033116695)) (node (lf 11585104751533025091610) (lf 8855419026968287068190) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16846135515) (lf 891803996489564198) (lf 16846135515) (lf 16846135515)) (node (lf 3211535) (lf 9076743918260092289038) (lf 3211535) (lf 3211535))) (node (node (lf 85835946946058649289785356) (lf 6198817656675055681552) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 9298113870836938735660) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 10805411944) (lf 2105567) (lf 2105567)) (node (lf 3359031) (lf 135247850012692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 84670180818970) (lf 92919001391241)) (node (lf 103365905588364) (lf 7379409283991684235292) (lf 103365905588364) (lf 103365905588364)) (node (lf 8781650092566125265038) (lf 891801246032773128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69827109511255) (lf 1125974681821544456) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837191354318991) (lf 918820090991370268) (lf 1071947978162110502) (lf 927837191354318991)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 17247928340) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243729007) (lf 78073110364174) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1253401) (lf 1080966172667043898) (lf 1126008766682005574) (lf 1253401)) (node (lf 8389107765) (lf 8855247895680004816936) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 14093533217) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 1071939182068416532) (lf 3211543) (lf 3211543))) (node (node (lf 52231030431771) (lf 9297933711458680799248) (lf 52231030431771) (lf 52231030431771)) (node (lf 1745101) (lf 8043618184630142189620) (lf 1745101) (lf 1745101)) (node (lf 66528037642281) (lf 1157562559697469558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 91269531746326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403045515) (lf 3219847) (lf 13288128548) (lf 10403045515)) (node (lf 1071961176731410598) (lf 7379472334386467536924) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432137) (lf 747686058225090572) (lf 14027432137) (lf 14027432137)) (node (lf 139654554370230) (lf 84671790792716) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 97316511015049) (lf 1134993975838007326) (lf 137452242026566) (lf 97316511015049)) (node (lf 105015642742935) (lf 7895990176750040891422) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 1125988427595989014) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 801718802353258510) (lf 1056893) (lf 1056893))) (node (node (lf 1269787) (lf 1080980466318344259) (lf 1126030756914511976) (lf 1269787)) (node (lf 8523341883) (lf 8855220876281263800364) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 16510099574) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 11945787412) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843072142) (lf 9297861658262689251352) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 59930564993069) (lf 675614718681071624) (lf 59930564993069) (lf 59930564993069)) (node (lf 3293523) (lf 8781541974282720559126) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112710479126669) (lf 684626312694005776) (lf 108858631045156) (lf 112710479126669)) (node (lf 16174686383) (lf 8043600157037493141532) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 1125988426924900364) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727732002875) (lf 9396092940) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 46732801155093) (lf 927836086473351212) (lf 15972860014) (lf 46732801155093)) (node (lf 8120639513) (lf 7896044219945569435678) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 1318948) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 9530408974) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 5756068777307456864272) (lf 120407060603027) (lf 120407060603027)) (node (lf 516157) (lf 7600896322462261133356) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 945864784204152902) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 1071965570347876372) (lf 3211559) (lf 3211559))) (node (node (lf 1315079681179164706) (lf 8855193843688383250456) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14631420108) (lf 9298113888429124780108) (lf 14631420108) (lf 14631420108)) (node (lf 13503584177088541573166) (lf 747672312719130632) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3514795) (lf 945840589646364698) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 40133852274697) (lf 3244399) (lf 7748524308352129875994) (lf 40133852274697)) (node (lf 89464347826477860678565896) (lf 8043618169236979400728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12322848423588720590862) (lf 17247830049) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140753663541456) (lf 945830695518486536) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9961593105864873607183) (lf 927825091357073432) (lf 11140956198) (lf 9961593105864873607183)) (node (lf 33538661834789) (lf 9371909845535072895004) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426780905495) (lf 270356) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 9224317869750525509644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 100615985504407) (lf 918833285130903604) (lf 9224317901636362715206) (lf 100615985504407)) (node (lf 138001528610995) (lf 9298239963929923944478) (lf 138001528610995) (lf 138001528610995)) (node (lf 16846151899) (lf 1071947981584711718) (lf 16846151899) (lf 16846151899)) (node (lf 3408145) (lf 78073111052302) (lf 3408145) (lf 3408145))) (node (node (lf 121508719730829) (lf 7526983229984559317008) (lf 121508719730829) (lf 121508719730829)) (node (lf 1450145) (lf 9150666019036560490540) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 17247928424) (lf 2105565) (lf 2105565)) (node (lf 3350935) (lf 7748326147769501958166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756688309946753156) (lf 3252619) (lf 1071941381495046170) (lf 756688309946753156)) (node (lf 12617883788) (lf 7895918118056491204636) (lf 12617883788) (lf 12617883788)) (node (lf 7583965263) (lf 88519813726216) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923154006) (lf 675616911396077580) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 26939175854093) (lf 1134992876326379548) (lf 11946229810) (lf 26939175854093)) (node (lf 65424633258023) (lf 9371702681051725103134) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 1157516373765963798) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186634747998) (lf 675618011847245838) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 48929945346057) (lf 1144016568389754938) (lf 1108000964973756498) (lf 48929945346057)) (node (lf 12685107373) (lf 9297996775047603634216) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 1319016) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 84669374873620) (lf 3408153) (lf 3408153))) (node (node (lf 86441664234464075638292494) (lf 7527172381168909221904) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561924391044) (lf 7822338320538517733428) (lf 116561924391044) (lf 116561924391044)) (node (lf 1621361844068098088) (lf 78074452492296) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539273) (lf 108861718052886) (lf 3539273) (lf 3539273)))) (node (node (node (lf 15944059559947) (lf 3391869) (lf 15972810788) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 9371720694350722990108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 801729253753634828) (lf 14027399313) (lf 14027399313)) (node (lf 66528306077753) (lf 693631315408535564) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7674638256168252850316) (lf 900812289283219496) (lf 14093811794) (lf 7674638256168252850316)) (node (lf 7010591510958326464662) (lf 6862999530218191224862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 10335035418) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 1071934784022020110) (lf 2105597) (lf 2105597))) (node (node (lf 32437539397643) (lf 1080983764853276739) (lf 137447141703788) (lf 32437539397643)) (node (lf 4228243487) (lf 7379508371979579588652) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 17249026170) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 884756) (lf 3408159) (lf 3408159))) (node (node (lf 270361) (lf 6420178589958019465240) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 8043744288718243676218) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792233005) (lf 8781343808202534502408) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424599) (lf 945838392368316438) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7526974222789667537028) (lf 810727102260609040) (lf 115455700910116) (lf 7526974222789667537028)) (node (lf 11879653521) (lf 8043618171436002656284) (lf 11879653521) (lf 11879653521)) (node (lf 119861130453138) (lf 1157516373229092878) (lf 119861130453138) (lf 119861130453138)) (node (lf 13946306041455445885018) (lf 135249326424076) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10182981059645553180693) (lf 1080958476085461027) (lf 16778215540) (lf 10182981059645553180693)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195859) (lf 108862456250404) (lf 67626341195859) (lf 67626341195859)) (node (lf 3514795) (lf 7748434229762512535566) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776331) (lf 7526956208386795044880) (lf 102815008776331) (lf 102815008776331)) (node (lf 466993) (lf 9150422824656682041388) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 108862456561734) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 115455700910100) (lf 3326247) (lf 3326247))) (node (node (lf 10846928735012546469922) (lf 7822194189957278826520) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14631420042) (lf 9372026966613175435342) (lf 14631420042) (lf 14631420042)) (node (lf 140203907735759) (lf 9127657480) (lf 140203907735759) (lf 140203907735759)) (node (lf 3228003) (lf 91269800181786) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 548875) (lf 3211625) (lf 10335617050) (lf 548875)) (node (lf 100067236446375) (lf 8043564126041450856472) (lf 100067236446375) (lf 100067236446375)) (node (lf 12249124504285802504204) (lf 9372081014206750490710) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139654084812974) (lf 137448081276936) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1171471) (lf 1080943082922860560) (lf 7785480228) (lf 1171471)) (node (lf 1378133375302656034) (lf 7527172387765978988572) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14564368595) (lf 945844441963970574) (lf 14564368595) (lf 14564368595)) (node (lf 139105067032763) (lf 891789699013197836) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830836387863) (lf 1135001672419401772) (lf 945853785531105330) (lf 47830836387863)) (node (lf 16711622825) (lf 9298077834343338311710) (lf 16711622825) (lf 16711622825)) (node (lf 12765570287955625000986) (lf 130852689133604) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 8781541969884674048014) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263826) (lf 5829873768000938803216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 8043681230626878980140) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 1157562556476244038) (lf 761945) (lf 761945)) (node (lf 3457327) (lf 130849266532372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188989886728896521) (lf 3457393) (lf 9076689881661633511450) (lf 1188989886728896521)) (node (lf 96768366002312) (lf 9372080980121890029592) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972615) (lf 141296371138568) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 9224317867551502254088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124972175) (lf 1116976278524944408) (lf 7748524314949199642662) (lf 113810124972175)) (node (lf 64324987297813) (lf 9298239962830412316700) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 108862456250388) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067049149) (lf 747675606019375118) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 118209782145171) (lf 1116991671687995444) (lf 1071965570348187718) (lf 118209782145171)) (node (lf 1126004373065261210) (lf 8855211866882985787432) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119067) (lf 1157562554328760358) (lf 16846119067) (lf 16846119067)) (node (lf 3178773) (lf 693636807732150292) (lf 3178773) (lf 3178773))) (node (node (lf 990895282853224588) (lf 6641602564839673528336) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 2105553) (lf 10805477484) (lf 2105553) (lf 2105553)) (node (lf 3506497) (lf 10066624534) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3408249) (lf 91266444738596) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 9371657643955939688476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 76974471151628) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 1125976880844013580) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 44533509398537) (lf 810734798842003486) (lf 137450899849266) (lf 44533509398537)) (node (lf 101717107957927) (lf 7600833264370896437278) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 88520753217558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578824415) (lf 84671925010446) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 84628054252200188107194376) (lf 1117004865827602499) (lf 1126015363751706706) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 9150666016837537234984) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 15972810785) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 294932) (lf 3162395) (lf 3162395))) (node (node (lf 105014032031887) (lf 5829873772398985314328) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762355195970) (lf 9298239976024551850036) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8255299691) (lf 801715503818244104) (lf 8255299691) (lf 8255299691)) (node (lf 3408207) (lf 10067279894) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9887652997286160605194) (lf 3359103) (lf 945853783786012708) (lf 9887652997286160605194)) (node (lf 3288702993) (lf 7822230220953321111580) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046594) (lf 141296640262156) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140754200477880) (lf 91268860657676) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161207443) (lf 1144006672785104936) (lf 950376) (lf 14161207443)) (node (lf 1515577) (lf 6863008537417445982238) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 891797397272313882) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 747675611254013966) (lf 3219847) (lf 3219847))) (node (node (lf 50031738707979) (lf 1135039055815114819) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 8043591158634331406380) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1071954578654478386) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 891810587452260372) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 8855148807692109463576) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 9298239979323086733370) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 74774038741000) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 82471157563414) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3506539) (lf 135250265948186) (lf 1204363)) (node (lf 1384489) (lf 8855247886883911794712) (lf 1384489) (lf 1384489)) (node (lf 1679501) (lf 9372063002007264231514) (lf 1679501) (lf 1679501)) (node (lf 1974385) (lf 8781451894593591590920) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 711652306357305368) (lf 130849669234724) (lf 43432789811215)) (node (lf 837769598330101906) (lf 9298077833243826683932) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 65426915254355) (lf 1107974028549603342) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144052860663316666) (lf 9076689873965052117004) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1252047977422454807) (lf 918829986596020270) (lf 1107983372787712050) (lf 1252047977422454807)) (node (lf 67624193450011) (lf 8043744273325080887326) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853203) (lf 11140382753) (lf 14832853203) (lf 14832853203)) (node (lf 3178765) (lf 945833994321805326) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 7895909104260166680592) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 8043708252224643252268) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1108000967859552338) (lf 1827037) (lf 1827037)) (node (lf 3277107) (lf 135247849947156) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92918464454789) (lf 3178869) (lf 945840591928442906) (lf 92918464454789)) (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 9127075848) (lf 14966972559) (lf 14966972559)) (node (lf 1675405039931916340) (lf 1125974681821478920) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 783713206245908618) (lf 774704902311346204) (lf 945847188192903206) (lf 783713206245908618)) (node (lf 12349513906) (lf 6420223629252828135454) (lf 12349513906) (lf 12349513906)) (node (lf 122609976631495) (lf 17247830036) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606779068) (lf 945833992576466958) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 963870386017198226) (lf 1144014369366499382) (lf 9076870049835984470086) (lf 963870386017198226)) (node (lf 4094124077) (lf 6715425583125804515368) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 13288128545) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 945838390622994452) (lf 3293461) (lf 3293461))) (node (node (lf 52228882915351) (lf 8043555114444149587984) (lf 52228882915351) (lf 52228882915351)) (node (lf 1745097) (lf 9298239972726016966702) (lf 1745097) (lf 1745097)) (node (lf 876579) (lf 1108016361022341230) (lf 876579) (lf 876579)) (node (lf 3211591) (lf 82470351699990) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 3506553) (lf 1107976775717404708) (lf 9597722763)) (node (lf 131404458746023) (lf 8855193845887406506012) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 1157509776025010188) (lf 14027448521) (lf 14027448521)) (node (lf 139654621749430) (lf 675616917167456268) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 82209907429036952849055752) (lf 1080950779504255006) (lf 130855172161606) (lf 82209907429036952849055752)) (node (lf 100617327796375) (lf 9150359766565317345310) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 88520753315862) (lf 5973401685) (lf 5973401685)) (node (lf 9445881518900173848766) (lf 9076491716680959082510) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 972878685320454294) (lf 1117005965339246659) (lf 130849266565224) (lf 972878685320454294)) (node (lf 4228341815) (lf 9372080988917983051816) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 1319028) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 130849265975316) (lf 3375389) (lf 3375389))) (node (node (lf 8191075032088930599054) (lf 6862891440528599253016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13826064583) (lf 8855401025763917086774) (lf 13826064583) (lf 13826064583)) (node (lf 62129722712109) (lf 74774575480840) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195219) (lf 7748434234160559046678) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112709673787531) (lf 3473791) (lf 97864319909924) (lf 112709673787531)) (node (lf 11879702701) (lf 9297969746852769595420) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 88520082227212) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056315) (lf 97865930522636) (lf 2056315) (lf 2056315))) (node (node (lf 945853788618670227) (lf 837764093187670060) (lf 950380) (lf 945853788618670227)) (node (lf 8120639541) (lf 9371765731446508404766) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 1157562553523453978) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 9530310670) (lf 3293443) (lf 3293443))) (node (node (lf 10404369013426501148682) (lf 1135043453861691459) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819226783) (lf 9371756731943835041836) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 1157560356110778418) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 945864778902454292) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 6715371531134182948888) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893214347) (lf 9371864833728054919240) (lf 13893214347) (lf 13893214347)) (node (lf 62129856700463) (lf 91268592222216) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440993) (lf 747682203089272858) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1155205) (lf 3309933) (lf 801725403315453978) (lf 1155205)) (node (lf 26940786647049) (lf 8855256894083166552088) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523106831) (lf 9372081028500401651824) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225898279995991730552880) (lf 891787499989942280) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9961448981879765196810) (lf 783709902542848024) (lf 108862791794726) (lf 9961448981879765196810)) (node (lf 102266796662930) (lf 9298113862040845713436) (lf 102266796662930) (lf 102266796662930)) (node (lf 47834326425623) (lf 141297579147284) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 8781596011980690964492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87421443301523) (lf 1116988373153112110) (lf 8781596043866528170054) (lf 87421443301523)) (node (lf 103916399648923) (lf 9150566932148176764958) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853147) (lf 1157540564095877158) (lf 14832853147) (lf 14832853147)) (node (lf 3244303) (lf 9224317870850037137422) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 6346391609265000529936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 9298122878036193493036) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 17247862888) (lf 1826977) (lf 1826977)) (node (lf 3424567) (lf 137447141703700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187435657) (lf 3162487) (lf 84670180851738) (lf 110511187435657)) (node (lf 12617908397) (lf 7526983236581629083676) (lf 12617908397) (lf 12617908397)) (node (lf 1712209) (lf 945844441561317384) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 639588115316588556) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837191354310794) (lf 954848888546943004) (lf 1071947978564812838) (lf 927837191354310794)) (node (lf 31339772796967) (lf 7895963155152276619294) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 135250735710228) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243663455) (lf 1107963581577723918) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 13745439023113) (lf 1116994970222805027) (lf 115455969525842) (lf 13745439023113)) (node (lf 8389107757) (lf 7896026211044618059816) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 14094180434) (lf 8389369941) (lf 8389369941)) (node (lf 3227927) (lf 82471156891668) (lf 3227927) (lf 3227927))) (node (node (lf 34636696838159) (lf 9371720687753653223440) (lf 34636696838159) (lf 34636696838159)) (node (lf 14295867525) (lf 9297996781644673400884) (lf 14295867525) (lf 14295867525)) (node (lf 62129453998121) (lf 76974940848136) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 747680008495218710) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1171595) (lf 3244411) (lf 14093533220) (lf 1171595)) (node (lf 1071953480082833550) (lf 7822194192156302082076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948557) (lf 9395511308) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 6567734521552385032204) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 1144001175226966046) (lf 14093713490) (lf 114908697059465)) (node (lf 135802505322663) (lf 8043564129339985739806) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 1157562553255018518) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 891790796242845710) (lf 1056889) (lf 1056889))) (node (node (lf 17044376608779) (lf 1080981565829988387) (lf 130849669234796) (lf 17044376608779)) (node (lf 4228309039) (lf 9297942734051098345516) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 17248993398) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 13288128532) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 9371648634557661675544) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 9372062982216054931510) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 693629111821877256) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342675) (lf 891795197376643094) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112710479093893) (lf 756683906732064784) (lf 1071965570347876388) (lf 112710479093893)) (node (lf 11879686313) (lf 7379535384781250838556) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 88520215658510) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727731871803) (lf 9396125708) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801187861) (lf 954857684640227372) (lf 135255903092846) (lf 46732801187861)) (node (lf 12416639157) (lf 8043618172535514284062) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1056804) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 135249460641806) (lf 3416479) (lf 3416479))) (node (node (lf 102814874558603) (lf 5829855753602429288464) (lf 102814874558603) (lf 102814874558603)) (node (lf 516153) (lf 7896044227642150830124) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 945864782056669254) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 108859436351508) (lf 3227943) (lf 3227943))) (node (node (lf 1315079681447600162) (lf 6420241640352802766872) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 119860593524874) (lf 9372026965513663807564) (lf 119860593524874) (lf 119860593524874)) (node (lf 13503521126143666798638) (lf 97865662087176) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3539297) (lf 84669374955546) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 40134926016521) (lf 3285391) (lf 891797395594592282) (lf 40134926016521)) (node (lf 97318121824393) (lf 8855392002071987912728) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929432590) (lf 725156514947497992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541424) (lf 945830695786921992) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9961593105864873598986) (lf 954846689523687448) (lf 130853024677926) (lf 9961593105864873598986)) (node (lf 29140480991253) (lf 8855419025868775440412) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1318932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 76973599424524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118208171548823) (lf 954862082686615587) (lf 108858899759174) (lf 118208171548823)) (node (lf 138001260109979) (lf 9372026940224896368670) (lf 138001260109979) (lf 138001260109979)) (node (lf 14967070875) (lf 91270270582822) (lf 14967070875) (lf 14967070875)) (node (lf 3440913) (lf 1125977980356362254) (lf 3440913) (lf 3440913))) (node (node (lf 846764701413228684) (lf 7895918111459421437968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105521) (lf 9298239971626505338924) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 135250735710312) (lf 1810593) (lf 1810593)) (node (lf 3375425) (lf 693636813235109910) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900803498022609028) (lf 3277175) (lf 9224443978236673507354) (lf 900803498022609028)) (node (lf 103365905588364) (lf 8043492070646436053020) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 1071945231127920648) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923153974) (lf 693631310173995020) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 44531361898509) (lf 1144000075715338268) (lf 11946262578) (lf 44531361898509)) (node (lf 65424633258007) (lf 6420241643651337650206) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 10066599958) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634616894) (lf 82472901722126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 48932092846101) (lf 1080973869248479299) (lf 1126015363751673938) (lf 48932092846101)) (node (lf 12685107357) (lf 9371783751342576058408) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 2105448) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 84669643309076) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550798358) (lf 7896125277042280857616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 8855392017465150701620) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 6567680476157833232392) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391821) (lf 115458787917846) (lf 3391821) (lf 3391821)))) (node (node (node (lf 24740957921293) (lf 3416479) (lf 950308) (lf 24740957921293)) (node (lf 1450033) (lf 6862972507520915324956) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 891801246301208588) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950812216) (lf 8781343810401557757964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850312) (lf 918826688061136936) (lf 135254024044626) (lf 7674638256168252850312)) (node (lf 9076653869361651925142) (lf 7822230222052832739358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 10805788698) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 78073110495246) (lf 2105593) (lf 2105593))) (node (node (lf 50029725442059) (lf 1144034160575987779) (lf 1108016358136643694) (lf 50029725442059)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 891810593559330866) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 15972810772) (lf 3440927) (lf 3440927))) (node (node (lf 270353) (lf 6641539518842936737816) (lf 270353) (lf 270353)) (node (lf 12101532535098593320968) (lf 8855419042361449857082) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13429788193594314408012) (lf 693629117190586376) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539287) (lf 8781596017478249103382) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7527046280383705464964) (lf 837748700024881168) (lf 115455969345572) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 8855274910680699322396) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 9529729038) (lf 1744981) (lf 1744981)) (node (lf 13946306041455445884986) (lf 137448349712396) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1243039680132481045) (lf 1080958476085649452) (lf 137455463252086) (lf 1243039680132481045)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 115459526115364) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 801718806245687310) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 8043465042451602014224) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056825) (lf 9297996777246626889772) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 1071965573770756166) (lf 778333) (lf 778333)) (node (lf 3375401) (lf 115455969345556) (lf 3375401) (lf 3375401))) (node (node (lf 1324083581899038754) (lf 7895981166252251250712) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 9127690248) (lf 140203907735727) (lf 140203907735727)) (node (lf 3260771) (lf 8781397861293667696666) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 141841429446666) (lf 3260777) (lf 10335649818) (lf 141841429446666)) (node (lf 11678318759) (lf 7379508360984463310872) (lf 11678318759) (lf 11678318759)) (node (lf 1712333) (lf 9298239996915272777818) (lf 1712333) (lf 1712333)) (node (lf 131957436039342) (lf 7748434226463977652232) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 25839664226315) (lf 1116971880478695440) (lf 130849266565156) (lf 25839664226315)) (node (lf 1378133375436873762) (lf 8043681221830785957916) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14832804051) (lf 1157540562485264398) (lf 14832804051) (lf 14832804051)) (node (lf 140204578660539) (lf 891789699281633292) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47832447000599) (lf 1144008871808360492) (lf 8781596032871411892274) (lf 47832447000599)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 10805477412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 891790799330131982) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539944263818) (lf 6641530507245635469328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 8855337969871575646252) (lf 1564849) (lf 1564849)) (node (lf 1056861) (lf 141301337882706) (lf 1056861) (lf 1056861)) (node (lf 3506479) (lf 7785480212) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1188989886728962057) (lf 3482023) (lf 9224263834251578359834) (lf 1188989886728962057)) (node (lf 101166412513416) (lf 6198817663272125448220) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714439) (lf 725164211529007112) (lf 16040714439) (lf 16040714439)) (node (lf 66528305913909) (lf 1071931485487693832) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198713999) (lf 1116976278525206552) (lf 8781541983078813581350) (lf 113811198713999)) (node (lf 103366442524850) (lf 9372026939125384740892) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804250415303) (lf 115459526115348) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946140) (lf 9529622542) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 118209782210711) (lf 1135006070465912884) (lf 108859436662854) (lf 118209782210711)) (node (lf 1126003273486450842) (lf 7379481348182792060968) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 11945787425) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 10066509844) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 6862963493724590800912) (lf 1302559) (lf 1302559)) (node (lf 14295867593) (lf 8043618181331607306286) (lf 14295867593) (lf 14295867593)) (node (lf 1712289) (lf 137449758998636) (lf 1712289) (lf 1712289)) (node (lf 3522881) (lf 801723200399769622) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3424633) (lf 91266713174052) (lf 1006739467)) (node (lf 97318524477583) (lf 6641584557038233780252) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 141296639574028) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 5682272791614206427148) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907356971112272592904) (lf 837756396606275614) (lf 115462009143366) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 7822194193255813709854) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 141297311350806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 6567734522651896659982) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119307280507017) (lf 1135019264605519939) (lf 1071972167820623954) (lf 119307280507017)) (node (lf 12684992669) (lf 9298239969427482083368) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 15973228654) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 108856349065236) (lf 3195163) (lf 3195163))) (node (node (lf 122606218076303) (lf 6346382606463792283672) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757849154) (lf 9372026952319524274228) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1630370142700273771) (lf 945830694041583624) (lf 1630370142700273771) (lf 1630370142700273771)) (node (lf 3457359) (lf 135249997512726) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9887797112474236461066) (lf 3383707) (lf 97863514603556) (lf 9887797112474236461066)) (node (lf 3288670225) (lf 8043591149838238384156) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157712302146) (lf 88520082161676) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153058410315055288) (lf 7305658327697637818380) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013756563) (lf 783720897659125804) (lf 16509747304) (lf 12013756563)) (node (lf 3825655833) (lf 8043600158137004769310) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 88521021653018) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 97866064740366) (lf 3227907) (lf 3227907))) (node (node (lf 10404224882845128286218) (lf 1144046255204073507) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 97867340349490) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 945853783786012692) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 9371657641756916432920) (lf 303139) (lf 303139)) (node (lf 14564270217) (lf 9372026955618059157562) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574827) (lf 1071931485487136776) (lf 69826572574827) (lf 69826572574827)) (node (lf 3318163) (lf 82471157596182) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9799024772) (lf 3178861) (lf 137449289236506) (lf 9799024772)) (node (lf 22542605918217) (lf 9150395792063801491480) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 9372081016405773746266) (lf 14832738445) (lf 14832738445)) (node (lf 62129856946281) (lf 801715508247674888) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863553039) (lf 774702701744513048) (lf 1126030756914511908) (lf 43433863553039)) (node (lf 102266796671155) (lf 9371864809538799108124) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426915254295) (lf 1157562552718147598) (lf 65426915254295) (lf 65426915254295)) (node (lf 138555311210682) (lf 9224263826554996965388) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10256777044239291973655) (lf 927837185984978990) (lf 97864320385074) (lf 10256777044239291973655)) (node (lf 67623924949019) (lf 8855401012569777553438) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 11141390374) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 8781596013080202592270) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 8043483056850111528976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 8855392013067104190508) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1157560358258262098) (lf 1827033) (lf 1827033)) (node (lf 3309875) (lf 137447141638164) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 9224317877447106904090) (lf 110510650499205)) (node (lf 59927477723173) (lf 6715326497336932417564) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714383) (lf 10805641224) (lf 16040714383) (lf 16040714383)) (node (lf 1675407238955171892) (lf 1071931485890396168) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927828394321764490) (lf 810733699330375708) (lf 945847188461338662) (lf 927828394321764490)) (node (lf 12617949362) (lf 6641584558137745408030) (lf 12617949362) (lf 12617949362)) (node (lf 135804653068499) (lf 10805411860) (lf 135804653068499) (lf 135804653068499)) (node (lf 140754468700348) (lf 78072305057806) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 963870386419859607) (lf 918836583665786938) (lf 9224444002425929318470) (lf 963870386419859607)) (node (lf 4094124061) (lf 7527082322370501181480) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 13288874054) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 82470351585300) (lf 3326229) (lf 3326229))) (node (node (lf 34636696870927) (lf 8855211853688846254096) (lf 34636696870927) (lf 34636696870927)) (node (lf 14295834757) (lf 9372026949020989390894) (lf 14295834757) (lf 14295834757)) (node (lf 194620672196642) (lf 1126030759531855982) (lf 194620672196642) (lf 194620672196642)) (node (lf 3260743) (lf 1071939182068531222) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10403029131) (lf 3539321) (lf 1125991174495322148) (lf 10403029131)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 88520081571852) (lf 16174948559) (lf 16174948559)) (node (lf 136356019486902) (lf 675616917704327180) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 79724190736521) (lf 1116979577059827742) (lf 13288505414) (lf 79724190736521)) (node (lf 135801968418983) (lf 9297933719155262193694) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 141297311449110) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 747675606019506190) (lf 2105473) (lf 2105473))) (node (node (lf 7969822190145161576584) (lf 1135020364117164099) (lf 7785513064) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 6641611587432091074604) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 2105460) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 11140382740) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627843104918) (lf 7526974227183351070744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362935495) (lf 9150548930943806783542) (lf 14362935495) (lf 14362935495)) (node (lf 68726792478797) (lf 82472499068936) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227987) (lf 801723204292198422) (lf 3227987) (lf 3227987)))) (node (node (node (lf 86321394720901) (lf 3506559) (lf 1107983372787269668) (lf 86321394720901)) (node (lf 11879702697) (lf 9371756723147742019612) (lf 11879702697) (lf 11879702697)) (node (lf 120410819158163) (lf 141296640360460) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827377979483) (lf 108861046964236) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 900814488306475052) (lf 16509747308) (lf 29139004497941)) (node (lf 3825541145) (lf 7379535385880762466334) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 91270269943844) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 9530343438) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 1144050653250650179) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 7379535393577343860780) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 1157562555134066738) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 108858631045140) (lf 3326245) (lf 3326245))) (node (node (lf 10773132750418941878306) (lf 7379454317788934766616) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14698520715) (lf 9372026963314640552008) (lf 14698520715) (lf 14698520715)) (node (lf 69826438094895) (lf 7748380183268449107976) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473761) (lf 10335059994) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1122313) (lf 3342701) (lf 8781451904489196240922) (lf 1122313)) (node (lf 57727112224777) (lf 9150404799263056248856) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 9372081032898448162936) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279994892218925104) (lf 8781541966586139164680) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9961593097067841052682) (lf 810731500307120152) (lf 115459861659686) (lf 9961593097067841052682)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 10804822036) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084797) (lf 945832895347048460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615582834835) (lf 1144009971319988270) (lf 945864781184254022) (lf 100615582834835)) (node (lf 138001394393267) (lf 9298140884738121613342) (lf 138001394393267) (lf 138001394393267)) (node (lf 14967070931) (lf 91270270484518) (lf 14967070931) (lf 14967070931)) (node (lf 3293455) (lf 78072574181390) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736280076) (lf 6715326490739862650896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 8855419034664868462636) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 130852689133672) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 84672461881366) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261177481) (lf 3211639) (lf 1107970178648211482) (lf 110512261177481)) (node (lf 11812577420) (lf 7600770212876601507868) (lf 11812577420) (lf 11812577420)) (node (lf 5436465229) (lf 88519813693448) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 78074720927756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1187857) (lf 981870486714081308) (lf 108863597101106) (lf 1187857)) (node (lf 65424767508503) (lf 8043537107742221467678) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 141303753916436) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243663423) (lf 1125977980355641358) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 31337759301653) (lf 1135009369000722467) (lf 1071972167417921618) (lf 31337759301653)) (node (lf 8389107741) (lf 9150404808059149271080) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 17248698450) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 10334978068) (lf 3277079) (lf 3277079))) (node (node (lf 52228882882575) (lf 7379481334988652527632) (lf 52228882882575) (lf 52228882882575)) (node (lf 1679493) (lf 7822320306140008218676) (lf 1679493) (lf 1679493)) (node (lf 66527500509225) (lf 7748263089678137262088) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 8781397859094644441110) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1269899) (lf 3277179) (lf 852004) (lf 1269899)) (node (lf 1071961176731410574) (lf 7895981168451274506268) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 10805673996) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393833) (lf 7305604284502109274124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97316510998665) (lf 774711499381112872) (lf 14093746258) (lf 97316510998665)) (node (lf 135802505322647) (lf 9297942726354516951070) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 88521021095962) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 945833992576598030) (lf 1056881) (lf 1056881))) (node (node (lf 32437673631771) (lf 1117010363385823267) (lf 1126030756914511980) (lf 32437673631771)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 16778215457) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 14093533204) (lf 3522845) (lf 3522845))) (node (node (lf 270367) (lf 6198817661073102192664) (lf 270367) (lf 270367)) (node (lf 12101532535098593321030) (lf 9372080996614564446262) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727060930605) (lf 84671522357256) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424597) (lf 9224263832052555104278) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552966797) (lf 774698305241579536) (lf 108859436351524) (lf 112711552966797)) (node (lf 11879686289) (lf 7600896313666168111132) (lf 11879686289) (lf 11879686289)) (node (lf 117661972979858) (lf 141296773791758) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827243499579) (lf 130851279847436) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1243022086335823893) (lf 963864884028997667) (lf 137454926381166) (lf 1243022086335823893)) (node (lf 12416639145) (lf 8855274911780210950174) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 2105380) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 137448483930126) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 6346364587667236257808) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 8043618180232095678508) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 108862456528966) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 1107994367903711252) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 13826097290) (lf 9372062994310682837068) (lf 13826097290) (lf 13826097290)) (node (lf 13503584177088541343790) (lf 108860778528776) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3162467) (lf 1071941381091786778) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 40134926082057) (lf 3309935) (lf 891797395863027738) (lf 40134926082057)) (node (lf 101716168335497) (lf 8855401009271242670104) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448519) (lf 1157502079175065608) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011731607728) (lf 8781596009781667708936) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 87420906365067) (lf 981868287690563608) (lf 11141021734) (lf 87420906365067)) (node (lf 64324987412517) (lf 9150566931048665137180) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 2105364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 1071933684913651724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782161559) (lf 954862082686738484) (lf 1071965570348154950) (lf 118209782161559)) (node (lf 855787295844221082) (lf 9372080983420424912926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119123) (lf 141298385190950) (lf 16846119123) (lf 16846119123)) (node (lf 3457297) (lf 1071934784425279502) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084556) (lf 8043492064049366286352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 141303753916520) (lf 1777873) (lf 1777873)) (node (lf 3408193) (lf 8781343815899115896854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294115631236) (lf 3309943) (lf 11140382756) (lf 900812294115631236)) (node (lf 1433647) (lf 8855148809891132719132) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 88519813791752) (lf 5436448841) (lf 5436448841)) (node (lf 1684412239320891446) (lf 9395404812) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 26939175854089) (lf 774706001822973982) (lf 130853829984306) (lf 26939175854089)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 10805755926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186097745982) (lf 675618016410648590) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 84628054144109948558278664) (lf 1117002666804314179) (lf 1071972167417954386) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 9371864816135868874792) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 884769) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 1071941381091704852) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614550798350) (lf 9371864802941729341456) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 9298113875234985246772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 7748272096877392019464) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457357) (lf 10067181590) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143965709) (lf 3441021) (lf 16509747236) (lf 42333143965709)) (node (lf 3288719401) (lf 8043564128240474112028) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 945844441829752844) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 9395535884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252833928) (lf 1080956277062172707) (lf 137453047332946) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 7896017198347805163550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 17248239642) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 91268994875406) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 1117024657037197347) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 7600869300864496861228) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 1157540564901183538) (lf 8523604055) (lf 8523604055)) (node (lf 3473695) (lf 950292) (lf 3473695) (lf 3473695))) (node (node (lf 1319071) (lf 6862900447727854010392) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 9150566947541339553850) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314407980) (lf 9127100424) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359067) (lf 945838392905187350) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7527046286980976582794) (lf 954842291477438480) (lf 1071972167417741348) (lf 7527046286980976582794)) (node (lf 16174686353) (lf 9150422815860589019164) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 10805690382) (lf 64327135158293) (lf 64327135158293)) (node (lf 13946297033705294348346) (lf 801717706734059532) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1243039680132513813) (lf 1116987273641295907) (lf 7748524321546269409330) (lf 1243039680132513813)) (node (lf 12416622745) (lf 7822338308443889827870) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 10805379108) (lf 67626341195803) (lf 67626341195803)) (node (lf 3383707) (lf 801718806782558222) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868939) (lf 8855121781696298680336) (lf 120409073868939) (lf 120409073868939)) (node (lf 1056817) (lf 9371783753541599313964) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 108862456627270) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 1071972167417741332) (lf 3424553) (lf 3424553))) (node (node (lf 1324087979945549858) (lf 8043555118842196099096) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 59929625468941) (lf 9372026969911710318676) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507191861423) (lf 130851011411976) (lf 132507191861423) (lf 132507191861423)) (node (lf 3309923) (lf 97866870046746) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 1138821) (lf 3309929) (lf 130852219371546) (lf 1138821)) (node (lf 12215189671) (lf 7822230218754297856024) (lf 12215189671) (lf 12215189671)) (node (lf 14027432077) (lf 9372026973210245202010) (lf 14027432077) (lf 14027432077)) (node (lf 1144046262788145326) (lf 801715507442368520) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 43431850270731) (lf 1134986279256612880) (lf 7785512996) (lf 43431850270731)) (node (lf 102816619602099) (lf 7822338307344378200092) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960776315090) (lf 88520216346638) (lf 120960776315090) (lf 120960776315090)) (node (lf 139654890217690) (lf 8781541968785162420236) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 47832447049751) (lf 810743594935025710) (lf 945853786067976242) (lf 47832447049751)) (node (lf 1531963) (lf 9298086841542593069086) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185242) (lf 137449758998564) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3293449) (lf 9224263827654508593166) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 6862891436130552741904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 9150485875051465343020) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 115459526328402) (lf 1056857) (lf 1056857)) (node (lf 3162419) (lf 137447141605396) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152083657228297) (lf 3506545) (lf 945840591391571994) (lf 9740205152083657228297)) (node (lf 828759099802173576) (lf 6346391615862070296604) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13893165199) (lf 88519813136392) (lf 13893165199) (lf 13893165199)) (node (lf 68727329169461) (lf 1071931485487726600) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124955787) (lf 1143997876692082712) (lf 9076689888258703278118) (lf 113810124955787)) (node (lf 103366442524850) (lf 9372080982320913285148) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311441649815) (lf 115457378631700) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468946108) (lf 801718802353127438) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 819742003801809042) (lf 927841584031490102) (lf 1126008766681940038) (lf 819742003801809042)) (node (lf 1126004372998078618) (lf 8855220874082240544808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 11946696754) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 801723200399654932) (lf 3227925) (lf 3227925))) (node (node (lf 17044242358287) (lf 7379472327789397770256) (lf 17044242358287) (lf 17044242358287)) (node (lf 1679561) (lf 9297996778346138517550) (lf 1679561) (lf 1679561)) (node (lf 9445732885817342951584) (lf 130852689182830) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 891795194289356822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 1071947978161569828) (lf 1812045835)) (node (lf 131403519221927) (lf 6715371533333206204444) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 725162012774154252) (lf 7583965201) (lf 7583965201)) (node (lf 140204310192311) (lf 82472767504396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849072140) (lf 918821190502998046) (lf 13288407110) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 88520753250326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 7305604285601620901902) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828750302635278472) (lf 981897974504865859) (lf 9076870056433054236754) (lf 828750302635278472)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 17248927854) (lf 16980353237) (lf 16980353237)) (node (lf 3244315) (lf 6979616788) (lf 3244315) (lf 3244315))) (node (node (lf 122606218043535) (lf 6420169582758764707864) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 9372080995515052818484) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 74774038609928) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539279) (lf 137449020801046) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9887797121270329483274) (lf 3408255) (lf 97863783039012) (lf 9887797121270329483274)) (node (lf 7583703081) (lf 8855247889082935050268) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846519874) (lf 141296640294924) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1153058410315055288) (lf 7748380185467472363532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161240211) (lf 810742495423397932) (lf 16778215528) (lf 14161240211)) (node (lf 8120639543) (lf 8855256897381701435422) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 141297579786266) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 108861181181966) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033204142090) (lf 1144046255204073539) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292319) (lf 9150395803058917769260) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 141299190497330) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 97863514603540) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 6420223625954293252120) (lf 319523) (lf 319523)) (node (lf 972891882211819656) (lf 9298276008120105762874) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826572574799) (lf 74774575611912) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375457) (lf 1107967979624955926) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 9463472261) (lf 3195245) (lf 7305712378589747757082) (lf 9463472261)) (node (lf 57727112241189) (lf 9297969744653746339864) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 9298276037806919712880) (lf 14027432077) (lf 14027432077)) (node (lf 62129856913457) (lf 9076599799773481287688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43433863536651) (lf 774702703288090648) (lf 1126035154961088548) (lf 43433863536651)) (node (lf 100067639189650) (lf 8043708243428550230044) (lf 100067639189650) (lf 100067639189650)) (node (lf 52232641470535) (lf 88521021014036) (lf 52232641470535) (lf 52232641470535)) (node (lf 139654822838458) (lf 945832894541742092) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1252047979033067543) (lf 963865983540813870) (lf 945864780378947654) (lf 1252047979033067543)) (node (lf 94905178124558541550665754) (lf 9371909846634584522782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 17248337958) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 945833994858676238) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 9371648630159615164432) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548449) (lf 9150539918246993887276) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1157562557281550418) (lf 1827025) (lf 1827025)) (node (lf 3326259) (lf 130849669234708) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261111941) (lf 3309941) (lf 84669643948058) (lf 110512261111941)) (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 801729253485199368) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 9224443968341068857352) (lf 2023543) (lf 2023543))) (node (node (lf 927837190414786698) (lf 837755297094647836) (lf 8781596026274342125606) (lf 927837190414786698)) (node (lf 12617973941) (lf 6715371534432717832222) (lf 12617973941) (lf 12617973941)) (node (lf 122609976631447) (lf 10805477396) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 78072573493262) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851410) (lf 1080966172666970147) (lf 1107994367904088134) (lf 963870386419851410)) (node (lf 8389107771) (lf 7822230227550390878248) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 17248600134) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 82470620020756) (lf 3162391) (lf 3162391))) (node (node (lf 52228882915343) (lf 9150359758868735950864) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646725) (lf 9371765743541136310324) (lf 1646725) (lf 1646725)) (node (lf 66528037642313) (lf 141303753916532) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 82471157006358) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155211) (lf 3187075) (lf 11945787428) (lf 1155211)) (node (lf 855780697969049742) (lf 6862963500321660567580) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 141296639705100) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371592886) (lf 693631310845132812) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 97316511015053) (lf 1116979577060089886) (lf 135253218738246) (lf 97316511015053)) (node (lf 135801968418967) (lf 6715398556030482104350) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 1157560354231730198) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 9529753614) (lf 1056895) (lf 1056895))) (node (node (lf 972878685320454280) (lf 1144027563506122819) (lf 130849669234792) (lf 972878685320454280)) (node (lf 4228341791) (lf 7600842279266732589100) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 16509747233) (lf 16980353181) (lf 16980353181)) (node (lf 3440925) (lf 91266444738580) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104910) (lf 8043483061248158040088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14362984647) (lf 9371909859828724056118) (lf 14362984647) (lf 14362984647)) (node (lf 68726792478765) (lf 8781325793804024987656) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277139) (lf 8781451902290172985366) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112709673787525) (lf 3539327) (lf 945864778902454308) (lf 112709673787525)) (node (lf 11879702673) (lf 6863008536317934354460) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 1107974028415385612) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827377979451) (lf 115458116829196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 918828887084392492) (lf 16778215532) (lf 46731190542357)) (node (lf 8120639529) (lf 7600896314765679738910) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 294945) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 130851414065166) (lf 3326211) (lf 3326211))) (node (node (lf 102814874558611) (lf 1144052852273938499) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 7527109346167288709164) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 945864778902454305) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 108858899480596) (lf 3162407) (lf 3162407))) (node (node (lf 1315075283132653602) (lf 7895963151853741735960) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14698537099) (lf 9372081006510169096264) (lf 14698537099) (lf 14698537099)) (node (lf 13503584177088541573198) (lf 8781397851398063046664) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3490145) (lf 801725399423025178) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 22541666230281) (lf 3211631) (lf 801725403852324890) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 9371765728147973521432) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12322920488879407095878) (lf 88520216551438) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 132507191877809) (lf 9224263824355973709832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105863934074890) (lf 837753097467224088) (lf 11140923430) (lf 9961593105863934074890)) (node (lf 31339638579237) (lf 9298122869240100470812) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907527) (lf 17247272980) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732019261) (lf 9076743917160580661260) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 118207768879251) (lf 837768491234181172) (lf 9076743949046417866822) (lf 118207768879251)) (node (lf 105015911276699) (lf 9371927861033094037534) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356819) (lf 141298385092646) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375377) (lf 1071934784022577166) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736230924) (lf 6862900443329807499280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 9298140892434703007788) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 10805477480) (lf 1810641) (lf 1810641)) (node (lf 3522875) (lf 6567734527049943171094) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110512261243017) (lf 3228023) (lf 1125984577426128922) (lf 110512261243017)) (node (lf 103365905588364) (lf 7822131141761518780444) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 141296371826696) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 7305550241306580729868) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9346855575561) (lf 1116978477548199964) (lf 115460666966066) (lf 9346855575561)) (node (lf 30239992635415) (lf 8855193846986918133790) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 137449758998548) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975227967) (lf 5682272792713718054926) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 31337759301641) (lf 1135009369000796218) (lf 115456506396754) (lf 31337759301641)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 852001) (lf 8389369933) (lf 8389369933)) (node (lf 3326231) (lf 801725399422943252) (lf 3326231) (lf 3326231))) (node (node (lf 86440483642843358226989070) (lf 8043618164838932889616) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1745029) (lf 9150485879449511854132) (lf 1745029) (lf 1745029)) (node (lf 1621361844068098120) (lf 5534662808028219293704) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490121) (lf 97866601611286) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155085) (lf 3375485) (lf 884772) (lf 1155085)) (node (lf 8781505959783715618958) (lf 9297933718055750565916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 17248124940) (lf 16174948553) (lf 16174948553)) (node (lf 66528440295481) (lf 7748326142271943819276) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7674566190327676371080) (lf 783718698635870248) (lf 130855977467986) (lf 7674566190327676371080)) (node (lf 135801968320663) (lf 6715425577628246376478) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 1157516374034399258) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 78072305188878) (lf 2105599) (lf 2105599))) (node (node (lf 50029859676187) (lf 1135024762163740707) (lf 135247850012780) (lf 50029859676187)) (node (lf 8523341879) (lf 6862999537914772619308) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 16778535034) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 851988) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 6346391613663047041048) (lf 270365) (lf 270365)) (node (lf 12101460473106039095304) (lf 8043699252721969889338) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129722466349) (lf 693629116385280008) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 945838392099880982) (lf 3359063) (lf 3359063)))) (node (node (node (lf 6346382602072256233604) (lf 783705504496336912) (lf 1107994367903711268) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 7896044218846057807900) (lf 16174686381) (lf 16174686381)) (node (lf 119860996235410) (lf 88520215789582) (lf 119860996235410) (lf 119860996235410)) (node (lf 67627146502203) (lf 9396191244) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1243039678521868309) (lf 981879282807103532) (lf 16509747316) (lf 1243039678521868309)) (node (lf 12416639129) (lf 9150422816960100646942) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 97867339808804) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 7305712371992677990414) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 6420151563962208682000) (lf 120407194820755) (lf 120407194820755)) (node (lf 1056831) (lf 8855274919476792344620) (lf 1056831) (lf 1056831)) (node (lf 14966972575) (lf 141300532576326) (lf 14966972575) (lf 14966972575)) (node (lf 3309863) (lf 1126008766681628692) (lf 3309863) (lf 3309863))) (node (node (lf 30239724216359) (lf 7527046284777389129752) (lf 30239724216359) (lf 30239724216359)) (node (lf 14631403658) (lf 9372081008709192351820) (lf 14631403658) (lf 14631403658)) (node (lf 13503584176538449985582) (lf 115457848393736) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3195235) (lf 84670180261914) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1188972293469110281) (lf 3342703) (lf 8781541976481743814682) (lf 1188972293469110281)) (node (lf 828759099802173576) (lf 9371909843336049639448) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040730831) (lf 725157614459142152) (lf 16040730831) (lf 16040730831)) (node (lf 140753663295664) (lf 945830696323792904) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 96216999387275) (lf 1080947480969109528) (lf 135251071254566) (lf 96216999387275)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 97867339808788) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 9224443970540092112908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100615985488019) (lf 981883680853491747) (lf 108859436630086) (lf 100615985488019)) (node (lf 1126004373065261234) (lf 6641602578033813061672) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14698569883) (lf 1107976778603741222) (lf 14698569883) (lf 14698569883)) (node (lf 3490065) (lf 9076870019049658892302) (lf 3490065) (lf 3490065))) (node (node (lf 990895282853224602) (lf 9297870661063897497616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 9298276000423524368428) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 137449758998632) (lf 2105561) (lf 2105561)) (node (lf 3440961) (lf 693636813771980822) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294652502148) (lf 3342711) (lf 801731996492808228) (lf 900812294652502148)) (node (lf 61026049777679) (lf 9150296715071022415900) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965261) (lf 725157614727577612) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537855774774) (lf 801717702841499660) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 26939175837705) (lf 783713201077731358) (lf 11946328114) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 6862963501421172195358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 17248206870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711701987074490430) (lf 8781325797102559870990) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84628054252200188107210772) (lf 1080976068271767619) (lf 115456506429522) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 9298140890235679752232) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1319020) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 84670180179988) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550765582) (lf 9372026932528314974224) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12027664488512367419458) (lf 9150548929844295155764) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7449976939) (lf 675614712372822024) (lf 7449976939) (lf 7449976939)) (node (lf 3539277) (lf 10067214358) (lf 3539277) (lf 3539277)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 16778215460) (lf 42334217707533)) (node (lf 3288719377) (lf 6862999529118679597084) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 1157540562351046668) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 801717702841630732) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10403111059) (lf 1080956277062393896) (lf 884840) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8043591150937750011934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384981) (lf 801729254693158938) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 7748380186566983991310) (lf 3162371) (lf 3162371))) (node (node (lf 50029859659787) (lf 1117024657037197379) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325103) (lf 7822230229749414133804) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 97867340251186) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 16509747220) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 7895918115857467949080) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 13429734148749316948012) (lf 801715503818375176) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391835) (lf 82470620692502) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7527046286980775231620) (lf 963849490866397200) (lf 7248609316) (lf 7527046286980775231620)) (node (lf 1466419) (lf 9297996768450533867548) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 17248141326) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13946306040904549089338) (lf 801717707270930444) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1237015) (lf 1116987273641484332) (lf 891810590539431986) (lf 1237015)) (node (lf 16711622837) (lf 8043699237328807100446) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 17247830052) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178761) (lf 7748524301755060109326) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 9297843639466133225488) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 7527172396562072010796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 1107994370789785670) (lf 778321) (lf 778321)) (node (lf 3522857) (lf 115456506216468) (lf 3522857) (lf 3522857))) (node (node (lf 1324087980348203042) (lf 7379481339386699038744) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1495254456089575501) (lf 9372081013107238862932) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 140203773255855) (lf 9127755784) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342691) (lf 108861986488346) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p31713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3044366811324ba045c08a80e101c6037c58d8aa518022ebc32784cf0c6a0b9c1aa8ce91b1a35ac0ab815523762f9432d9225109a0b0616086fb0f29497e92f9261809e00323c8c8650f21497e2cf839d072e003c0a7525d8b320e741c8925b01be067a92dc39d072e167c0a5473f8fe21cfa92cc053001930de2d98c36a4af04748f65239866a065a68ec62324712e266b38d1d072e0e2466682d91711495692787e6a4a71cec42387ea8def1bdc38e52518df61f8a927c8650ead491e0a1924d032d20d6428883497eb0c345d54173809a05ca5d0c6dd0db21b5c5fa8ba11825489e06e89be986f006c61b51a1897e19225d0c5d717412fd636e86d717e9364e36e86db0dae30445108b4717da16d400e8c3697eb174c2ec8b9c97e7188c8d04beb872e0e441524b89856e2eba59ec6fb0e412a361cd86d70db22fdc36e8bf3072208ec5c485d51a8126f692486d70db62fd436c8bf70dba2fcc1cd8397171217546c985af0b622fac59e8229006a00bc4de9247151a489c027807aa2e745cc2d647f58fea16b2926c74d10b61ce2925c6f7104549261cd83910465491e0c5822b0baa016c0408c66a48b039c006524387b621243dac8250f6929b607880ef14d94906007800ca47f1ecc423882097ab00441144bd3872e0e441574baf9a9a1b5c36d8bd30db22f541cb83910c460abc5d7523d81be003291dc055001948e619886a0a46f0cd429d865f0d4248d6421923390b62162918c5e304a948be37d8740996b32d432a8caaa45b16bc69d522ba3be210a914c84f0fe9489e2cc839d0722068a912c39107122c9c19052238636039414947cf80a20622374c467000a1f3c40d86e8a44307040c047ab8ede1bfe42786fe83ff1dc40ff47798ef21eac1e1521f81ce4876028800ca4370a8c0f952198dae15d42d34a578a5e154c3f7433386660cbc1958a568667293c1998a7ea42f1b4c26785530b1148561bf865d242721143cf47ef8fde065a900c5910dae48020b9c3890b22073a0b7c17302de0032908c1df033d483e2c491e110c61f9a906c34103be05c40cf520983be150c904520b84d608da904c5690b4d061627384868307061400581828c3f1b7422b861ea40f1b7430f5205992e32541cf52038c1a17ca8fcd1f906fd48063018430a3ff013403b51fd899e1fba8f9c6fb0fe5211637a88448fdf16243a6885b0fd106468f981908df31be43f78588a3f70dfc8f091f98f36218e43288628e8b1d14398c8510e61199e2768666a3ef05ac3e6874790721d1a684c31905920a32627c31905920a4a626cc4f189a0e7a683cd071a120e7a8fac1e123da167c1cf414783c2051a0e4c1dd039147ce3a9837f0df21e8a8f8c54b0d5927560ee81e113a947be6948d27073d343e6868d0f073d327664d8c9d073d05360f084ef029947b60f0814ca3d70d7c19151e983ba0d840e451e78ee6479641c8712a3c71b0432846bf8d9e158435f51e18d9e1afa8efc85b0e99477636a861306fe208c41287a0a3b71b4436a85dca3b31f348ebc83910a547562c487dd10ca1f9a3ebc8650fad1f0643287c08ddb1f4431686ed105d2036427880ca3a71dc40fd47f78fee16b28e8c7750e6b206c39a51cf847e31fa8e6c5990b2203a40728524a3970e6c1c8801304752c9e0fa86dd0dae0e6c1c48b270c02180c216824e8f5f1f943d751c9a32e1dba378c6f10ef1471e3bc83c50f571bc43d846e38dc60e843d583c4a2c70e8c8b151c5834e05ac04d87450e23214438851c383ce45da8e0c7af0fca1dda8dfc6e9000946f6008800c97a31b7436d85b30b6a2f428c5c3a3231546de36e86d70c01462e2489163878a119c8b0c7ab10a21f2a593c6d90dae2c9c34346df8dbe0012594c5bf0b591db6378876c964f2c9c69a84f30db21b5c3448d3b1a820e441c4831d03ea0e6c12883970442079c36e86db0dae351c6a6916322c218345948655236e354c8c58b3088cb0e8c232517d800a45f40f94723909e1c8a0b4c047031a05a28d4c1e7235146ee1d186230c420a0c8d58464a3731f943e851b7874618948d947fb8ff616b28dac3a30c4e46ce2d684650ff71fec8d8c81b0f9d1dc62d6877110a21fda8d7c31d0d1146b61d18467050a46ae3e887e50f1946a611f81fe964f1b6436b8b270d11469e10781fca34b079c15c8bab8b5a2eac14251a3802600328d0c0f11961467e0c680fca33b459c3c4519b8ff616b28ccc787232f213c3b15195a322464e5d585aca3230a74141470b909e1c2a8c7c29f231b16b41418bab8ff61e2e40d878a8dcb20e43724b518dba1b645d58b50964f0e441c4831d01d2351c8b18397073607d4110839104660e2412886dd1a8233d469d860d16462c9c117823f18ae31fc5a4c01322f52ca636e86db0dae2d245a185e91651462e143864aa3131b9400251878db61b5c2588648a30b03a41494bab8dba1b642eb85d9175545d60ff8b53a2ea1dc25a8cb530ba62d428c1c5ad0ffa1bae37686eb00094606070800ca2ff00148bec763109e1b7a8bdc04b001945e61e291778f5645d637186e18dc200128b9c7f722e321443d546e78dce45be3fc85aca2db192416784bea2d712cc23c516990721fe28b3c8510ee145960f38d0ea2c734ec1078cf4a2c316fc6a0515f83ce07fa140c1e9050111861d18460a2bb110c13385b30c25) (ReplayFast.packedGroup 6 0x26fc0548bad04be18d437e87dd0a1219ac27980e700aa062c0c38391063d18d605e80ff0db21b5c36e8c13066a14ec0eb839b072e0e441c487170e9603240c98015026647d4510433189e606e402a818b0db21b5c36e8c1306622f940c3867301ca1bca198c4f3037201540a880bd01fe062c36e86d70b3e16441ce8397071218d437a80e5030207440a58331144203b40778bc517fa0a1c5d7810518021b6c36b859f0b22192c262842707960eb400646f587220e2418f4331817a03fc08986dd0dae167c1ce8397029631141988a208de706e40a886d90dae1b7460983350a761b6c60886cd072e0e4428387dd0dfa215c34e862305522f1231ac4f30db21b5c34341b9817a03fc08986dd0db21b5c2c8839d0712073458d81b9180e055c2ac8c4b0dea28840808baf066203b45e286350d0e33aa31ac6d90dae1b746098391071219ac3398be5050e0c82198c6d70db61b7460882f109ba1b6460983350a76075c08986cd0b460e741cd81930e9a1bcc39c87e90286162400a80c1244d06e605e80ff0dae1b742cf839d072e12040dc86d70dba0e242c880bd01fe0e740e68b1b0db216640818c01066218d45fe84690d121492198c6d70dba06e41988bfd0c6b03bc64941b98dae1b741c48591017a03fc1ce81cd16360e440aa8be50c6a2ff437a8a2101de06e433583228deb02f407f925a8c6b1b5c36e83890b2202f407f839d039a2c6c0aa8be50b3e0e5c198848182962882198c6d70dba0e242c880bd01fe0e740e68b1b0db2304c36d8c110d9a167c2cc84dd05e2040c0808c01175e11a426085250c5e19ac1758623178a0a1c5f542eb866a14ec34e92350cb506e636c86d70dba304c19a853b0db63044366862109aa1a7442e81b78dea1f54240411f8dba1b5c00883a907662fb45fe81b7037102f60898c57017a1b5c36e811307220e6c11d8b9d045e33d205ec6d70dba02f437988590db2304c29d86db18221b3468e811e854b014491e41b98dae1b742d1839b073a044c06e89bf0b3e0e5c0a78c23003228820dbc6dd0dae167c1ce839701de053c51040bd8dae1b7405e811f97a62f1205ec79d0eb21ce436c86d70dba304c19a81d702261b6c60886cd0b460e741cd82eb023e28840db857d099e13646008bed24b6046c08e8b1b175e0d541bf81bf010603644df80bd0dba1b5c2cf839706ea099405c8b47037e00dc58d811b23d902f636b86dd0db630440db84d917da133c600857d0e72047c51082eb0f3a1d6436c8c13066a075c08986cd1892046c08e8b1b175e0d541bf81bf04ca02f45a38037183906de36b86dd0db6304436c8c130c46044c636839d072e1b5c36e86db18221ce408f8a210b3e0a940a582eb0db2304c31186cd1086196c3ce8759066a075c08985a3073606340dc8c010236047458d8baf06aa06dc1bf808301720cc20dcc7e90eb21b6436b86dd182614ec0eb81130db6304436685a3073a0e6c31a8baf02322c6c2af85890372020c05d833181b226fa152c6d70db61b7460886d91712304a08fc2eb03ae1374076813e82271b6436b86dd18261b6c6088057022628840ec84dd05e22fcc5e282a519d20a9400986d70dba047c58d8113144207642cc839d0722067c0a8804d02de0cc40068be510ae05c41a786fd180e1d5c2ac81ba86631b6436b86dd18261b6c6088bf3178a188c19880130d9a01340b7800d17ca05c4603852d0ce61a72152c6d90dae1b7460986db18222fcc5e286230026047c58d811314420bc426e80570d9a0e5c1c480ff02022ebc15282db0c5e196c42186f30e9a35ac5528ccd009a364c0064d6b83b214ec0769238999b16641ce8391033d0a9636e86d70226288408f8b1b0206300407f8bf3178a004c152859f0b3216441ce839124261304074800d009601346b580ed1926069c63a4bf397d6004c36b86dd023e2c6c0898a21244a013c00680e105122fcc666522597d6004c36b86dd0db2304c36d8c110b3e16643108bfd090e03a49304cb5996a32c2909c6db0dae0b3432551bb83b2491a536c0df009a003239dc37f02821e7c0b9c8470e75047e0b9811f234616441ce838901c203940e6411f82e60e5c1c48a6d23760b6c08f91a2a37729b41528591073a0e2416b81d116921b5c36e83890b220e7453682a505ae07340898a211b27039c3ca4a6d8dae1b6c3258a6c8f2b1b6436b86dd18261b6c608859f0b320e5c1c882a9090e1e52536cbaf02e629b48d14ce9954a14ec0769239249a04fa667c79f06fd29b636b86db0dba30442cf8591073a0e2453686351802048426080e7039905ce1ce804b02e529b636b86dd022628842cf859114da037c0738ccf098233a2536c591073a0e240e686d70dba29b2152c6d70dba0a94009804f001a29b60898a210db21b5c36e8c130db630442cf8599073a0e5c1c880e101c6037c1548487033e2f145fe8a6d1713188c65842a58dae1b740898a21197e013c009800d0db2304c36d8c110b320e741c882a5178a188c6588b8901da03946b5c19f154933a60828c00854b1b7436b8591073a0e5c1c88389054a0a240728baf039a040458d4bf382022eba3cacbfd17e62f1238dd21306fd181e36e86d70b464804303464f83b2050c06581178e76211c38d41158b46167c1cd8397044e0f9c6c94113a4b6497c07f86dd0dae259436c8c130db6)) (q (ReplayFast.packedGroup 6 0x12446c7428583d20a1258dc3a107811d8e0f985ad24521d8a58bc6db0dae02f460585b116812a9e36e86d9017a30143378bda954b16fc8cd45018a021aec3f087f110d91fe62e18693165219f48eb87f895430e848e3915e90a720e440c46e78cfe1b9c4294a8d83d22eaa540c1e917e92966165812e948719fc8ec846693db04cc4f64a2381be07040974a21874245e23fdc7fb08cd1f463e8846693831dc40fe49bf8d6217da4dec1c10165205e42888168fff1ffc2d649b38cea19cc017498f8cda2dea42ecb750cde2e5a2f6c5ed0bd602f242cc1e723a51c4e045808d15a51b960d3809b000a1b94389474183ae03bc17681428367050c1ec81b30e81098e00c826300b6193a42bc6d504ce16cc30a48238ad61b2a355c3490d551e76228853f0b4d184e36a86128ef3078408d81d08ec3116406c41a383be068a3abc0e908f11d3619a869e823b047417b819e8e7313842b7844b0b4d1c862c49255037d1c7e0eb832d02ba064a38ec1bb0a0a49443b0468389a2040c09f439d871e166c1ce86830d551bce0ed805d0a72065a1d6c29d05463d8a0dac2f109ba1624929813e833f13940a5418f8ef207f2017c18f01061b6436b86db182a02f41ce85a30b3e16641cb83910e3e1bcc1d68bff09aa06d42d785b117de2d2c1f38035005e00dc00a8859001a270451181db088e0324178871d104a1cf40a180f101de2f1c55382a901ca067a1d6c1b50de61c7c0c780830db21b5c36d8c15017a168c2cf85990b5e16c45f78b4b07ce0e941d68035002a21645fb800d138210fc0ed80c90e421e9c3f9848708d611b46018c0d0a56485a379c71f031e020c36c86d70db6305405e839d0b46167c2cc8391009601440d08aa703ae1bcc2d785b117de2d2c1f38035002a216401b89c11446111c17884dd01921c74412873d1046050a379c6d90dae16640c7804b07220e7402881a10de62a9a38fc71f0e71063e39c818f0e3f1b6436b86db182a02f41cd8397036a16c45a583e1045106d66cc8cff0db21b5c1cb839110b9063e36c86d7073a168c2cf839b072e063c06d89c1036a053c5118823188a308c05b8c748d9b102c0278078836b1b6436b80570b460e6c1ce818f01b6270436d8c15017a167c1cb814f144606d41f38bee836b1374223826903b616bc00c80cb07b61c840d9c7a70f71063e36c86d70db6305405e839d0b3e16642c88391071200543ab85af0b622fbc5a58859006e00d40178a231382076417884dd088e215c065864f0e3e1c8438e87f10f4e20943d187f30e7a050407f81d1163a040c60184bf031e1d3436c86d7072e0e443ce418f8db21b5c2c88389073a03fc0e88b1d0d9a16641c88c41034606cc0da8aa706fe063c2c4485780ae02f436b86d90db630543ab85af17de16c45a5803714460e6c1cb822110461b6436b86db182a0e5c1c88cb519620abc64b9213178e0a7465048238db21b5c1ce8599072e0e440d1879d855e2a9c0768bc68eff03bc29a91ba8eaf1e7442c80bd0db21b5c366839d0b460e6c6448d7710ae1d5c3098447087e27045fb840b01b11d5e3ce8d9910b2005436c86d70db630541cb8391104620a441287a70efe1d5c511803716960bbc10c885d99560abc1518bc68eaf1cf44248c191aee1b6436b86db182a1b342cf859105e2137432e81410c5e126407f875690b302f436c86d704ce09a45a5803513811e7600a86d90dae1b6c60a80bd0d9a2fbc22184d90f3a288c6448d7707b61edc3f8882710ae184c8ae8269169600c44e048578db21b5c2d185910bc610542188bfa8f3b1e7407f86d90dae1b6c60a8bef09b202f4221801503b20bc40a087410f4e1ee41ed479d8db21b5c5f78015073a16441c481d1163a496c5118cc50db21b5c36d8c1509b202f42d784430d9a167c2c882f10206300c262862f248619723cac7f10e3d031e1348447018d1d5e2628c028ea714ac20047398dae1b6436d8c150e7202f23a6c19f009a491239cd22d17dd1c5e25981288dfb217c37dc7f10ea51bd61f0803e823f047c5508a8102c2290a08fc11f15f6055c5f046f398c6339c0c68caa8c6b33746ac830d1a51142637d876089030f841e54113937a2e8408941b987c200f20dbc0bd0db61b5c5f485b11675047e0ae8155162d044e36b839b0722319c11b8113131e01844d9411380ba017c52c40bd8dba1b5c2cc839d0722044c05e81a3154904560eb81b6817b02f407f86d90dae1b7460983350a761b6c608859f073a0e5c0dc8151023e005408a8bfd09020cc626a81d705e203bc0dbc143249a064a08ac1b90dba1b5c08a8c070a3e167c2cc8486823f06e436e86d7022a301c28f8523017a03fc1cd839707220e248fa8a21023e47343ca411f8dba1b5c0dc8151036e047c5fe41b78dae1b6c36e8c1107360e241c88397017a03fc8fa8a2109ba1b6460983350a76075c31080ef032606dc3a7411f8372015400686d70dba0e6c1c48391072e02f407f91f51442168c1ce811301ba26fc1d68bed0032307402e811f151904560dc8055017a03fc36b86dd0b3e16441ce839b072e0e441c483310aaa15642a98bf9163630040e88427097e1314073800d0a12484c00891f50229142636e86d70662154c60080bd01fe167c2c8855517f20e241ce85591636074421384bf08ba1b64609853b037205442bf80830146) (ReplayFast.packedGroup 6 0x1a8430886150cb21ad41bf52658bfe1b2a931c1db0fd21f9c37b817301920de40a1525f800e036406b8279007d49762a4833b0341496e138861ca4ab094c12a826d040d494e1b581cea4a300dc180814ea49b1834923cfa70bbd491629080e708ed490e32a85b8a47b02cc056923984de037291bd1b908cd48d624883c4998b0bcc16d4cc3998a330c1cf41c383860924059522d824e13940a752298562081a913c2bd03f948962bb81cea4370cfc135839e98bf1a3c34485412321317662f8c5d073d485e15c8280a41b195431451f988a6481a8fac4bd025147ce275814aa3e3049c27284bca3ab475428251d989220f0a8e9c44d079547368fc86bca38f0f448d6c4890799020624483c480fb0204003807ca2ff45fc0f751a78d1a1a241b48822a3471a3c8d0c687067a1ab28ccc00f007d46461a186aca31f0be433242e181d20a4216ec2e107060b728bcc21103f945ce3da87e8a2db088401c51698a1a145c2d3515d8d1a1ab41c086ca9f4f20343fa4f638f5e0f126ccc60d0b75364e23e84629b07004401e4d7788f611926b5c2f10f4934a61ee83ca9a3b08340f74cff8ebe0dfa415c82b1079202e183880a99d7138c3324ce989e6119a673c29d050118f631e85b503f9333631e86390d9e0d5c42386bc996b0f4c1e14cb18562082c1034cab8caa18aa650c82b0b59325e3758c938f1a0a02644c29f050131d6140862b0fda1e1a636c36703a1319e05b806698c7124424a8fa698971134624c27b240d311610a81ee9883082c0f74c2388220f3a60ed1b90ed530661268204982b0a6c5c44c1388fa0a7c608c46323560a02606c3d108220f2a605c23d0c161812603c47b0771301605b91890e1a019a601c29d17130a0452bd19903e5290e165820890cb0384165829290b7082c428c23d0409213e02691a2908f1be443647838f061bba41cc65508fa18aa416c31b01ca0a42415d1b908c520961f0803a9037038414948118c22492c3f4480b89e61a3a0d9c4db0365200e1d18a428e3b075438e47ef83ae1fba0c8c1d703211fc60eb8a568fcb07a48c74263888a098a175c6d105d506d60ec81b48fc31b4491b477f89ae1dfa198c53506611e9e02a8b888e83135c3a046f580221bd20dcc01103711a0e0ec86828e9b1b443a6465f8da6197a32ec6d30cb906560eb81948327075c0c9419783ae065a35dc6cf0d751af636786bc8d731b3c35c40c583b6031232dc6d30cb51a6e368869a83df07940f743bf87420efa1e1c3a1078507c60f281f083db07940f640cb83b6032a30ac6d50c29050e0ec8142827b076409e413f83b204fa0a0c1d902811a76368869c8d431b44350469f8da21a7a308c6d50c211e5e3d387968eab1e9c3aa47b78fe21f823ccc7f10f6d1d7e3f8875e800b1e64002478f8f321e3a39bc7990e6d1cb63cc872c8e131e64384472b8fca1caa387c7e50e1d1c1e3f287068f8b20943e247bd904a1ef23c1c8250f051f6642387d88fab211c3ea47b3908e1eca3c9c8470f251f7e42d87de8f77216c3dd47dd90ca1f72400c81b10591d2640d87488e53206c39447fd90722042386c8390e191fce42888028e03214438047ed909e20aa3f5c84f1001171640585c48b5b1ff42d645898fe616223f4c7ed0b111f9e3f585888f471fa42c447a18fce16221bfc7a306fd1bbe3d0837e800b1bbc00245018da2155c336852d0a01118e1d1846288cf0e8c23341bb83aa06ea0dec1d5037903260ed80c8980307a48c8428383d20a0a0fec1e703f907e60f381f883f7079c0fd43c587420f120dfc1d5037d2fa62e18be890af110c42b47798ae61de2411c6d71045199e36d86668d571b64355476183c61d82366c0130d99067e0f0819e818f076c063471f8a5e1c7a5ffc1e524352ff636c91f081bb078c06e40d783c6035a06dc1e301b503660f180d8833b077c0ce419b83be066a0d0c1df034107460ee81d0839b07740e6461d8dba187230dc6dd0c35186636e861897f71b548ae414f83c2053a0a4c1e10291052e0f0814a8d5b1b6435646698db619a2365c6d70d95199636d86648cc71b6c33146618db619820e5c1dd0395073e0ee81ce8d931b5c36446c78dae1b1a362c6d70d891aa636c86a88d4f1b6435346a58db21a9208ec1e102392fe62a1920c8f3f0dfc3cf877d908e1df25fbc6910d191e961bf858923e61e923cdc79b06fd2fd61bf87a70f492fce0e080ac885f10bc1e74bef8096033403d4bed81be07043e74beb83ce469a5f4c5bf21dd26f602889bc903316b48b4881884b308fc849425384a60e1412c4be5847e105437249bf8b8626fa0c7c3a1031d1e06432878097c345c43b2418f83ce063a5e3c64b05ae46825d5c60d12c12e860f491ac8dcf07a436d86d70c960ac437347d18db61b5c2cf859117411b9e2d687fd17561f944d987d083ff0e840f385c30dce07fc1e246e78b860e840f391728bdb170c35886e683ff17b40ff4bc58db21b5c3444baf8d263662536c00f14d92d0636c86d716810f068bb83c08e2b1f9438a476383ca1d8a5d6c49907892e868b6864a8dcb01243724b978caa18f25c4c51f07f12d2e36c86d70a3a1a1a5a3c3a1078a18f43d6883b903620ea0f9c1e503e5215640d8854964f148c5934b3b9676354a5a0c5230d0d2c766c18b1d1b612cee69a84911a5d2ca6349802e963b))) (q (q (ReplayFast.packedGroup 6 0x34ec33585e30d42183405e866d0b7e1d14059c6db0dae1924244921322ca0e8c3fd402f8e3a350452c81131a821c742cc802f016616fc6c2860d0bba1a4c6c440b3822620543c7880f22ce1cc43fe86db0dae192c158864909121c746a0885d1aba344c1db87d123523304642811100a6109c8af81a5047a02ca42ec5bf0dba1b640f4916f050a19bc4b1860d1b091666017871d1a8216fc2cc885d0cda17843fe83a30dae1b6c324848907360e5c1c883890dce45bc5f3916490bb0e8c36d86d70c9212242df890122ca263c42e9246931f1b6c36b8649091216fc4c785df0c1a345a480d213120121761d181e710b9263e91b881292031b5c36d86490912119c3e687fd0bc21d1636d86d70c960ac432484890d2619bc5d08d668b330e6c1c8823307f6166438e866b022616443a2852500aa0fd40178d410dba0e441c489010ba619bc5bb831f24261f449438427239e2d42480c71d07f61d1427983a30dae1b6c017864909121b7436c89011736217691b926c8e8b19ac36c839b07220e241fb8055009e0c8c11b885d1366263a017c71d1a82044c3358745005e49c41d186b11b5e1a4c2df86dd0db2367430685dd12c23e9a017c0bd0ba600ba3a2c7450d6229623a2cd8d1b5e0e8c34986dd0db236745d5874494b302f4017860d175d1d162df924d1b391c7636b86d90e3a1a1c6ac471d8e3a2d046ac471d8e8a1c742798d4102261b6436b85990b2214943448d351aa60e8c2df86dd0db61b646a68d3b0c1a195405e895d181e1fdc8cd91b50fe646c45e092430b6e119c143863717a11d1608986d90dae16642c8839107121d148d785248e8b1c742798d410b7e044c02a8b411b1e36c46b683a303d2466c8d8846709122c7424a8cd301be00341d783cc8e3b13cc6a085bf02261b6c36b85990b22192424487451b1e14941d1871d1ada07a43fd471d80aa044c6c783a30db61b5c32582b11a8216fc90987d11a46079c527871d1919293e213880387ea0e9c1e547458db61b5c32582b10c92122427981130db2167c2c883890d122c9c5a08307100612fc0e68bc524264a1c66b8cb90e8a31e4213893580a602ca3a2c1a7009205ac3a2811090070edc5e2477181c2296238ec77123510ede36d86d7059e192a0ffc6b1100506de24a87fa822735041db81b702262d2c1c88389064607fc6ac8cdd1a9a0e4436c85990d2624dc49a87f902ae484453f41ff96960e241c88323036e178c0ff4635a32e07ca303c3b107ed044e08983b719b9044e5a583890722054419181130b2207340db85e30dba1c740ff8af48b471c5404d43b796522bea0dbc3b7036e13cc5278afb0822044c5a5839707220e2459080830646351c2128607047a2dbc2d1863496df32fc66e8049238906de5278afb076e044c5a586db0dae167c2c8839107120fdc005805308f20c8c6a384250c0e1314943864b040206da57dc0550a3e0fda527c3b707d22bec5274b29876e0fa457dc0e7076211da527c3b707d2044c5a586d90dae16441c88389039a0c8c57d8b291642356466e8cbf034e293a594c6dd0dae18d490992870c06351a590cd47076e10b463f4afb95f6044c2c883b707d2167c26283b108e12b8e5788ae3020a277257dd27d1a8d293e5798af90cda2bea1dbcb4b07220e243d383b683ff1b6c36b839b072e0e441c48d471ab218d48c282b10d42461c32492131a5e12240ff8d0e8d431a846a0471d8c1a34ea350cd5924de2ca46a6411396960e2408987a707220ede19191b7072e068462b83b70b470abc17043b787220e6c119838906461b7436d86d90dae0e5c31a82a716e22df45bb8b7916f62d5c2f386a08343013c20583f48227038c07f8b4b08ba1b7436c85a30b3216441cd8391071249fc2598bd3063e0edc006805500a6013c1f583ef0c6a48040e780d9241606840898c5716de2dec5278b75157e14dc2ab866d02ae0d6c38e43b7a4fe2f4c071839107122d2c18f86dd0b460e6c1db8013075e2f548e5801108ee037462b851f0c6a2db45bb89a5186e2c8293fc0e308f211d41f783b700192f4e5e980e316960e441c482e1051e0c8c09280550a3e49fc0c0800d00e60fda67ac23300ed315e6a08cf5045e315a944c1bb0a12162290fc011243d18e63588638a3933e9c2f04bd587360e5c5ea51ab841e07ea0dbc1b71a75302615181f0836f06dc6ac4be7a42647ba5f1d1ab05052cfe10781ef239207ea59cc2b1162f0a541474aa785620a020dbcaa7036e26cc58b4aa78dba1b6c36c8aa7136619b45f18be70b622ce2553c6d9154e30242d88b3f0cde2cda604c6db0db230243378bdca4df49bc6a352878dba1b5c1cd838904a2093c2168600a50b08ac3b14bc587220e245e252838922119a5e2cbc516820c72940c6550c7149fe2cc83910a3e039c0d18180a4fb1b7436b84250c0149ee3d78b1a9a2735749098d12a4f31dac0f75277847e07ea93ac0490dd549ce0f485aca32720ec8cd4ae783d20a0449091929427284c0818ae6951b0adc5464c67808a319a602c045180949c66c686b11b1d473e1cd839707220e248e78d0ea4df35643588d52a4db17942d651aba3561192935c1ef24d31d948b381fca4cf1fcc2de4da996a607f2384c02316361c243d8486ba49621aa35ac0e5063d1a863118da88cb309a422383350a76075c42f88270d3e) (ReplayFast.packedGroup 6 0xe041c1836706c20abc14652b581ca0c4c14852b3808e400a958c74702cd4abe26a86210cb54ab6092857303994aae266855b0b11466606c919901b50bfe17f8668a553012400252a783ce0012952c3cd08960f3a951c1e517fe0a8c2d685cf0c594a861fb844907f14a7e00883b8a53b1de4272811b0706052a94cd1bf0e521e2c07e929782ba0a0a910c3e107992ea6004800724412bfe2248aff08f22ea423b528f8b7e1fd293fc4a308e549363948768a2f7003c8bd51b3a2de45b6429920298a30e8c8d94c47871e0e641194aa1a4fe2a842cd85a11797117424346e38dc61f2a550cbcb07764a641f4841124fe16841ca81e303ba077c2d2839903c213cc366924d15420ee41f391630912124c2488c4718de04b416b916c9543078c0ef86cd252a002492681e303be1b345e583bb2532104493f845d0b42164c0ee81e1008602ac11e928f0252049c24484bd05620b5c5508c50a51f49340f181df0d9a2f2c94c841124fe13cc5e38c46a49b4a645e5841124fe13cc9478009252e07740f0924d02514a3e94c83e917960eec2d085a507720f441f38411251e2c6c10587a9232e33c469f929b845e07ba230c3c522c2118294bd163092632f2926c48922c52f2e94b8bcb25292f3e0ef81e113ea03bc5264bcb80864a346964b0f8d821802586c5bf249928760ee81e117962c340808a1c943f07740f08bcf161e040450f41ff8b8607fa94cd2970086078c0ee80ad252b4a5462a529783c6077c3665295808a31f2949c493056e304a948c1e303ba02b28e0d1c116354a3e0f181e1002200e2946c1e303ba4a2e21380aca50f0f4401d527f83c6077c699851f19b649f602392718d9a315238bc1dd03c2038c38b51c98d264722667c173199d49be2b2835b0379499619a869ca4a3005c6165249869a0dfa923c3150d1135b62278d6c9b630bec6d8523789fe119a90dc2490639484e0bf82398a86068a11ac235071a08e2905c03f0072138422c8326898f09a42238612822f0bc426e8141022e0322261c4c70b1a130a904c4e1097948060448359037d47be17a826d0402089a8e9c57903a1473e07491d3052647a41b081cf095e473a8e9c0e906ce2fbc0e791cf8ada11e28e5c4ff08c9471627384df079946de1ef83cca36b014c21383f4a35f474c30e519384e22f0468b83caa30f10b41fa516989c619828b2c6ff00453e9e24984629b630bcc1034daf85a208226cec44d0c31168e2d1881c9b1f0bdc1034d8d8d4e1ab42c585410d961a3a6c4c36f0af2073a607c5410d5122064408c0f11b9361627686489adb09bc05280d89acf15ac34286c6991b0db46464d5d8aea0da43634d598c0218246a9c271240d35361e583cf186f159c61b4d478ae6494a6a0c337064934ee349862c9a6b15340d14d2f8a92068a4a9c9531955348e26f84c49a2f115c30e4d13849a082266ec7a90fd6366266bc20b0405334e0f281e9209d33063258651197f138c3344cb98aea1b22646c57524c93216180812698ff04cc0124c798caa2ef42de4c5789de4942625c5690ade11e23cfc51d08f1085e3cf8216986f138439c4c0f802e227a5f9c40907be0c9a5f7c367024a2f9e2b981d097af11945eac72d0fa52f4e0f28cf0876f07740f083b697a3082c1e88040978f124c8b14bc5863e05fa5e0c44d0bfa496a5dec7af100d2ebe22b8618975715cc0e54ba989be2e9e2b78326974b1b043244b9b8c061824625820496fb00248b8870122ce0f0c01281fd091204c4158812a96f714741fb4b7983ce0adc6d4439b80960334007839b16e301e45b7c34524212d4602983f6969719148c74b4189be11a42604b3b81c612d423a4b2f860619a208cc119029529462b883690c8e1b1a4c4c98900ba01844d3498994a2017c4c44b2984fa0372593c4f102952c8625d83ce963b13c43344a4593d22cbc0778a4495ff14fc2a28476957f01fc03c827501b500be017921a8f3b00bc8b44739805e1e722d3c02f0e710e7e0179208864f00bc2d34325805e0e7a156c32507020c9a155c2ad07160aaa557c491077d2a2602a831c94d713cc20883f894b318e458a49c1977a283c0778a6a9367055c53f498f808a1baa4b0cba7175219b45d249578c5a11944a9d1b9105d240621383f891eb1fdc3f98d9890bb2a2457f815517ad21260738521030120665138ac902ba2afa2ccc59917752056009807e901f2ee42e98bba8ff706543e8c0c70dee1d423a2c20b0b791c7617884dd0cba184c92588488dcf079c4e046dd842207ea36dcaaf1666040c4f546d9856e0a0236bc3d116351a860288bf28c732f7c0aa8a9e8b3f1c4404b45998baa2d7a2c8c48707710ede16581268737003c5f74397a32e07c21c8c8450fcd0e2640c89be8227464c31c40bda33602ce3c58280805f492405983a302261b7436c86d70b3e1644017927d0c02180c6978411250e350405e84bd16760f148b8838909e61a1c6ac85c10fee255c47a85d512a50e26017927d1a5e1b5c36e86010822044c3019287017a2cec8b180b2805f00bc6a341a58b6607ba05ec6db0dae167c2c88bc68167044c69a402f822634d46a085bf0e3a00bc05e8d3b07461b7430686d912c245bc3fe85db07f6069436b86db0c921224373839b072e0e441c48c57009e0fdc27980b323dd069638e866b0bc61a8205ec71d1a82)) (q (ReplayFast.packedGroup 6 0x111c13484dd05e21e942c481ad03522cf4063818d03690dce05885a507321b54961432d8d5a18e2058c0c303c607740e981df14b20ddc0aa832d133a02c42be858709a213745858b1306e613dc08f86450c9e13f45fa464f8b4207741768b2f156919162d0839510de1aec2bfc62f0cc913de2d083950c8219921b9c1dd03be0d2c1a88ae50c86047a058c1dd06ee05540f1899d065a2964061839503be0e3c1b98ab5002e099417684f7023e02c458884470afe193c07682af15bd15fe0ee81df071e0e6402b805b04762062058c1e303ba26740e985a5073218742fc87d7160a02c4569843b0e260d3460b86ee89ef296417681e303ba05544ce8265002e0cb40e985a507321b3c1a884f717ea0dfc0c6886f0f2a032c2bf84470d7a2c442fec5e30c390dce0ee837702aa078c4ce8a590186074c0ef838f0b3617f434d837305ca0bc45728b13166e2c442238643023e213431786451616157435d886d0df21ab457c484d8b420e5433246438b420e5432186648d370ddc0aa81dd0186077c34d834d06960d445698ae5023e08043ed8829109a21762c983870d1a1b1a426c6c11aad20a61cc838704a11f6e1c7859b0d591f5e2d283990bf717ec30e469b86ee05540f181dd133a1a6c27ec26909f91a6e1bb815503ba074c2fe832d166e2c445fa8861071e166c356837702aa030c0ee81df071e0e6457c8b150e9a1a662ea823310311a5e00c84450d2b050c0c680ca8bfb077436a84fd966e2c421bbc1df071e166c1bb86ad153d13de00b8265199e050a1bbc1dd03be28ec1a78a59065e0c2454e869105e2137427b868b0da2077c0f1898d0b26074c2d28399070e481c54d8269088e2fd41bf884d0f2a1cfc1bb865d23ba18bc2f186ca86ef21840ef83990b4a481c54d80c303ba16bc54283770d361a7c310853715220e9442e437783be0e642d29207153616bc542886103c6263422384dd05e21b4445a81dd1476030c5e981d30ba6171c42e83770d3a16243108623035e06ac3ff80c7027e1cb48cf437783be14cc1bb44f78da2077c0f1898d03ba28ec061859303a616941cc83871b4a13dc363811f0aca13f49038a9b04d218348e644fd83ba077c51d85650da2078c4c681d309fa2a6c134844717ea1e9442686990cbd13f60ee81df1476159436881e3131a074c2d283990c3a178c35e886910da21bc4228bf50cbe097c34c8a5d0df217f421d8a8e89ef18bc0618da50da2077c0f1898d03ba074c2d28399240e367c54d82690b5e174c5fa8a8510ba21349578377874a2a42184c5a1072a19a2061c59303ba077c1c381e10cd6258436383090c86190409680c306ee296427b8155152a29c40838cbc89ef07740f0812d15ca2c2c0828cbc86ef07740f0812d0b360e3c33586a915e62f7c5ec8bc9020e331c3498cca818719ac2c983870d8e18bc364859b071e1aa40ee81d303c213dc27f84fd06ee18444d986d10186055c4148ae315e2134424dc7e70fb2126a061c6d103ba078409681e303a6077c517898714de29dc08082e506aa134424d8cc70fb61f5c34b922f0f361e84061814086ef07740ef8694861325842cd838f0cd61aa40ee81df06120ddc34ac16102ba19cc52043778cd6164c1c386c70c5e1b240f181df13ba0ddc34a882902ae261c223843b14f617e453a46958c221374178859b071e19ac35489b30da213f427b81e303a6077c2d283990df2212c903865b0d2a1e944e58157130e09a453d49cb83c607744cb826915e90dde2cd838f0cd61aa44d986110b260e1c36485e30d8e18bc4e5837693bb07740ef8af702ae29f24d9c1dd03be26ca4e5c1e303be20a40ab8359130e296c22385fb14f520a60f181dd132e111c21d8af50bf22bba308c1dd03be07844e5815713b90dde1ba837306ee13f427b81dd03a6077c2d2839909ba1be44258827240e196c349861115ea055c53d43098cd6164c1c389610d92178c363862f0b360e3c35481e303ba074c2d2839903c2481c960830915e626dc5ef8a1917ba2f6c368833505e21374134844710522cf49178bf5035a06a4185c0c7031a04fa184c1e303ba074c184830b14b205545898b15133a33fc58852c183c6074c0ef81e114f22a7c54e898d139e2a6c184830b19ff1b4417884dd04d2111c5fa8829909a20a432d86930c212be60aa853b162929660ee81df03c227840aa89ce87231b4c17884dd072219724b0c59b071e19ac35481e303ba077c2d28399023e296457c89b712c233fc13492c299ff077c53c859b071e19ac3548bdf0a760cd40ee8af30aca0d6c36781d30b4a0e6467f8bf510de478431792c12587481c5ed52c183a6078450c81e3136e16841ca84470f4a13743328bdc99ff078450c85a105e20ba45ee82ff17612cde2d28399240d25862cd838f0cd61aa40ee81df023e296457c8a7917be0cd4579856506b6078c4db86cf0b4a0e642f1861d17b617a4134844712c2078450c81e3136e077457981d307320e1c1288255010633fc5e48201166e005c17686ef81921bdc3774cff82020b9467f81be94b307740ef86750cde296257cc1dd03be19b44d9c9b315f132fe16686c10c96081c18182cd0d82192c65f91e2a57f12446c952bd801614745bd84710a8a4aee8e2832699eb0e641c781df03c633d295cc54324212dbe2a18b6ea56f03840728577039a) (q (ReplayFast.packedGroup 6 0x3bd42e08eec918b1634292486181fa2ffc0c5885f845601fa1b9c1db06e506c60ec81b0817b07a405e485d8b7e46ca426c3a31941044e2e1811286ef07641bb41f983b607e2061c1d901851ba60f486e8905307948ca48118b7e23d20d9c1d903650e460ec83908fb710dc95547d783d24aa23e0c3dd17e51e560f286ea84c7136c13141b58da606d22c8c4490b211e161d092a68ea710d43a9474d87422eb2201c4dd0805089629d9264844708941c982228e77014c945471381c645aa08cc2f702311bbe2b38b40876f03841db458781c2161a20dc36308351bb61b392ac8d73014c94646ab86de474a34fc4ed165d1a761828b1c8d37138c5a5469988b62ca234bc0e908e91a561828b268d170d8c6b346858a9e1aaa32cc44f01b1193e0f8829d05363ac22c8c5970b3a112c2c84645809a102c366817107ed190e070828e8c7311f46284611848e08222fcc8530ee5171e16b82088b0f0b3c147452d89b216bc32e44fd84c2184a27bc26d06ca0804127441b8d0a15ac364440385e219721dfc4bb07990dc633a837086ef1374178873a86eb08041284373888201743d187bb08050dc61a886ba86b746740fe4359a33e1c8c36f433382aa2992197c29d0dda118a196c7ed0c590c2e02783f6861312c423c42e5885a0fe20fcc269088e20420d8c4dd1ad506be358863e835300645b6415f8a5a19cc283411f902e17c208bc5c12391030e17884dd242902c60ee81df0306336c2d0839503c607740e981df071e166c0f080c30162045c0b0815d1386260c59b8a3d0daa111c0af81af0bc606a408f868f06a21aa435e8a4110c614b43d084dd0cd228fa0d4c0b1022e05840ae815f03be077459b8a3d02c6030c0d481df03c607744c184470daa22a45e981d3071e166c37586ad148214b419785ad0f46171c919869e835f057c0ef80b1022e05840f181dd02ba260c59b8a3d088e09a436a81e11386030c1c7859b0d5a2904296832f0616047c34583511b4a174c51981af09ae136c51b83a5146106be0ee81e103be270c2d081d30f421e9443182e505e21aec5168a3f0c5e463a0d4c1df03ba07844e184d109ba28e427b8a3e82bf02c40ef81dd0b260e3c2cd83870aae047c0fc81df0162045c0ae816103ba0e3c2cd815f065e1ab4520415f822e02c40b0815d03ba077c2ab811f0aaa28d42ff8a29069a178c0f089c30aa628e427b8a3f05e2078c4c18b37147a111c13488a902c6030c0e991dd0b5e28c41e381b114a2360410483bf2386348208bc1e303ba16941cc8117132e06a459b80b10c220c244ee84dd03a607740ef8117145e14bc0af81af023e155c37c882710be21b40ad81e3132e23140618bd3071e166c57a86eb06660cb42f1868f0d7a1ae435483710caa1a744d94333a4da131a196c1dd03c6045c4cb80b10c22077c517830913ba13740af852f03a606bc08f855715ea1be4061838f0b360cb434786a8865b07740ef811f13661a2c32c860d1b5906be05886110612277426e815f03ba077c08b8a2f02b614bc46280c317a6074c1c785a50b360e6419686f910be06bc30e8af50d5a26cc3a685c7230506be2d28399240e077408b81af15de178c0af80b10c220c244ee84dd03be28bc29781d3065a16249178b3d0f421f0417881e3132e16842d289cb0d2e0ccc576801507ce0eec20b41af8bc6057c05886110612277426e81dd03be045c517852f03a60cb42c486f9104e0bc40f18997072a0e640d78af51396184c2d88ab1066600541144333a45e2cf434a432d816207740ef811701860e3c2cd83990aaa2bbc0d78af503621aa46d28699136506c61c7859b03610c2e2c9838f0b360e1c0fcc6c903631ab434641af8b4a0e642fc861c82bf077408b85a507321b540af41a9888e057e9038af4822f0e3c2cd86ad022e077c0588157166e29ec0af80c30d1636946d6860d1b3d045e0f181df0162055c4c38b3714f6111c0ee815f023e1b3c08b85590c22030c2d0839503a60e3c2cd85e30d7a21b434786a9136614b437c84dd0cd227720afc1df0162055c2d2839902be481c53d415f822e077c05881570c22030c2d0839503ba07840d481b102be277432184f714de04b40808cd10d8219920afc5e303c6077c0ab898714b6022422382690daa22bc0af85590c222f4c0e984dd035e1be43d08785104e493c1218613240216c40808da8836302c40ab81b08353045c0588157035206c60d889dd035e02c430884dd05e2078c0ef8157130e111c13486d5022e15640e9838f0b360e643d286ad04660cca0d8c38703be055c308839503ba0e3c1cc81e10c8613dc537812d0202331c664860d198506a60f181df02ae261c22386d50ab218440e985e30bfe29d404581af0352277432184f714de29dc08084d10e4106a626e81a8835f077c1c7859b0a5a1ab453f41a983c6077c4c3844704d21b542d081d30b4a1be43d08589104e1f0459e8613083603242d783bb002a0f9c539411783c6077c0588157130e22bc0af861101862f4c0ee837506b606b40d4835906aa047c52d8a6f0fae190c53d89dd088e045c00b86eb14921ddc3ed820103f220a469086c110b902c605885a507324b0c0f080b114320c245ee837303be29e40f189b703ba2bcc0e9838f0b360cb413484dd05e20cd41bb81b1035e06ac1bf87950e7e0c2a1bbc3350a76) (ReplayFast.packedGroup 6 0x2ee41f285d1073e217c3b14a6f8342102c1858569001229ba5fcc009001633d25efc0091daa31dc205830b0a2a29be285846d14de0c9c593c3e5253d255e1d081590012002c22e839b1d9e2a445ef81a1081610442c88eaf061613cc2b4843112ae0ee452d848709d2149426f8ba523163aca4abc569081631cc004800b07ca0c9c1cf851100fe2c9c75a463588ca31444ab87c90b9e18d25efc39b1d9e102c4308ef0964f08ac2e0876295b3001494c87d308c90e6e20580cd0012002c1858bdf07352a8e10a8a5d8f2a297251bcc1d181128b609982a308fa08540ccc0fb249a30220acc15903311fe637580fd02b611920acc0e915b243140d08ad901d23d545168ad901d203840728bf908160c2c210842d0c32435c21590d51f764004869860d02b228dc6fb821517922c9c604415989e6305c1d081e521ba2a7429287f90d26150c8c181591545305e2df90d497f303a486c45f98be617e48d54bf5826627c25f9c20f042a37b25efc54300f12f765fe868c97b743242df90ca834b06942ef4bc987a6085463f4af189260f1256cca2d01c22b640d092b715e12dc611580b500f52bc6205830b09e60684216842108220e8c0f2800900162dc488f9129224a4a3c42e85bf0fd608f43fb8c510156205c23d80cd15e22ec61e883b896e30c2c27983a303ca002400588611e523db47b88f6f0c1a2a9442e85bf236208f43fb8c5108ce02ac40b847b0912125406685ef07723dd41f386af1b09218623e830b09e611943e48723232e002400582a310c12b6656c8a2c95e3480c6cc823d0416083c10a82051be12b660d092b7085a10441d181e501c200240058ad908160ce41858f2d1e623cbc279928f10ba16fc37f823d18a202ac23d80b5019a0ee45788dbe95b3068495b842d08220e8c0f280e10012002c56c840b06720c2c7f18fe51fd213cc947885d0b7e1bfc11e8c51015611ec05a80cd07723744578c3d1042a008a56cc00900160a8c23e840b061613cc23287c90e46465c43046e389261b8c7d34a2d945a2aba569c5bf0742002c3fb885d22e208f458d80ab07a603346f04aaf81d2414a51bc3e90a220e6a516d05101c23e8c19cc49304eb06842058411146e0c2a119c49307850666004800b033208cc6d882af08160d0419f807e846703a4070846103320394004800b046606842058591061601ec03f84f30ad2150c038839f086214941c68349248e036c2ff83e5040a0ee4105847b1dd211943e491971de23024752423381d20384072846104560684004859108160c2c2798c4708220664005827506720d141a3828d157e0b3411988f5248e14446469219040a0f9410583b908f63ba423287cb0f9245c48cb81ed15e248d4516423383ca03a45ec87f5232e08cc7878bff1d5508ce0f285ad0f5e0024628847b07720f443b18af1155e28b20ccc009001608cc0cc840b15b1066611980e50012002c0cc838b16e106661198ad301d20384072800900162ec41c0824f0342102c2c8830b00fe481c2b48199067610c4292828d0c061b0416f423395a62d041194ad3871a2ec2119c0e901c2118411581a100121644205830b0ad210c427981e517b2481c119838107160ce4127828d0c060ac416f86c111ea2f243ff86f103fa083c569876297b30e841d18efe97933b7c77186391d45118676d8ed51da63a8475c840b092611f42304bb181ca0024005827516e32dc40388bad881601fa13ac0750d9a09d41194075a42201d45d64071a42201c45d6c54306152e9e0a3814b09de00f25b8c07700f615349084407809e101c193841d07e92db61fc83f50ace14fc2924b4b8846101a5a0c33f04652cde0ef81e300ed2ca619b9184964f1c1c3b54b1d841607c233ec6930cf917860f985e10ecf1ff43b34b1581d20aaa57ac1f115bf2f8458d4ad986162fe403f41eb83d618a2206c7b10785101e203840c94df013c20383f5089e29ba52fc35d15e928ae1c0838d07160b6c11482068667297c1998a2b02ba2b7a199c1610665297e52f8bb102ae2b62589c33b24212c4624f91c508e92c2e5778eee960b20c46554af987f24a845d34af7858a32141034af586be0822579c6c10d0d2b9610e820695bb15b40e54a0995ca2b740808a0895e33c141518ea895df16fc2e18f1a95db0bdc0a54ae5820e04144ed4a078292281a571ca51062a0c92569cf1905463ab2516ca2d1e412ad613780da95232a44758829b1df92ac60f880b381661da254fc36d0d912a762a086a495371abc33d4a7b81d229ea54ac76d0f1e29f2548c29d05463a9a547c29d14f92a16360864a94ff1dac3c68a7d83e2082c914828094f70b341474a7985ae1b048f182070c9612a45974a778596190a53ac2cd01ca0a3a539c0e9051d29c624f83cc94df2dc403d4a65894e0f3252ec76b03e1296e29e854507ed2966349830d0cf929261588642948310941e74a3f89e60c2a51dc42507f235341fa4a39809e107c20383f4946f13cc8b14a358f5e46e4518c3c5145f104467483f888c3013c18583f509e610442304a2d85463aca514c51d16f62bfc1fc4a198a7a0c9a4eec6531749272e8cb878718011b6614e86d88ba317442e681f3136618b24dbc7850ffd26ce4008768933b3c4c2e08f0a932f18ac24482b1131b194c326440d881a0c9a4c3c5250161258661b83f891eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c2e883b116b507b611a829b03d2002c7238fc31f7e11f4117863516be13cc3034177853607a41d0849318fe1dac3c68cc30b5a07cc14082b7213a426423e85cf065d01d60388f351c7a3d647ae80df045e0a7479281f318fe1daa038c40b17f207b4041807501ce29bc03840d58db246745ef407582ee07b40d08411081603541d08ccf0092414c85b81e501c21b8403a8fbb016a069c04ac7110129333e06a8177141340041cfc0e5216d05de0f481a1081607b420880d5074200240bb87d70c061ec4418876b16360f441dc847b21b2414c86a92a31ea905de06a9001199e09fc0d0839f08160c2c2b481ed01062fe406a80090016037c289817702e201c4155832700fe0f9411583b909be13ac8298fbb053a282460141ed8776102c0f64cd18562344a667c0d521b1332e9348aa697cb0e845f24cc9893204425fbc5bf23052ee629183f8954f0a6c0f84a818092460a4d9d00d0b824012430c5c115010e7e00485908673194c2de40d5867211741dd800901aa0684205859108220c2c1cf84f30ad2020c218886113661e3c82b84f322c6124424480e119a62ee42e0905b20ba413c82f829f154e478a4d9c7b10fa62c6c23283d11365218619c840b07760e7c04181a1061615a422e80090b2210c4279841101aa038406f886121d6458c248848919a62ee42e0900921ee42fc87c860323c60a6c3c68aa68daf13cc5fb862c8c070e8493a42d581fa056c37540d58672038406f845d077600240d0840b0b221044185839f00ea13cc2b4808322c601c421884890922035490386031e923da47c58f8905aa3cec004800b1f1a14941868a5b18020ee436b87888c07068422e833900121644205807507760e7c041807101aa481c208830b09e6458c248848901c2334c5dc8569086217047af8f6105ab29e436091e30c060b541274ca189220ae451a81fc86730ce42058ca11f4621847e14cc788fa4a8a661c29b14fd328619c8f2497730e840048bb88daf45c436b4a35946a1dda5efc20f17bd321610482f5040931fe249800b0f5e46e45178af098ef0e849544c73a1be16fc8704c0788222bc25efc2b703f92e862798ba097b33ccc06f8f3e97870e840058a2114d61ba25d8c00515eb1ec43e98a3095a73fcc06f8faa868b124c1a2823294b304c407d49579e62037c79e485fa02a037c7e74767a1761c262df90bc8c9f3e3c2df8f888c8b3eb406f8ff488db081410482f5045107b61cf864500160fd421684110616056400481ed0ece255c327846d226e451410a83d31636337489f464f80160fd4216841106160024327846d81c611b403a80b5014a2ec458d87a90dfe465c011802110be082c10a82051e9e04cc7d9464f8e120a7432790d28e13441488187092201255e005830b07ea10b42088cd3001201d4051895716f611b41d083b907a22c6c8b887f7133b26742df85c32111267684285c12119255e83e907915a641ea3b3c3a100160fd4216830b09e61d9c2108cd300ea0294067861d12ae387c7068dcb01ce2dec14d8ddb1c620e6c714495785560e8418584f30ece255c669800b14b20a7400583f508220e84004899d017a1fdc3fa82b122e2465c1048bc308da2bd25e1ce191b8a37b4548c20f181129667028e0b1c0e370c5bd82a3153a384470486930c1a2f0a3b3c3a10ece37924cec5bf0b86386c5bd8e2a92af334c0058e1d1c5a382c71380e716f60a746ec839b1c5d1d9e669800b1bce37846ef8de3154a039c5bd85bf10aa374c52c8de8873f19140ac81ed073d1c261e9821519ba2c6a1cfc30b09e6002c1fa8411085a26743b389570e1244348a683d3042a3e2458d829b073d1c26430800b07ea104403a8f81016a0f4c10a870892af38a44308dc68ecf002c1fa8411061613cc216899d178e10841d08cd300121d9c8b184890922255c58d87a90f5a45c437f919723621fdc42f84650b7e11ec1dc83e709da2f647f4915b152242ca5ecc8611eb5255e18584f319a600241e883d312ae0c2c2798cd300120ee48a7910908f60a7431a476780160fd4208830b09e60e8400487670b7e2ee62d68c5116e31ebc23d8af58dae0ee2548c2d70c992676669899d15222c6c3d691b108ca421c23e8f4895230e8458d87ad22e246c43fb84650b7e422c23e8f4a933b0f444d98c51133a378c1e9907e933b0f444ce85bf07a642024d9c009180d26760048de512af0ee42df847b18a1217e004800b041a34745b880228ecf38b44308dc88bbf1d9c2ef464f842a0f4c57a464583da102c038c00900160c2c1fa8075089e036c55f838d02e201c2230c2d7040d0e7e1cb87a887370c342e0918c868b458423340758012002c1cf807b00f20d1403a41ed873607b4066864483330a8c23e8198873f0024005830b02e201e20f6c1590736039c06f846115222f64004800b03421914205859103c6035418584f30ad2148c0b88513064e01fc1f2822b077211ec2759199041607b43b591b908ca26743b1439b87360e7c7698f0519023aa42058a6f10c23bfa1cfc95707420564155800900162f7c54881a108160c2c2b48bf914de3be407585910862193c23d929f07ca0c9c1cf851100fe2674942464f80163c3c78581a100121644784840b061615a442f83ab14b6121c2748525028a137c5d2803f1e22082c65589b30c9d217e004800b253e) (ReplayFast.packedGroup 6 0x4cc07d4e0d80e242d2705c2150049382610a8aa69c0f1834570417182e207ca702c1e50dd6330a6f8cb5324ed37a61e792a508464af203ac29b00e9379e14d8ddb8b7e01d26ecc0712125374e29183f68713170c1c443738a720dca6e8c0712191372e03890b501ca3ffa611c77703f9026e2448c23013537260058a4e99d3002c6548ce88b4716fc2d14dc79696146428884069b8b3d440728f348b47168c9014dc383ca3d0a0b5c74902d536fe24a82bb105720ac5cb4b4b87f22d2c1fb4dad86ca093a6d4d1f708c9369603890509b3f12544264961801633c44b08ece9b0b0adc8d44d81861a434267ac00b19e935ae0388ffe9acf19341b48cb89a9b0fa46a64d21894a0f32689c22f180933d652d92ba99d33ab44b0d1b5084e0f2c4b083ce8ba3174407180e91f49337623e8464999f0be43344cc9841e45fa663c0e3216d17e630685f89963038c7d14bf983d22fe263fc0df200901d60f487ff017a1db403a439b8736038c7cf4bc39f86038c86c46ab95ba47a4355868e97633ce40738f7894d748ac0ca470f83ae076407a46e3a1aa038c7df4233874245dc11941718e1e1daa03accb1154d01c603881710dc601d40238e5c80eb01d407381711fd91b8e03a80e902e2413c371807501d2334c1d086eb0f1a1b7c39180e301ce05c40388bb1053e0a047f68e5d031a03d47d183a1237e1d240058105020228845358166976305c482d46e382e23d0a2e8d06301c23ea21cfc1a7199101d60b8807520a50e6e7ee80df205505c61cd839f01c603a40b880e70dc63e5c0238f2703ca0e84375876b0ba2123c7e646e38ba20a741cf80e301ce0e6c0b881e507423e54023917d045e3efa2e8c39f01c605c47e145cfa16e03847dd439f873601d40b8839f0ba2011c0f283a10b9e1bac3b586e301c23d9424791028dc73cac2478fd88ba3174406f80e1202117467cc80e51f95173e03a8171073e3f740709106873f0e6c03a81711f76037c80080470dc60a740f283a122fa08bc86a439b80e205c42e880e31c8d05c60f283a102e20e6c1cf80e701d2173c7fe80470dbe465c85d8635891e3d422e7c39f01d205c485f439f874201d40b8839b03ca1b8c1cf9001008e1b7c8cb90d5091e3d521cdc17100ea01c473780e91cd50cbe2bb81cc82e3079403883a11762039c2e7839b02e20a7406a832f0dd6011c0229005045e300c3b182b10b7e3fe47618d13200d05c61cd8bb101ce07941d081708737173c1d080711762039c73b829d03ca002c31a87af1ce639441cd8e7b16f614741d883f908e2020620880808edf2f7c107876f232e2a9a2e7cbb101ce079403883a1178631fc19786eb008e173a63fc1e51f0a0a6c818914d008e08bc8be4bc380e239c25d8c1e500ea0e84371829d176203542e8909514fe4354375822f008a300c3b18ee90562305c68990d6976301d486946e380ea436231ac29d01aa29fc73145d180ea01c4737432f853a1e3436c832e82e33d7414d9009008e45f411790ea80eb05c437180e100ea3e8a16ac6c10d1d01d637180e501c205c403a807105aa17441d08fc319d23c922e8c07100ea05c437180e101ca0b540f283a100163e7c7918f9b054611f4117863522fa1d8c27980450b7e0fe475b842d1f390b560f283a11c8a393472582d50ba11b8e3718cdc90bf10248d146e380ea3d44038807502e21b8c85f83a108fa0d641d0807100ea05c437190bf05462f0c23e8cd300162ec402290131d8a08bc31a876309e616fc1fc842d10bd2f0e06f8fb6976301d485f8cd307421bac66390ba8dc7334c1d08e491cfa39fc06f8e3f1ca60b561518cc708fa18d439582d482e301c463f8ccf17862ec40058cf51e86063423e86e308220fe41fa83b1081205c44594bc3978631fc0728fec99ff01147604cf598fe416a674c47d06b131fe0f28bc301ca31fc3b58ce9176240140729009091e3cd2674c3a118fe01c47398e771c7a331e417876b198d2f0e5e18cdd80ea413a5e1cbc318fe1dac03a90bb045e07cc7a882a3217d2ec624983a100162ec25e1c0751785069611781a49763011c5d84cd1854644325e1c0711cd50d6602381e505460d6256cd01301be3f32537ca6f01c203947ca4a6f9f6e037c7fe417182e206722e8ce3f01c238e2247c22f17fd0b063918786833709e432c415f80721d8401f407580ea07a41d08cdd1e86416c23e829f02be4a4c7d180df14de3fb20afd05b053e11f482b81e9074240f40cd8fa302be037c7678fed233e1744394878d154a0a046689058833711f40f484930336304c4268045056216fc7678d1320b1057e14f847d03d20e840228ad9000a46fc5e187d310621e2c248848f08ca18b431582830502057c173834b05821f8a66ec075199f01c472e4bf980922b62537c04715b11fe614f919e84ef09dc90345cf83d20e8472c92b30dd5173623e8fa6833707a42498bc280eb01d40a8827f03d201c41d087f90e1e0aac30382350b9e174423e8e7721d6011c0c6822f073601a4526876321f217340cd819d0d462da22e7c1e90742173c71e47f980e21dac303832f03e607c41078e71045e437a303c29d05363d722e8d1b90e5607a41d087f88b9f011c375432f8ed629fc0f6c1f302ef42641178e6280eb09fc03883a1055601d414d823502ee07b406f90051ca24024117847d0ec6)) (q (ReplayFast.packedGroup 6 0x3b3c5718fed0392069c34588cc95c7334c460c0e911172bec1da923a8cff07946698a771f4629cc158905d20aa126433f8b470d17195482d467f83ca334c53b8fa320ba126453982b105c20c1c66280e917a616ac208888b0d1641640298a2907f2417c27986b1035e19fc8eb88368d17334c53982e106ba0bec5e9824d18321824302868b04f62b8c3ab488b882207947d18cd314e60ac4170835d060e000476787a71fda07240d3839f11162304399874702ca03b46e148238d96208c2b8875685f7334c1618a7305f6081a662ccd3198a0b0c17e8a72998b334c0748f85029e334c0748f8502960b2c8c28a77066e36bc5e9821b198a0c927c2c4e509d611d24aac1e520a241747d1905b20aa126432a89549b5f334c10382cb23e6047434b4d5583ca414a17fc4e305fd34be30690d4998b0d7c6d74c2384f20372536c4df0a8e0c9a4e8c38307020aba435c5610d9e09a42f391fa8fbf0a1c6624743862a0a42295c52b0f461f7c283472784de0952160c5e70c2621ac35e427d88be14120e9c597034505ee22d827c81f3263c61140d382f632ec0698d3103b20ac46a48c9919de03ec23e82a31a4a03e41678d4e81f307640eb80f90e5620bc6558d3682fb1524243417b81a634c41588c991f0a1cbc3918f8d02df11f46a440d382de034c6928c9902f30a7c6a4416f8562034c6928c9903b2075c086c2c101e9034e0698295193203a40ec81d703aa0ac438787250e6205bc0bc84752202122408e850f021a05ec65d8125138505e60b7851f02f105ee0ec81d50682068c5368109197505e60b78c9901a60a5438787250e620a1c0ec81d505621d5c244810d197629b4092818302eb0d04697416f9932034c14a870f0e4e1d1c07481d903ae075466c817502ce13cc3ab91010dda04744e183412111034e07481d703aa0b8418380d319b205d40b287430e4605bc5898543220905d6023804918a645ec63d416f9932034c07481750dda05ba0bacc9901d207640eb81d5138604740b7c47508f63e32069c2e101d220b46aa816f01a605f40bd81790019034e0ec81d703a6076c0ea87572202294408e84df12e2270c4e88bef0ae6151c069832682df326417092b502de32ec0ec81d5056205d43ab9101091211ec086872f0e463e320b7ca6d02de440c0bc81a3047244162a49100a207070409291030ead05e60ec81d703b607544e18029130505be0ec81d703aa46040b7817902fa270c08e875693a70bdc88249d183b2075c4e789d10cda274a884c3a30dd503ee23e829f01f632225ebc47d17ae467a31ec83522ce45c424882b90c7a4762883c2cb040d4416272925698eb0adc63a510382f6473a83bd29708c9318e631849320ed44060748476a06b296c81a50f5859e1942859c0e115ed231629e88c5090d423626184c109c20f2a197c0ab065e02ba844c5492421421e1658202842f07940f38216a10b0e34908427d84fa036283fc36504e20c9283dcba5199e478a81ac4df15f10f061e983c0a06314f426f8567064d4056950921907f1404e14d8f4ca02308bc0f94b5383ce01145a94fe7808a3b927f1c0451cb93f4e0398d349f9f01547f64d1383ca344a203c04d080d37a66f4879e97cb079c5f24fcd87421baa374c3a30dd107e636a81f8904b00444124dd380aa374a5dcc05517712d2e41792a2880f101c28d8b4a880f2d2c28984069f970a6c7a94eb383d23aca7d9c0491dcd3ea6107926a9f4b16fc7764f9f80923b7264bc1e9192d3ab621383ce949f014c5274ad99d5a2b627cecfd301be40827cdc0e11f413e6685a80e11f713e5e7ad85bf1eb12c7614a8b1c9f1b075c0ec80f69f173ffc06f8fb89f0b07540ec81089f0315c454f4f759c4e1f4a7b2c27b0c393d3e24884629d3f16fc74f41ff892207fa33ec5c10cf93d262e090c89e7b43442e190ca8cf31ac433c4f3b84f2036a79cc5710d893ab60708eac9e6711ec8cf4bcf979e2d7a608c2bb092a304277cc5c31df12d4e5a991a89e633ef406f900298ff31fc7df4f2f8266043a796d03501be3f9a503c0ff002a04cc5034bd597aa118a160c2c1050103ee16080fa9e5743742e190d69e4f0c348774f23860247b278dc1e91e3535061af8d40930f0e1c2cd838f0642261a096c0df02593c862e18fc68e371b2c34345df8bbe07ba32dc71b0cb50be617c8cea9b6b005c6da40b381662a9a78dca950ffd3c667be80e71e793bf602481a71dfa46fa0b5c049034e05ac8df4d679ace192277ec73502213be68cd883b035d39fe25d8e7e9dc73fac072903e9da73fb406f8fa29d93401c06f8fc09d8b170487a4eafa17e039480441238246081a69dc51307e52c8614f8d3a95030d8c36545c783ce2a02096c12d0b8e3abc590857724a53ade186905e9d6b201c2dd4eb3856e45d2758c29f20e93abe590812d0152171a6f8c1e5041e37c2756cf9b01ca3f32754c4bb0c993a9e1b685ff19713a8e75180df01c640a2751cf9d01ce3f6a73fcd890ca139661078aa69c9b434c0718fbc9c9742540718fb09c933f0407190d69c8b465c622412d85ae12ec09683be9c7f0c1c142412d840e315c0964e398fe616ea64bc2b7192d38c66c2823f0b7e45b43b94e2f9c5e039c0748ec49c5f3b240728ef89c5b0a7c05e4e2b8b7e480a714cc0d1b3117e62df85f89c4f1db43c78a8e9c23) (ReplayFast.packedGroup 6 0x27b62d089650e2e16941f389ec9423122409449ed92ca038c4f681dd03c204a413f8a1700aa284250bc00707720fb423b4a11871e0e1c23481aa941b0a04506878c93db27b44b280e304fe07741c7838703c2049c15882810f1a28340d543b3876611da506c3a11542079a140c281050a0c1c058851d141a0a6c65b830d191d28361ca838f07320e1c683830d19a927b64b2827f1091261e1e98d14930b025c8f381fa92cb34cc4b2807104fe25944c381dd03c2049c4c2895d0252191c15884890742166c4f68aa1234526160ee81e1024e0ac40948489130a010c1d089ed8dd2079c279878d1c7e02c24c3c965077601c44c349b78c0e33c24c7cc1f07a6321a4c3c5a10b2607740f091f4930b07740ef817f03020c1c5d04965993625944c280df1a660e8c0ee81df03c2049c09482b109120a043c691b908ce13cc0c0804303cd259666d8d3312ca261614f829b1a0925a600287d292cb09fc1c783950552166c2d0848703c6077c1cc81e112ca11f46be8825187a25a44e48985002e08a4522496983c6077c0c686cd18d525960ee81df14c62b6c0ab815517c525762c9898692ab29a40778a0c9283078c0f080390076082c1e8818e881b0014206491183ba0784488493380a20602497c4930932362a494ca15142218c450b491f856e0af46b4491b8b4216941f381e11ab630bc6af8c9f07a608444f64911859e049a47ec39503c60e640f0820b044e4a1c0c748f9972e237641d868a919b040c2d548c581be060245bc01d003625da459c105020e2762451cb1b000a1ec2424c1dd03be0e3c1c380e710922f1244fc395071e0e641c3823f1a1d227615182151489226e16b84bc81f3079c3b54001800203e244bc001131d22460009108878300041e0488d80023be2440c001136d21a60008d9e836f00040db485d80023bf2426c00117ed20ae0008cc8902300049544805800245f2301c0010c051ffe0008c768467000411947f780023f3231cc0010c71045e00081168feb00048c147df800231423e6c001251d1f2e000885c8f2700045524791800220423c1c00110990e2600083888227000408946eb80022c322f6c0010bd91b8600086e08dbf000436f46e58002462235bc001237d1a7e00087fe8d1700048cd465780021fd2321c00122dd16b600085ac8c1f00043fb4005800200122f8c0010dc916ae0008a2086bb10541e2416b800205aa171c215042233b215fc00118090a86055842d04a107a60f181e10075079e00086ea83cb13cc18380b083570c74058400183ce0794000903c82cf0d8c191402f8602067a000c02f000207943218fa320b6195c6e18ae5040e377418183010266228c326835c805f00040f286431f46416c32b8dc315ca3774099802f20ba081c18183011146195482a402f891207943218fa3005e370c82d847d08c61f2c398865700022b946ee8133021e042c1aa87c90e4638441508295102e0b8c1c5838319e633bc66981e903ce16ac3178a75051a0afc7f683230f221e4c0d5866b197e08243cd886920b208f482a860f0d7617c2000c1e5005e370c82d847d0cae334c0008295055e0cdc1a0833f02ce122423187c90e460a4c005800901ca3fb48cf8bad1cb9059e000829503ca190c7d1802f1b86416c23e865702ce417432682070ca61a7c31583cd105e41448dc8fa682cf000414a81e50c863e8c0178dc320b611f424a84630f921fb4655905480031e0c0f286431f46195c6698bd30d6e059c34583251a1200023c1c6430cae067c34a814b0c9a13bc1e689548d6f195c33f468b8cae334c5e980e5051619fc18b83248003079482f802f1b86416c23e845d1fda472c27f87cd0e8e000446292b90d15059e0f286431f46195c66986b701ca1e0c14640019b860004494889d123e040407681668f0707947f6802f1b86416c23e845d19a6000418383150676417c34584ff118a22746d4810112511ade32b828f19a5190e32b8cd301c21adc6d886570c86334a35bc28f19a60384157833705251a2e6e1889b123603b4459465783ca415466982cd03ca417401782cb1f461254158905b1b8600bc23e882a8b730f341e5856f09810d7682a865520b90cae1e985bd177a0f0a017c1e7005e079481e42fb9f0a052a12dc2cd165229ea120c7572202137c2b784c4842f1a9c356850d0a8e4402017cd5505f6334c074802f04820b3453d8217119909063328ceb09d211d210bccd3059a19fa017cd5505f6334c5e9802f059a29ec3259185066e0d8c345402f9aaa079482a82fb198a334c5e9905d06ba0a5482b802f1682085c10588cd05920c941a083431b86416c32a88a311fa22dc4b485d501de16e465588011009085e0f28b4120ae415417d8cd317a6233410282c9064a0d0c82d865511fa25a42ea85d912ba25042298d52805f07946aa905706ba415412d838503ca41746798cef05f633146698bd30cfe0b2c3ef8fa304820814123802f04e209bc82c88230c1a24bc4b2895d11f2237444086b70cae0cac10b424184b607946798cef03ce09b413d8273043637743c186571b8604cc446889f1122090444b478383ce228c499891112ba23f409b8241869a183419587830481233617d8cd317a646146a082088d170c9433fc20704da08221aec1e50cfe41446698a7720ba41540f28cd31f4629cc170835d149e))) (q (q (ReplayFast.packedGroup 6 0x11bc5208d2c82a71ba41408395071e0a9c0f181df03c2054c008803b074e311c1d5807d1a4e0e541c78399070e34fc64e8cf1136e246c62a46e9826e0e642d2920703d216842c9895d161e0c8683d8425097d0a0609b838f0b361ab41c380b115e60c820a9c6e9026e0e541cc82291832168433489e703c6077c550815308ea19341d883ab05621b3462383cd130e0e840f38c550f1a260c4c4898f034e0a0466f415388d20bac25886e9072a0e6411481528b33279c2d081df03c225544e08a070b3230e2175c395073208a41c782a703be07846178cf71abe359444e8c9e82a734b49148a0c827308bc69f41378dd216841ca86690c5e164c1c78387026e19ac4ae83210d9202c4325864908de0ac4258815305d628344c34137827204dc0a9c01103c2078c4128395071e0a9c0ef803b001a00e41e883a7188e0eac021820b00fa054c67b8d611aca327c62c82a3123708bc5e7415382a625043b5891b0fee35d24a0caa7144207c248dc7650ed61fcc3fb8d7b1b3235e20a9c3990b4a481c1ca81df071e0e1c6808cd519fa340c6829205189a183414f818d14cd04de1cc85a5240e0e3c2cd86ad072a0a9c4f3838703c208a409b82eb02a6340467e8d03184e4814306829f0266282a0a9c3990b4a481c4f381dd03be078414e891b128236446728c35195204cc4ed8a0f1416272444a85d502a620124a0c29d03ba077c10a8c25187230ec2df860d12422b8453381551051246e4f381dd03c227a4558810115590bae1ca83990452169490389e703c230bc67b8d5f1ac2358c64f82150c1a2fd209cc3990b4a481c1c7859b0d5a16841ca8669054e078c0f0800b0012246c1038039056204dc4a08c2f19ee357c6b08d63042a18345988b450c462d0a09bc3990b4a481c1c7859b0d5a16841ca866913ce077c0f08d051b46369c6cb8c3d0c1a08544f88a4b168a2d0c09b813905d525061cc85a5240e0e541c782a7166e340467e8d030b7e18344a08ae6966f0a746018ab104562cdc5a0821518c208bc6c84b41983608bc61c49879afa33e46ad8d7518620a7410a8ab0923701c4004839503c60e640f0820b0452209401d8d7b1afa33e46ad8d751af20f446cc8e2710111ba61c3838f063a02c455084f30b420e5433481e905b21934244891b1a4e1ba4699491b870e0e3c18e80b11236164c2d083950cd207a416c864b10921b2248dcaa10b420e5433481e9070e0b643268489073208842d2920713ce164c2cd8a850a4a12c448d8d7d19f2356c68880d51ae9246e4f381e303c20e8420685ab07a210440208605130e08f4759891a876700241d94b29995232bc32a8cb2964b28546994b0da35a042a568c04718a91ad635a8180944f16fc2d64a0195a2040450049f78b8216b24e6c06112e927160f181df03c225e44e2805f12e107964f386b70e9207924c1c983144d25e60ef81e1139a078c0f089f700b625e20f2c1a702ca0794552498383c607740ef89831466016c4cc498383c607740ef806100be260a572c053230d2b0624a89ba944f078c0ee81df1582289c02e899295c7077c0f089c500ba27da56dcd71142a3382552c1a725621b92544c323016128560738a1495071db434f4a7580c61c343724a1583ba077c50a4a6386460b821f3c0e70a3e0f9a4aac1df03c227043108954942b147c02a81809423311c8ff49e783d232f24d0c0e52439259650a81031799250614f8c9492670aec68f4911882216aa47ed1971811231602381e6913f01243c24717874229a40fd43e783ba077c49943b799c20b8e651818d18b50a864a082e31a2907a64b280e1076e1c5c15081dd03c204a409382b1118a010c50881e9070e0fc42448399049e0f9c44f8c7c87cf16842d283c707cd227e6868411113e1094531894103fa1ddc3d783c51a59227e1cc8395043e078c0f0889f185a25043d6cb25134200644f341e98542231450883f1082225940ee81e101c2049c00382b10252122448883b703c607a401c83d1078e34b447e8b1b1a3e345468d87ad10762e5a4c3cd11130e30a2531ca831861284646283eb054202c41c3838f00aa0c8c4b280e112220e6438b83b7049e164c2cd838714221b2c8d14a11873216949038604928308341088cfc918b0a844b280e107ee0ed40064717854202c40f181dd03be0e3c1cc838700a602ac056842d04a20edc462921a8543078c0ee8399070e25941db82a118fa298c4b280e114ea284438b851d0a3e0e1c1c7832305260ac46968aa112822a0e1d081e303ba07840f3840d0b561ddc8af81fd01220234616801d12e5250653a8a1112ca298c38b851d01c2147c1c3838f06460a4c1588d2d154225040078c550742078c0f0800117a2103253ac965076e3432508c96503ba03840f08a1094d3079c3bb4a6383c207744b280e11422298a44fc89f1a89298e6998aa1142f13cc4ddc3a3142d262e4c589a900c226ea529d1710c1d0f0e4c783c292cb25946934a1792d2119a4f6ca4d138a03c452949b982d21d1c3724849871e0e1c28e80b1063a285c424496592ca1c5c4f68d2c8543014c15080ac9313078c0ef8989150626e402d8b7e948b079c6494a0d8a3e2832510c29d195d285e1c78387151127b64b280e313da00440f081dd024e0ac40f1803904160e541c3838f073233c464e80b3853602ca206c3a10819) (ReplayFast.packedGroup 6 0x16dc10583d1040e0f341588489172d077e32a883d100e4a0431d848905620f3410383d10e8907761678292838b014c17241ab80a2071491e41398382288c09bc12901630bdc0a740778162077c0f18139016201540588a151a6604dc4f38077074200143d880b1092607946038bb8826f02c40ee81df026e13cc0c080e718aa07a41fd815103c6078410f8adb1b0e209439d8c330356320c05b88711a2633ea10fc3a31a5a07a462a83fb03c607740f088250e7634fc6168c7d1a2633c20f2c077142e07920f4c21f18fa315412b80b103d216842c9838f0732285412784bf09e608dc09b807713ce260c140808b119a08c2140c9e713060a0408181e303be262a12bcc5503c2078c4128c2d188e095c4f380b7050204cc64d428183c607844bc89cd1389095e10f8c7c849f02c402a8dd303c908c64bc805f15c5087e4f380b100a2374c0f284f3026e4a4420883e7043e124c699421f826e01dc2d541e5816207740ef838f070e1ad40c1407780862a840ee81df0162060403b80711a5901de0ee804303c64a2c6238aa1016207740ef8043030200240f18077252906ae05880e713ce32940998c328273004c5084137827234b40588055091204dc140848914821ae40f189e7020a040c0f0882509120e641c38257016207a41ca81e303ba0e641c382270356039416c899524a2087a0d5c1df03c61b3405881dd030205fc20d85a5073218741ca822703c607740ef838f054208c44c88aab1572289455b82a9155104de35c8489016207740ef8399070e290412a813702fe039424481e103c620940f4839507320e1c23682d9035504de0ef81e30d7207840ee8399070e095409b81e5138625c412789c683cb106c1cc838704aa077c0f186cd03ba0e3c2d281e1073a08dc30e82a703ca278c4eb89d913ca0aa602d85e918d10a9e2d283990c3a078c0f0897d12ea26044bb897f0bd217546d041e5871e077c0f186cd073208dc1c3825503c2079402d89f3049f022463e41e583be078c938413783be078c36681dd071e0e640f0897b13c2273c5018237011204dc4fe41ab872a0e6411382a1043d04e669681df03c61b3435c929513762c94058413780b630fa058c1371aa204e469689e719b6077c0f186cd03560e3c1c383a1093207940f38323016213cc12782a70356355a153c1ab0b360e3c35481e7054e27dc65642a78b260e1c09b81ab0d8e16840f48139098a077c0c689b9153219bc54b424f98e227dc63241e583be078c93e41ab99b604dc2d081e90b2604e426281ab03ca014c4f381df03c61b3412781dd055224bc2d584110159098e008925883cb1e7c07488488357077c0f186cd049e04dc2d081e90b2604e426289e703ba0edc0d382df03ca06ac17188a8835704dc2d081e90b2604e426281df03c61b3412783b705be06ac0f2c9e7034e077c0f186cd03ba07841d087ff093207943e985ab081a21744ef8411056a0bac131818d01de118c153426383ba078c4cd81e113be0e3c1cc8263046e2b1a16fc1df03c61b341278137027235fc1d082de876f279c0ef81e30d9a093c09b85a103d2164c09c84c51902322c1d084990dc200142d5840d22e210441e882eb19062bd400389e70932078c0f0803b07850bae3cf851d00160fe216fcc6f191632cc0c681e4855304e4696424f95a2336a0d5c13919c20edc0f28c80827304e41c7838703560e1c0f48137072a04e416d81e103c620942d081df071e0e6433282a90452081c150821f0dde0bac1278a47166a27ac59580ed1651093e4f3891f1265087e36d892913cd04e62c981e90b4204dc09c84c103c2078c412839507320e1c2cc82df043e22cc217824f113a1b6c150c2a118591b6e4f381dd03c21b6a44ec399072a087c4f3889d128224a64948107020a27524a0c1f7054230a2494c9e703ba07844f78101156522ce1ca838703d20b7c2c983990d9609444ae88b3125225544a085e9113924a62d083950cca0e1c2c986cb13ce24a450f8ba3179a2ccc2f485b11b2924a62d083950cca0e1c2c986cb03ba24a45678aeb15d217a43188daa925316841ca866513ce07840818965125227ac2d88d9a9167279c0ee81e11166284c50e495d8b4a0e6430e489d93ce07740f0889d140125064f389411a3125564f381dd03c2287c083810513c9250615e8daa9167279c0ee81e1143a041c08289e2913b279c0ee81e1116516662c981e90b4204dc09c84c1050307840f1882507320e1c23686b91482095209cc395071e0abc14081e103c6209409b81e9072a0e3c2cd8399070e04e488082af14e60b7c23683ab0d5a0f2c0a9cc8d0d0d04e609c846907560f3209ccc470732169490385a1026e0e5433281e103c620941c7859b0d5a0e541578399070e33c46a58c9d0546166209bc13702a604e407485930b4a14743cf9101113a12c41d883f116a210c2190c22f188904e666d8d3302a607a42d0859303c6077c2d286cd15a204e436083211ab1246e6bb83b8827304dc48d83a30271246e0f485a10b260e541cc8387059a19a432684bf0d720954104413983be078c3668d3918aa34346788139105522761c7859b0d5a2bca374ca5315e10a9e1ca81e303be0e3c1cc83870d9a3172140c38f070e298a0a9c38f070e2a2409b8593072a0e3c2cd83870a4a0abc5314137826e0a04374815300e2)) (q (ReplayFast.packedGroup 6 0x18b432f449d96ae055436981d706522d7c26a87a30b12477c284819309ee03b21ecc347067a0d0c5ab834f069229340aa86d303ae0ca41c683d916c21a5424e874b23be493c3ee81bd0106022c4d180db002a1c845af84d506621e8c4fa843700662d62390c347067a0d0c5ab8349149a05541c3807716c615c435fcb6b0cea141a34ac343068e0f645b08349149a14d435f84df16bd12761a1834707b22d8419e8b57069e0d2452681550da6075c1c58329032612745af80ed09aa067c27b80ff0d2a1c844d1449d86860d1c1ec8b61067a2d5c1a78349149a0554369838b06520e1c26f807716c615c45b5849d09ba27d40cf80ff0eb112761a3833d06862d5c33a834f069229340aa8329071a1d7c49986bc87b30d1c19e834316ae0d3c1a48a4d02aa1b4c0eb838b071a133c1ec924f093a1e8421c8435125d1f668fc8b5a893b0e341c58343068e0d24526833d16ae05541a783d90eb61f6426783810a6a14bc5af8b630d7e163427584e713ea2d6408183bd093a18bc3188b6b0d021b1a35fc34706860d24526852f16c6149c35f823087b3133c36981d7037a06ec041808b01fe040c4d189f501b600c400a8033163e2d642da8437077a0f643da87e90a6a47cc5af475f83ae219c43691df0ebe1be40ca81bd0876015c041891e8d7f0d1c19e834316ae0d3c1a48a4d02aa159c2b58b6116d618c44a086bf10da1d7c0dd80ff020e040c5aa8aed13e925061a38343071a24ce2f185e70c3a2d923acc1bb0eb2477c92786d303ae065449987a109b213745ac89f5074a053c5ad803300ba268a499c437086a2d641d28b5a860b03fc1a3833d06862d5c1a781bb0eb2477c284924f0b3a10cc2cb8349149a075c1948539032a01744d1845b08b2113c5b28b5916ba1b543ed87a116c2136426d8b6713ea0c1425a84868f8305540ae8abd16c615b40e7469586521d648ef819500ae1d6c3d98509249e0d1c1a180f308f603b41c5838d0d2a053c0198b5909a624cc2c486d516ca1f040bd4933868e0d0c1c6843d088624be5ad87a5a3f22d9234ac59d09e213bc27280dd16ce2d645b080310da62c7c3ed82ef16ba1e6c6b6825d169913de5ab834f02aa07541c58329071a06ec0de80ff0106052c0a38695033e167426484ef16ce2d845ac86d3020e2d5427b89a30062036458f805705de16d40ca874f0df61d54422837f0fb6197412e8b5d0c5e18c45a68c8d16d513de369808316ae0d3c0aa81d5065202242228b4d0f46477c0ca80b90f4a0bbc27b8b1e925310f43d191df032a015c02e891f81b2268a076c0ed13ea03bc5af40ed81e603b44fc48cd8112097c064472183aa10ec04585630e41074e03681d3029e16542ce81a3071a03720e9c3930716074c06e436186c20742459c579039922765d482a4860b13c418286648c6f18dc35d484983b2137437c48198c8233aa2d3c4470b4d1fc682890c9045e39b23f0d0c72192183486547c189a6005400883d70f3b01c492c47458206050239fc4ad08f11ce611f8ef48dfb0e8452991d88ddf011c67f46dba162085482346b9861a380a35ac3df0461194637e81928c9314441fb45e589ae0bc431087e08b6f16dc14d8cd08b6f3da414e8f888a5714ac7f645a58bc61af22afc37f0df6064a295ce51045e401224bc555086a14aa1bdc0db06f6028c0528aba86f72b0c0508b4e85d3098492441a9899216342ce81d9091206a407680ef16c62d5c5af8b5916ca154c0ae84e90daa16243f38b670eaa48bc42287b305e216bc0ca852d00ae16940a0849907b106a6264859d092e0ba400a81a9172a16dc36a80db01ba015c3f7855f0ab62b240518b8a83530054264859d03b2154c1bd87f10b12015c3aa80dd0e3e06a44d2437b802a167436a8b7717322e140ae84e9003a00645c68b23135a324422f8c23009a329c073818685d313240ec85e50aa60ba42c486d506f62ddc0ae811485d31d54917871f02860ba45ab45e5899216340ec8b7516c62e0c5ca82e90daa04540a1815102aa1cf491788190dee1f6c0e78b8b0106028c4d585a784d2032224bc4c903b21b4c17885a702861cfc0b9884b0fce154c5c18b950b5e14b424b81b28b4f1b4c3298489099216342ce80150b4a015c3f787f10abe156c56485b71716028c06d45a583b2005406e85a50b4e16dc29785530bca1b4c3d191df0c9203b45ac8019134519260da80ff0206064c0a881cd103117965c38019135d16de5c180191355169e2d38b85088e269a2d3c019088626b22d2cb81003226a22d0c3cf254a15a4118459b831a2a92094c1c1025116662b685730ead164e15b854fa2be4744088411f8c1a047c307421d8436087410f44c18a9e0d2490844bf875601dc1e6442f89be12f220dd05120ba462c829440794720f9e288823087870a4c1478a5f066e087a1dbc0490fe901de03b8a6c873b01dc83f439980ee40d21cac07720290e3e03b8af8870f01dc818432780ee101a192c0771a990bde03b8cf485cb01dc6e342e380ee37a216fc07714510b6603b8a3a856b01dc90542a980ee30da153c07715fd0a8603b87c0850301dc3ce425780ee1ce2127c0770b4d08de03b9218846301dc193421f80ee0c920f4c651199e19220f2c077079e15a49528475162228620f1c2d7040e193418181e189d219a20efc83d100e19540ef85e52486) (q (ReplayFast.packedGroup 6 0x2934066802d16b2075c1c58329088a00dc02c89f509b602ec55e80bf8ada15e42bb857316c62dac5ae8b610cea1b3c1a887db0f2e0c4205dc58d0aa2162c1a780bb01162d7411b856f16d62d843678103251102ee0de875d249e1bdc3d0837d019101661a483470686293419e8b57005a2d641c58037088a15440eb838d01762af427b8059020a1d7205dc58d0aa215b42bc857302322d8c5b58b6116aa19d43678351099a211c31b4059888a16342a8858b03ae022c27b8b5d249e08dc2b78b6b16c21b3c26687a0806f1634019c0150032053c4fa402d86920d1c1a18a4d067a2d5c1c58329006600b44d180370462033405f8193032a01745ad8059002a053c1d280ec80b30ca41a18347067a2d5c1a48a4d03ae00cc01689a3006e08c406680bf032a016402e8b5b017615441c6811516d615e411b8abd16ba0d3c0de843b0eba1bdc2d388cd16ca17ec5a6411586520d0c1a3833d16ae0d2452681d7006600b44d180370462033405f819500b201745ad80bb0aa21b3c08a856d0ad20aa455e8b5d16c249bc1ec843b249e2d9c3d084d1027f1a744fa411586520d0c1a3833d16ae0d2452681d7006600b44d180370462033405f819500b201745ad80bb0aa22d8c33a8507068e0cf41a18b5706a20e343f187b7167a21b42d386bd0bfa2d9205dc2310aa2239c05d813f157a15b42bc857316c62dac5b083510cea04543f187b70f2e21b41878637148904fe1188551069e022c5ae824f046e15a45b08b6b16c61b3c33a81150fc61f743db85090f4221b40dd848d0d750456282845f074a2d7a05fcb57149a08c406685510e96218c92787dd017e045455e834f011606ec5ae824f046e15a45b08b6b16c619d435d84950a0904562a8856d0af21afc5b140bf8e961f7492788630eaa2d5c52680cd0aa2075c1828b6100fa2af42b685790aee2d8c5b58b5d0d9e0d4433a86bb087614142458588806f0d0c1a3802d13460d24526833d16ae0ca41c683810b1a132427684e109de095c5b38b6113ea0bc405f8083006e050c39e81058dee169c060d20716c902fe02681930e9e05cc09f868301fe074455e404d82a21f0201bc343068e13bc4fa84ed16ce0bc436984e116c20d245268257099216340eb833d16ae0e2c194838d0702020c01b805d017e03045ad804d03261c7c0a8815516c62af40e680ff036a156c1f48b5c809b1d3c37d91df02e60dfc3d18683069a156c55e8b4d01522d7201bc4ef13ea005c58f801509da2d9c17884e116c2095c26481970e961d3c3a8878102e61bdc09f80c7020a2d945aa91ef044e345c5a681f50bc60d3412f8242805b0d241a38343149a075c19e8b5706520e341c0803713ea00b42c684c909da138412b8b6716c21b4c178804d002a037406d8057032e1d3c37d875502e61a0c55e80a101462d345ae82e90ab62d942c484350fb1013617886d3022a46ec0a8815500ae1f0455e80dd0142073401a8b4d01fe2c7c1a6825d06ed00b61a18347006e27d40198349149a0cf4194838d046200b43b080dd0106005401a8b1f05da050402680ec82832d5c52680cd022a064c268874b16c2493c18240cd82aa057455e856d16c501361a38343006608c401b89f5071601341d28b5b0cd22d9c36984dd08ba15441a48347068629340eb833d16ae0e3435292070cd6145c5b28b63087e05748ea404d80660612016c03304620d0c1a3803713ea0d24526832900ae11fc00a802d006a033458f82ed0efe2d7c0a0804d074a01fa0a0c34706860ca41a48a4d0efe2d7c19e8b5707021f040ca874b0e9e493c3ee817309f22af42b981c916c203fc268814089f315441a3833d06862d5c1a781bb02061c845b0447f806e0e3406d8b49006608c4025808300ae15441a1834713ea0d24526833d16ae0ca4004807f074a2d7c07684d7032e1d2c3a7924f0faa0c145b0847f08be1a945b186810ada2dac55e835102aa06f2182c55116ae15cc2b38abd066601f61a781bc806f0e2c277830480670d241a38343149a0cf45ab838b06520e342ca854b0d46151c2a08b5b16c6057424e874f0ea2477c0b986f700660c145268b5f13ea00dc06e80db0096205201bc015006a1d0458f4033949a2d6c0198b5716c605745af81d700fa268c02e8441006e27d471d8e431886135c3d184f915f6390201bc14f002a00dc0658265163d00ce076814f18ae00540198b1f134601742208265019512760ca819300ba03b44d183058066053a12bc4e709de03b209ac347068602e41ec8b5d067a2d5c1a78349149a055436981d706520e3429385830a6a14e42978b5f16b62d8c2b4838704622d8427584e713ea2d6408182f103761d6c92781730f361d1400a80191346036c0528b4d04c21e9205cc347067a0d0c5ab834f069229340aa83810b1e167405c85390a5e2d6c5b1825708aa114c2248b5913462d945ae85af011606f43ae924b098e178c2f38b6b0d021b2205cc433068e0cf41a18b57069229340aa86d303ae0e2c348849d0172493c3d084d9099e13745ac8b6113ea11440cf830516b502e6219859716ae0d3c0aa86d303ae06f405c91df0f4613642678b5916c2093c22c8b5d0116268a05ccb57069e05540de81bb0866127423d86d311ce0ca40ca8193008a13dc0f389f5105e06c426e8135109202e442589a308b611645b28b590b5e) (ReplayFast.packedGroup 6 0x2d6422a89a3067a2d5c1a48a4d02ba14bc36a859d0b1e10cc2cb81d7070201f45b384d90b5e1be43d088270fba131c2f185e716d61b24335807680fb0d1c19e834316ae0d24526805916c601f438f802d00ae11245ae855508aa268c29786d50b3a10cc2cb81d707160ca43328819090e18bc5b5846b096a0d442f382fb10d6483c09d89f480fb0d1c1a1805916c600b402b844916ba15542288b590692293429786d50b3a10cc0eb833d16ae0e2c3a591df10c61e8c26c8b670cca2064317837116d5015e1a3833d06862d5c1a48a4d00b22d8c0ae852f005a10cc194838116b6015c2a985550ab22d845ae8abd089e112c4d18b5900ba09a40ca87fb0ea2020c37b8779019600644fa4057868e0d0c5ad833d16ae0d24526805916c6057429786d5005a10cc0eb832900ae2d9c05c8abd0176268c02e807d032a47f45b040bb86860d1c19e8b570692293401684330b3a1b5402c8b6302ba14bc2cb81d708b22d6426c87a10fba2f2c281407d8daa075c02e81950ff6477c04187a3253a13744fa40779796141202cc02d0b3a165c1a483470686293419e8b5700ae2d9c02c866b0d022dac1a8807d16b614e403b80a396c211a4243407d88661154228844913462d645ae82690b5e15841604077899e1b5401684330b2e0d241a38343149a075c19e8b5706a2050202cc02d0b2e1a9202bc02d0b3a0162016c343068e0d24526838b005a14d45af805703c22d9a02bc347067a0d0c02b8b6b06922934016852f16c614d45af83870a722d6c2c2857b0a4e0ca41c68381026a2af42b6823109ce13ac4fa87a505e22d645b0863116ae0d442d7852d01862104134826110c6268c5a691e1014248c202bc02d068e0d0c1a48a4d0a5e00de5b18681153900b61a483470686293419e8b5707160ca41c0802d16b200dc05d80bf16ca015c5b5807704621a8c2a385410d9219a45b185e316ce16bc08a80c916b901de1a3834300ae2dac0168b59017e2d942218349149a0cf4194838d0702165403b84e309e22d844fa807d035101de1a3834300ee2d7c264805716d600b45ac80bf16ca110c01b80bb069229340eb838116ce16bc05186f90b121e8442588270eaa1f740668b61020a1b2436385e30c5e184c1bc865c820b0d241a38343149a0cf45ab866b0d022d8c0ae827c819b0d241a38343149a0cf45ab8329070213944fa80ed0e3e03343408b6281470d1c1a1802d16b202fc5b28b670b5e01dc02b8b6b006e0d24526833d0702028c2f186c90d961a045b185530aaa15645b08b5d157a139425484a5086207340768f6d00a601c40c340a3868e0d0c0168b59017e2d945b385af00ee015c5b5803701760d24526833d16ae0ca41c6838101462d8427289f501da03343408b630aaa0412066c6c714a23e1c3178403051a210c7b391df061a064a051c347068616542a98b6300fb1a043524077868e0d0c02b8b6b005a2d6405f8b65088600dc1c0807709d203342758b6116ce1a044fa85af0d921b1c2f1862f0e3a0e44130855b169a17fc5ae4057868e0d0c05f8b65006e00b45ac807d0462015c2748b670b5e046202bc03700fa08c41a38343005a2d6405f8b65088602ec1a48a4d067a2d5c194838d0702015c5b385af0145015e26481d709c613c45b089f501da15743f385890fde05cc3aa8057032605440aa8abd039a03fc09e8015003203744d1407d81760d1c1a1802d16b20d24526833d16ae0ca41c6854b0a8e15045ad8b5f16c6134c03e40a3868e0d0c0168b5909b200dc05d8349149a0cf45ab8329071a028c118854b0a822d6c03e8b6281470d1c1a1811916be0cf45ab8351005a2d6426c80bf16ca110c05d8349149a075c194838d070216540a08b6109ca27d407681430ac215945ae8abd01462d5431980c3080609a4130884313462d348ef80a5009a064a0a1c2f103ae1f9c0d887ef02e609a402b81431346005406e41418aba18c437c886d0d7619ac3524119868e0d0c0168b59017e2d9422180370a8e01dc1188b6109d61574318839113e904562f18347068600b45ac80bf16ca110c01b80bb0692293419e8b5707160ca41c682310a96151c5ad8b5f09a601f45b585ff169a13f441386fb0f321c7c1ed80ed002a053a082cb5f09922d5c5268b6302ba2d645b2844303ae27d407681a90e3e2d843a891df09c6492c3d18b67098e13f42ac8331134600541bd40cd868e0d0c0168b59017e2d9422180370692293419e8329071a0e0403b8b6109d606a44fa40c996be134c22181d702ba155437c8589104e1d545fd84c70e3e065458f89a301da015c0188c228183046c0cf40a397de1bb4051815113460064198407d887a075c0ae8675092e155c4948b5d0b12020c3aa850900fa065455e805d0146268a05fc38d240d02ee1a18347071a1b540604059871619a201bc343068e0cf45ab8349149a03342c685510b1600b45ac81d706520e3401b89a300b22af41a780bb10de02fc0648589086e110c5ae8b65046e15a45b58b630c3a19d42d240c986860d1c19e8b5706922934066858d0b162d643678b6b046e15ac2b88b5d03062d841de83c919c502fe2c68551068e0cf41a18b57071613642668b6716c219942b385710c5e2d8c5b586750d7502ee194838d0eaa14240ca807d00ae020c06c4059819a075c05f403786860d1c19e8b570692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353c09287290e561da43c68cef05362a9c90b820b01ee342a091c09d01c2349464c8c2b02461c140b7c729024b05e4387412383b2076c013801f013a082c14380f782460f32013c1d903b60f4401381cf1a6d027607b809d025634dc15880d318560f341e881251a160b2c0b78d24839f0854677416f83b205bc64c412583b2076c10891790f56009a04ec0f7097204940698011024e1bd44128279001a09f404e8d47039e08241c1822084fb209437a82790382213c32c8480824b30ac1d18125000e004c16c8cef18a6350c69e8d370f9a08bc72241d38086003207bc1d3091203dc64c41d3a442074a0f1c5450461074e0e98cd91856078c0098cef18a6011c13e41259856003402181e318560e8c0ec81db0dc21c0400f8125050f0a1c69b41e3801a010c1d1804f18a6078c92c8c7a83c707640ed81d503c61b84208870107920f44010416f81f6352207bc16f03b2075c5ea80f6850f084468541d3909e314c0e981c118f6011413e8cee83a733bc4278c5303ae07541438043008a003463d80110e760b640e986991a8634f469b860d14790a1e4278c5304fb0e8c0eb81db0dca1c34031822f1a7904960ec81db03aa007c010820b07a2081c10283cb13a604944b98141889e0502134c3a303b2075424986e10e62042a12fcb0f0c1209c46d6425d8976290212bc1a7172e044439b883e8487092c5cd8369041108de15e854e844f049c254814e83cb01142cd41e3808a02dc04ac0950dc107860298900839b001c1dc83eb079506fe02782e4837b37547ff83d3200506ee362856b0ae211ca0dac3a30dc106c602782de83530a6c53e419f92d2118a0cbc5911a5101ae006809f00d601da0cac2450405064e23e846503231f248dc9197169506162e0868b10aa19f20b9c47708ea142c25082308297147c2058405081201542418231028615dc3d341438312060419d8d348283029455a413f8caa499c307413d850e469a09dc6c1161e356430b91f8826b0f4c56f8c44823706041b08186823341bc14e9114822b148c6e986c110bd041625a81e31675033625980c681971fb432b40c98a3e01541cc8476818f079423c40c58a3a11da061c4750a16093a060c36f116502fe2ae863681770c643478369052502e61aa8563037d028e2ce84e3079a10c203ec381071a095203bc26f01b101661b686c680af121423b804d80160fda01bc3b9001211da019c4251a521214241823109562902018c27b1a2d00b61a38343067a0d241c5832916ae29340eb802d0866167402b8b5f0a6a01f401989a308b611642278b6516b22d7436a803701da052c0a780a3002a00c43f48b1f0f6a16cc1ed4037868e0d0c01680331346015c5af845508b62d9436a844f07020ca41c5833d16ae0d24526807d0a6a10cc0eb80370b121d540c98155009a2af404e83f4806f0d1c1a1802d0066268c2278b5d08b22d6422d8b650692293402b8b5f0a6a163c21981d7067a2d5c1c58329070215842ad85550ac62dac5b08b63157a1a0440c8a510d921b1c5b38b550bc618bc17385af069614b48ee884304c2477c5a6819301420132019c057005a0d0c1a38349149a0cf45ab838b06520e0403b80330b0200dc5ac84510896115c5ad8b5d16ca017437985610ab61554134875116d62d845b186f70d0220640638a5116ce020c5aa82e7009a0d2c0c8403787020ca41c5834906860d1c19e8b57005a015c03b8033149a2d7c29a843300b201340c9874f0ea221143de803716ca02e45ae844916b6017420040b9805a163c1a1834707160e042b0855b0aaa158c5b58b6116c62af4340881917de1b1c5b38b550c5e0b9c296403786520d241a3834300ae0cf4016807707022d5c1c58033089a2d742b08555006e2daa02cc38106520e2c1a48343068e0cf45ab802d00ae01dc019858f086629340eb808300b22d742b0855b0aaa2dac5b08b630d02206452886c916ce2d542f182e7069602e45b2845315c902e613485af23b90166224844d16b62d9402e87d10de500ce526807d16be14d42ce8059029e27d401986d518422d9400c845716b100ce2ce843303ae1fbc2c4805d0eaa2d6c0c98451009a2d64041803324c501665268b5f0a6a10cc0eb801501722d9436a87e90b121bdc3aa85a700b2064a03bc38b149a1674076814f00ee2d9405cc45708a64a7a03bc0ed071616740a7801502960e041948b5700fa2d7c29a843303ae1b5403b805d16b611442248b5916ba028c3d087e9249e1ed427b8abd02362d841de83d68147156c2b18b6102362af203bc2690daa2d7c29a843303ae01dc06585890e32477c0ca8155009a2af408d8b610ab610845ae407d96be14d42ce857d09a6135426b84cb16b22d9c4fa8b6108a2112c22b881916b62d745b28b6b06a2179c03e849d02aa030455e407d8e96218c2bf91e080af00b41a3834300ae2d9422b8b5900fa136426d813f16cd01f61a4834706862934016805716ca114c5ad853908b6268c02e844d16ba115c5ac859d0866165c19e8b5707160ca41c0803300ee1efc3dc83d70ea60ef40518b6280ef1d5459e8195018a0166041804c80af00b42ce843306920d1c1a18a4d03ae0e2c36a805916c614bc02b845508a211244d18b5916ba155403b8b61099a0ef43f387b300660f5a03bc347068601645b1802d00ae11245ae855508a2) (ReplayFast.packedGroup 6 0x83c26d4505840a1414104436b834e2b820e4c8c306ce07241b582088a5b011435b44db89b62a9a28bc0491099141e1d1884c81371c5404d40c988fa0322282c2b1041602ca281ca83154d13f651b8cdc89f312244c644f7841e056a277c4f30389136e3ca876a81930e8c2df87cd0f061fac24483cd079e0f4420880c91b31056e1518c090ed61cac8dc847d19ba03f40ad889086cf136c46183670391136e14482aa89b30ae4107835b86b6339a26bc7690f161dac395847d20ee03f2267c22f1009133635b87291c210aa61e5800b079e0fe415483f48997084493b44c78f5a22dc4da801713fd12ce285823089530a7423f44a580923ba224ec2cd092f042414940a7814e4892246ce511cd60c3473d448b85ae04ba23fc21503e1118e1d088a286ab0e841aa409d874202720c9c3a30325028e27680a281db03b44f6413981be04e20d5c58f03550cd607f8c62844b0cd411244618b8619e20a5c0e70295101e1d08a2686af1464203412981be04a205fc357017d117e073888a83bb03840ee44538742220201ac459006a3cea228d1930409111607082cb0255110e05d871a833f0e8c0cf443fa4b2003401d804f24bd06a63e9878f0f92465c4ab81a90c8910f622c80d6886708bc68e42f58452088c17a820887ab110c2d98857247e0f52200c22f1dd9036606c803a87b315bc2b88600877b0a7c1de43c9845e43a21e0c4e108b208c215ac4a50461036611884e501b2035c13c82b4875b0df487f83ad20c10efe1be90fe877b0a6c8454391885a2ee21c3ce151d0e02dc7814225844a14ec328437f892212547dc437d9f963ac47a2437b87462244939436d86da0d7c34443798ae22a02133c2670c290dde346856b0d110dd629f8567046106de1d181b686e343f4837910f1ed61dbc851436f8ad2144420e823086ab10542e18a5307890d4614e822f14ae30020ecca7b059a07621a6c51d07e10d2e02982d886930bf48f9433987a649ec0ea42e98b1e0ba2198c26d06ca0dd2194c41524ee08fc3b988530be50c461d083c0861f010c182c3a10fe90bee1b58be685e30fc41fa80550a490bb617682f10a6614d454542f185da2a1c29d8bf085db14c429b85391525092e125860885d310a46ac42e7841a083c6fc42e585ca1b6c6f742e5841a083c71242c1a29e3e0c23e9134851b0d047e9428781c60b2c0ec828e84fb101411842698746195a12dc23f0f95033607180cc84430e8c37441d9821246120eac3a10b59073e20e8d288193216c3e5407b9bba37e46ff8dfb039e075470186930192194c31488310eda07cc0f8822b045e082c1078db31bd60684027840b002601ec0a08204819337ec6ff81d51c061a4c2e081cf1bf203246fa81d90caa380425883cf084a359a0ecc62910021a2c491896b06861a9a0eac0c91bea293c6dc8dfb1bfe37e46ee80f70a3a0b8c6ea8713093e12c46e686ab037e380433081a71b6608d432a822f1595073e6ff8dc105463772084c33714be19fc084418580a60b7a064c0c909e637e403883a11bf637746ff851f0a3a375470185c10d260614345869f060e1ae440086f11be60a4c14882b1052a0bcc5f5920d055e37ac12d8e00819301c41d08ddd1bfe11e423b847b07623704064830b1baa0d646d9416f8956059624282308247011c4dc410b8812101421182a11a4208c203cc07916de01ea084cdb1043d03de92280e70296374a07ac00b08ea12ac23b8b11039a142c1ee8230813b289c20a8f6281330e8c3c9409588420fd2010c0e72475007e1d0801f18a6008463d804503ae076c69e8cef045e29d2010c021009700443ce401f803e012c63d401f803e34c404a804919b2102c57d4095812a10440d040958742076c0ea804b012a31ea025c0210022012c0bc402183b2076c6158d491a6e33bc1e9821500421c043b28c091931009e44e8bed0676068a00fc1d9003e32ec04e81d5004e34ac085826900861cdc57a401f8212342c07b8d25024607640eb81db002232646158cef041a0a6c00f809901e9048e0138d2b00e200340218c9901ee34941d1816f0d6d03de07b80112302010c1d186b701ee00448c0804301a603840eb81d50e9248ec66c8165060e206a07bc1091a1607646158c9919de083407b410d852a2922084cc9919de042410381d903ae0ac41658d2505360432084c1d9024502760138d2b0926124465d8d4f013a118410581091931027664c81d9004e34ac68581cf185633bc10681db003e1c1439484911a9e124c65d809d0e1d073e67780271a5612446a7849319760e8c0ec81d70022326404e80f50e521adc021817980e20032084c10919dd049620583f6821307640eb809d03e2493407a409d852a0a6c2c38d2481331c04392402783b2075404e8cbb024a0f441f083df1a6e30ac01387030e0a1c1c8f28735100e042c0848489092a0ac46a780991a16084419c864c813307640ed81d5079e081c1048411047a050404c8c7b01523c8c4b94125813a32ec0ec81db03aa04946158179079a0f2c244841102161ccc39791e50dfe007c1058207040a274c11e8141013225cc0548c7a82f3342c04e8cbb024a30ac0ec81db03aa33bc106801f0e0a1cd4586412599de326469b81d9024a342c10780f6824b034c0ec82070247082c07bc1991a91027604e80e11932349409183e1077e)) (q (ReplayFast.packedGroup 6 0x122407d412588fa0e8c0c840fb814601d414e804d00e2002c26b8cdd091e13cc07d81251d0503ee005855281473cc403a804d04fe01c407d901b01ce3db4051837081f701d436c87890e620adc07d8bb10166082c106810f0dea38640738dd6821f03fc098810f09120f3491083df029103ee03a804d1eae028e36c87870fda465c3c6872b056e0a7423e80fb182a123c63a8c1101fa18b411684030a7629aa03ad0e300760134038800b041e01d409683a301461dbc2818f9d0b7e060c06f82d91fd1028e09683a300e2002c5ec8f7317be459c051860e8307002c16c9038825b04b43b78f7f01ce3cfa096c39b01be039c7ee407580ea2f0c3b78f5c80eb11740a8827f00ea03aa090c41104b501d61d1820f009a01c403a812105620ae40968f73225e140c2df85c12252478c898412d809a083c03a827f05560e8c91083cd04460f441d38791025a0a6c2818aa7165a1d942e48e38825b002c16c8f8e824302cc7ae407588ba0e8c0388009001601d415c886101663e4c7b981970972129c11884090c91028e16c864e80eb12241d1807100ea0df47b9912f0a062a9c2df85c10ed61da4894913123721e2c360846710160a0a03ac3a3001612ec7c885030b7e0b648ad404da1d6013486f803b01aa083c1ad82b1057201d47ac407b8dae119203ac29d08fa2a9c3b587692372200426b8d930c5613e4796404d80ea00ec03d829d009a44cc07380e3205e3f7c64b807f80920d9a026c04d00f501d61d1803b00ea01ee8a6913f01c63e243b78fe480eb0e8c038800b053a013488d913301ce038c58a82d91b920aa42118367205e3f7c8a58411039608fc29a404d81aa1b8a01dc07100f601348648dc900fe09fc02685b70576002c1548411039e108c2828a95047a1f4c40f803b079a0e9c1ef83f704620dbc285851301d604b403a9143227a26fc8a04075874615548a991570712456201dc505039e108c17b82bb060609fc2db82ab00e200241e380750216102c2048325191a01dc11891a30992127c25380a309ca1a9407582fb007628ac69a85591382060c18382830f0e465c55383d5176a2edc5308a050b62179203fcf59009b181c02680711ea6013415d827f05560c0c03f85bf1eae18340e4407f857601347ad40758012002c1dc83cd238a11ac52d8486809b09fc15580090536013403a834701c6037c0968197152a141440f823d00fe0e9c1e583cd082232341f4856f094e048471582310a96153434382ad0666400a03fc2bb060609fc155846f07560a6c54a88310fa60c0c306807f03e614e48cb84c10ba624643e6407f8012002c115822f00fe3a6c2ab8e8e8a7300240f9802d17121da435682b10f16151c103867f05060ee418383e11b1a0e0c11444c1853616fc29c446f853616fc13f82ab09820eac2378539924a3c6a237c5bf04fe0aac2e989191e350eae14d85bf03910d1e15d8075060601342df829b04fe0aac237834707be0f840a4827f05560a6c15d830307560e9c29c8dda8ab32eec53380ef141514e6490891d123222542e980ef124a1304456446f80ea09fc00483cb079a15bc23780eb093e11ac1dc8449081208c2237c07505760c0c02685bf053609fc15583479e36039c1d18921064f18348694303975e06a66ce83ca80eb01342df80710352039c03a8271874643120d4c04d0b7e0a6c15d827f055614141818d6b03520c9c138861a864f038c14d85bf00e23c6c1d189210c1a443a181c071048a1f8430d81c883530a6c54a8831009a06a413f82ab00e23b9c7dc8347034e1aac18141c992423c6a0d4c0031bcd013615d8071219637240e4829b057609fc1558009035203fc7778049008a01340cb846f01d6186454a87d31062155c1938e9c88df00248148e93064f0aa421182f7064d013600480e71cb6102c0d081cf08460bdc02683b90a1611bc1ef85a083530a6c0d48f1d0a723c5c75f8f0d025a2a5423e8b051e3d06a60248ea3035215547f480df2071155e23e8d930c5a12241e683a70756203a29cc45d1c91072614d82bb04fe0aac03885391c0a0e8c2ab91131e06039c071901f0392069c7e8455787460aec29c850504fe0aac2ab8eef21ae0aa42088423047a0a6c07392530a6a401a2abc3a31c9115560058cdd1b2613cc244855387ee153e1d383cc8a7301c46e490ca8a6b153c2f8452f8816374a193c40b064e0f7c1dc436780e2446c6e48f148607230c70242bb80160b64297829b04fe0aac03890c7219a2a543e98831068e0c0c7dc82bb1ffe039c862847d1b2636fc315848913ba433a181c071219a431c0718a79218a20e486742bb84fe0aac297829b00e22a5441883471f720d9c10580b305620aec86786c1150a0c0c660436780e23ee40a88c19040e3b9c1588049034e0d9c522434780e24334864829b04fe002400590d10d2618b423e90c501ce3ffc156830d06a22ecc73686850d4e1a942a5834700fd14be03885331ea501ee7a6827f055614e484c909d212e3764154829b1bb2154c6ce8555039e108c17b909b177616fc3e6847d232e14d423f909f212a14bc03d45558c1a426a2a9c3a305523674490860d215e039c0718dc908463fec7da81cb1dc2153e0d388c28a7314cc6ec453788fa33742798cab0c5a429c348869315e642a229ace2d0576392a299c00b05b114be258922089b7) (ReplayFast.packedGroup 6 0xc72035c4e506e900f62ce83e500224a7c01e803b00d608120cbc9cb0951064610e820482b70b3409041599bc23b543068e6101ae02dc441884c824b195446e863a824319fc01d83c31b620a3a087c6c123c603ae17f864a819310543a6409b8e860a3c161821e81330a4c346829106860bcc10f4075885608c201dc03b01320b6c144807521062b4c7d580e301c241e4832847d053e37240ad8ed680eb01d4064809b013200ec83480e11f59032614482a90822372404c803b00ea17441d182db02b203ac0708faf1d72032412d810e81d70a2415484111b92026401d80750ba20e8c16d815920d604947684075807601d4829803b013232c203ac28901360b6c04c8159007601d42df908b0c8a0ef4075807b88fa056a03ac2db007601d414f905a80eb0b6c0ac803b00f60e8c144809b02b200ec84580752092372415481211db501ee1d1868b0f160a0c1838801236211f465582570c5a01ec349908e821f026401d8f9b207d026601d810f01323d0a087c09b02b216fc0c8409b8a660a2204cc03b0132043c0728ff701d23fc41d18ff30512026c0ac800b05b237241548ff51d821044064825b1dc50496064825b207d026604c810f813600ec827410787be29c204cc03b155e00ec82d828900160b646e4800908ba065c154842305ee03fc0a88125074611f41db82890606056401d80eb1dae183404c8b090f061cd40838103021e286a064c0c902b10a2601d8da484af0e8c14f847d1c5a265c6c941c9823e051a04dc0710076414429983030136064412b81c905120b6e01d8f4285130564306827f053e0aac490807484af00ec82a40d5840e0824105823d01a9072601d905a8333125412b41918076416204dc3030076026c0c890471e96422c8408ff5056e3224073878920fa459c6099179091248846f2419182b200ec2df8dc9039e0aa4211819108220bdc0cc8d85056e38c43ba8f4721061e2c644419984fe056401d90491fd6410c073860d05563d04820829f08fa2eea0c8c03b1db63b0476680e7056e3a8476a83a31c59026e01d809b00922582075c03b0321026e04d81a701d506466e48ed88137026c075c03b12c1026e0a8803b060609fc07f81590106049415580eb0322026c8248f4120860a7c703409b9b0a08fc3bb809b0b25064613f82ab01fe3d2c82383bd056e230c56b80bd05ba267425882e282b70e8c5fc41598076415a026c40b15c900ee026807100763d4a03fc429046100ee026803b00e23e640268071219a013401d807100fe431407490b480ff07240cc82a301fe064403f8151009a01c422e815b01d6082c0ac820705620b0c16682890cc6130c16d912b0caa12545df42db874603fc60c90cf1dce0dfc42e415982b6083c07f815108ba03ac23e83a30546013403890a505ca1cb4408919f02b20b6a172c7d3106214da0e4c04d1ba1066602680712192064403f804d00e206640e480e905ca0b6c0ac80490a0e4312172c0e9054601fc026807104e202ca16dce6509ee3a020e4c04d007638320ccc04d007601c485a807f009a01c407490c50b7e0a8c0268071074611f40ad87630d3e21a4105822f1022081c0ac82cd1d150646038804d218d01fe026803b1b95013601d819901ca013403f8eaf1b8a29bc8018191145a375203fc04d033203a401d8a08809b01340cc80e901ca0384005807f21a63d547dd90d905460b646e482a90606435c0928ee90822183402481a7119637c42d18ae1212a08f4144820880ff37240e4804d0b7e01fc1d182db0a2e3bc216dc3a30322056c1db8db9042a3baa0e4c07f0746002c16c8dc91dde43848788049054606445518dfc80ff002c03f82d91eb501fe1d1804d144e372475280490f2901367ac804d00fe43ac0c88dfa80ff066407490d4809b066407490d521d60e8c0cc804d01c20a8c23e81c900fe13347ef41c98332013410a815a809b03a4072803b009a40bc56c8a2d204d06460c89220833306640e442bb88160ee20e4c1c900763abc6e28ffd1be6039c91090b7032312240c84199839200ec75790b91b8a29bc7fe82150266039c0cc90b6845b08b415d8b8f0c4e2e7a15dc6250c462e42116cb6916ce18845af41c9839200ec6e48ee4839300ec7a8803b2176072415182ab0106054401d800b05b2073c154842305ee0c0c85c90bd0c1a2eec23e90b701c63edc092836a839300ec85f419188fa0a8c6c981830f92082c3918a590de9060e6048c1d1b2505262df85c122a104b61ef8d20824b2eac0e58577079d047e1808d8e81f716fc08f40d58f9630343c8404da0660394886403b809a07d401d40a384123214236838505b501d62df87cd017a1fac1588209040e08f41058e290f950136038804d1ea60134051803b041e01d406a829d00e22a9c3b591b91f723e2c07184d721890136051803b009a002c16c8dc90552104407d8f5b0bf208fc75240fb80160b6418180a30076083c03a80d5053a013413f8aa70556465c07d860d12421f3207dc76b23720a7472484d71d9102ce02384ce814700ec03a807101f61b6415b87890e62028c059820b218e0b9c08786f4814701d407d86d90f12459c15b8071014612240928d851eda01d414e800b05b248841728ab0814701d407d86d90f121cc415b80a30222069c092c07119d23db207dcf571c9a01d402681251b26))) (q (q (ReplayFast.packedGroup 6 0x240c47f83b90c42115c89283c78ba623ea0b7c40f0956127c13e841d078e05bc0468036881f34a4255849f04fa103a20bc1cf081f02341f843e786fa0f9a201c1871a6a0fca1f3c3a304e200cc86a90d707ce10747b28235064f414c1d5832711f50f9e1d182710066435c86a823520a60eac47883a5006223ea1d2c0190bce17ac4828f8111c90e2e8a086b122850df601d834980264982018c27b006246ba15dc5eb122907868cb929a837f0a8c2f041a7834e257c49e85b311c1069e0d388d90b5e237a0d3c5b50b6224ea030c8fb11fe16c446a401981820e8c0198061003212ac258851d23460de48ae401980c203041d18033039e186415a8a4f034e00640df82310aa2159c2b7857307aa078425c85b883c31b4c1d183a107c210f41d281e10692254444189591292232c26a81db0a5210ec04587e90f8a106200cc0c100c2293c0d381cf056a0e8c01984e109be139401d837d0032004c15d40198c320e8c06b81e1069224ec45088830032388432a8e1e83c30e8c89b8f091d1e386405b81e086fb004421f434986c20d243068655227d0d268a286552269069e060806106920e8c01981cf0c32257c1be82310ade15c42b984b91772252c4b688cf0bce3c347ed81a720510df61d180c10066073c03083490c32257c27084df09ca129c01d81cd114a0df41d18fdb001a3df400881331c390df61d1837d1fae0e8c0068f79002204cc70c437d8c1a3f640068f7b002204cc70d42b5896e0ad21b0d141228e183489c4349839e138c11884b722d1078643e86250c4221e48c8888680c303042ca81bf03c214442c583a300660df4343868d07ce0de425d836106920e642a4854500aa08d4030838b1dd107de0fb8b3e87173eec0d3900080c30e8c1c588c7115222f40308e9086931024060851106910df606085110a96151c1a4c64907e20f1c0e640c1818209c42868485034b00ec23b40c18182468c28e827082330f8c11840c187460e842d484890d5e15c40608119222210bc88a9117097a4824271906f221e1954940893d106e20cc3fe919706920ee41fd840b034a3a021a4c3a10746004c740848f1ed5046601d80c10a3a0b7c06281b1030a015426f8d8902320e8411a87f111ee055c8118661203623fc32a902082af05840ab88eb24ba22aa08cc3a1046a1fc445e40c18c8e00ec1a48295051e0e8408c84b508be06c40c280c1046a1fc445e837d1f923bdc0d3900e82330e8c1d0811921f90d2620183a307423dac201803b0c8e0e8425a845f018a06c406082350fe223a447388bd0692223c0808f28880700ec1d183a1218a117c06281b11ffe121473682350fe206742014407805a1ab21f3c03307cd100e0c688aa84fb102413e4401826621c202dc40100b6017447744019162017c45543e789620de2138c3a104e10f562b3856f07e10f0e496887b00ba22ba04ac05301290ef602b823087370ab40c688ae83c346d429f81e086ff1254151847d12a6364a1a0c407082a49ea11cc0e1038201445f6817f05160d0411c42d9806611741bf842505b20e6c2798a4109122db402189ba85b3015416c439b884a29041e5839b07e10ede774881120010cde1498337051d0eae1178e6e85e3435412ec5c121b903d62b582e880b31b746058370806700cc02c408d8a2a12ca02cc42501ea0fc41bf8a410ace0bc42cb808d04ba10941f88a410ace0f2c1bf8d5900b21b1c30283850c3d02360468fba81eb2904212839b079502360468033806603d416c434b86963562046c425011a0f2c520839b854215c4174434b80b21b1c302838523f1023686a842507e20dfc1fa8a410ace0bc42a0853d0a86165c07f908d00aa0d2c56e804f0902356406b86411bee3ba411a808d034e40b472b902b0a5602dc34989b0811b0e6c046899915fa28cc5818b0100b6188474a439b958a2b2c56689930c4202dc74a408d8bae1764583899f163202346a98ad4871722f446885d9118d0e2602280491c750dfe21283cb148213840e783a71ab20fc436183e686e308442dd43699c6a1004767413f827e471c47c431980161272148c563082d03ee074818481970c648c282e106d2317a061c03b01f6032c061847681f700ec62540cb94b6139c11840ad80920c1201cce7300760b6c09082b105920b0c1668039040a064473c8e711cee198c07d86930caa17040658291060e0cf44b58125015a1abc5cd40cb8caa0a541a1920d12d6032a07dc2cd1cf200ec72e8e7b0e860d0c10582b1062a1a243578e771ce238f432a8c090c7620d43b2403982420b0c16d8038815b00ec73c8e471cea223405685ec8073080401d801100720032056c4f30912125423c8e6e813f1ac407d40778ade02b201cc039000e2bb45d3859d013e01da1b5cb3903e10d9e14a82b114e5031e01d80c686b711fc1a3cbe119690cae1588120864b0854195431d86021a1a01fc39302bd00e6003803f0072027c1378760860303a410b83430e850a360048007063620b46e98523051a061a10dc49103aa46e491b41958436065217fca511aba0f3a0bad10101ce0b840ba818685ef124423e819e846f069c11b42e589222bd2088c1a70926044216ec00f24c103e607c8d1c85b70b2c090410f8b0e0b3c08742a98026103c1dc4289845e39d2141c497051d095e275834923e62bb41c1838b051e) (ReplayFast.packedGroup 6 0x22411e820501220e8c12c40a79dbe36f41088f08811300bc1e6805b1d5a00d41ef8279047a0df41e7922101220e8c62b82f5070a09cc01d83af001a48ec053813701da34bc07988fb06d203cc4418089119506a60179221044503ce07980910bc6016c1d08d9d035208b41fa41a984f602442f181a884f702442f18bae84b3425411f8ee8845b014c12c8ee681e708f410280910bc609ec30d4091845a0bbc048823d04e203be02d805705d6004c57d819d000e0a0406083a10d4a1fc411a88f3120622ac079815901de239c44782ab09ca1a5a175c057077200ec23b84750a2a1384127823108ae1812048c3a307420bac048805b07460e841819115226243fc57d8483090a40841408f73061a013c744819d07350c0e048805b074209c457d8483090a0a04352804f033a05841568937115e05641158693203a0634742409187460e8404882eb81824312048c3a105d6024486642eb87423d4a048c3a101220bac34990c885d70e84868409187460e84862805b15ca2bec2418485239e0a0435282eb11a2013c20f819d129a024413642ef845a119202bc50b00ad030602d80c116f6002c3cf42eb890a023411883f707aa002c23c42bb89062c9a140c3f507ee107c046422d845a016c083c10704f3073c20b808d08460ef209bc137025d09de02f8e6e845b0e8c01990d6837f00ec23a406f850211c2015c27908aa01bc01580dc8367461419b91ea835b1ac41c5819b8c1a44ea076c3a31fae3c2470c8e8f037e3de205cc4830119016e02d80b9079e03b20aecf0d1e261ac478841599ede3ddc3498f7281e703cc3138f7281db016c05c82710f4e1024205819d02b20bac0768757055a1a9411a815c82c3066c85a415d874223dc45588eb12060574339902481db02e402d827105d61e9c202808d09061a5c204840b033a056454e8161074208d415580ed1ea505861d084f1046a0aac11683bf11cd05661d0840b0fe102e620583eb036610ac2bb85750852162c0ac83e900b60e8c1d0803b0286067413b82bb1d023bfc7b59019031a22a445a8161115e46840c688a9116a058445788bb07460e8488c86b1017206b215dc05b07d200ec23c4277833a0e8c1d091131d0e3dc480f879f031a1a9421d88b8835b06341d188a9117622d445c81ad0a0109b61d08f071e0238dc7638f05031a1a4c45c41b382b20e8c1d0805b07d209f40d990c484573a340c69024837f02dc20041598846016c15083cc8007104400183a31b3a05647848e8f226a42ac70c9079047e02dc106898482b3088c06b822b0746035c11181591c363c2c85681bf1d2108ae1d18e1d215e3a4c78681bf816e0844439415980060e8c0ac860d17e6237a0d9c483007611ca02dc40500b50696205805501ce050a0cdcd811ffd055e1d082350fe208b4030911e80b70e9c1d8805a81730cf4354406b874208d43f888f7117a240c48281570cda409202dc0b907f600bc00c840b0812066c0b781a50a3e023403584e3033a016c1d087f1074223c446a88f311da23fc44788ab086e0bbc2da801d01de06ca0cdc40b01720fec01783a30742066c13e83750aa208d41e58d731ade41bc88787f111e2235447b88f311da0854294843709a645cc1eb419b805e0e8c1d084e3079644440df906e817300bc1d183a10ade066c13e84e3017241bc0198303034e41e205cc56f04fa138c05c84e50812102c1fd802f00320e8c0df8033056a129c37a83031e72069c89d8e19226a44e47eb86b11ef204cc45341bf87460e842d48e81221e08bc0d3860b04ee177c47685b511fd02e601783a3074244440198303034e44ca02dc3a10b5208ac13b81a72242446c7b6911f20e21a4c0df402f87ce00bc2b780b902ca016c0cdc3e90349016e1f3802f0ade02e40b2805b09c2093c046805682cb137c0b2405b817200bc2b783e702de00641d0803b077200dc94f81730026147c2858c2322d2067454e82350fe2240c479887511fe188402d8e88817300bc1f3816f0b2e108420f844b089e112422680b9006e0aa494f851f020306741d082350fe221d41c388fa817302e41f38469073102e6017856f07ce05bc00c83a1009e014c02a83ef07d6066c02b824f0d4a00dc11a87f109be240c47788750462067402d844d078e3a12017c3e7005e138426f81a50172001c1f683b8817300641f3802f0b3a163426f81a5153a0684250816f07420fd41a58f65046a1fc448188f111f60e9421d402f87ce103c13e84af0ae615c42a8840506ea10240b7801907421a94217860b07b200bc232846b04da020c236894f11a6229c21c82bb08320cc43e3892b0a12040405c446d874217a42f3846d121a232444c8fd506620404493446b92de179c4a644658742432a136c01907ce05bc207840506ea09f4256857108121a94217860b07b209b221dc46b225909b61d08b2f08761194235846d129e256c15d867304da09541af893888db19b42f3894688d7448c349912888cb0e844b7894d12d6179c89591290caa447221dd127225a1834890442f8032103c20486a507ce09f42b8840506ea05bc2178c4907b110be1d08f6512b2258c4b3866d21a10e1e1d0805b070e3a143068e828577179c15d4425874208d43f888f110ea23ec1d28386881f0f9c0b78019074206841f883f5153a2cbc11a87f108d2023400388ef11e6)) (q (ReplayFast.packedGroup 6 0x1a7c06b876d05622c5c23f40f398f24762077c49107a631e465a40ed80062a0c21940d780061b9a060c0031e3502f6001820d0a0502e600180bc8163000c53491a8814f104402c40a5802214642888095253e00ec1f6800c812b0f9408c408d8d822e9427481e881130424147407d89060e548d140798892078a035cf4921a1017e001885880b7484c3e740579d6e3fb201bc5750d8900ce369829d0532196a017c29b1e6900b61e991c10db9007685d8f272009006600187f4802f0d7c1284003806e0e841d190c506fa000c21383cb07ba000c2138053002e02bc1d18033006e496c02b40178006109c1e583a3006600dc22c837d0c32015a001c05b0006005c01783ce802f006400b83a3006600dc016820704a621dc46b837d0039000e00c8017074600cc02f8003041219fc030c2290706495202fc017040e000e00c81cf074600cc01b837d00050066910802f00b606e200bc37d006a00641d18037002e073c01983a31c463c4c74c80b72286452401680d710ee496c0cd8882806b004424083e1244200ec20e811d087d005e01a8019074600cc01b8061039e0df417f80d7002e080403c925b00be0be4035405f8746017c441888910e60d843589135042a41f203cc20105fe0e8c1e683cf07be2f048c7806b00be21fc4428883111221cc2d88631227101ae1d1806b1c32238c4b385b112d9017e1d18079016e3c240ae805f1da901e61d18e971d263a3c73086b100bf0854471401780c2073c1be80d7006a006417f83a3006600dc0168c85002e245443b83cd121e057403580b70cce3a5c3188912803b029c02f80b71cce08447474017806a00641d18033006e00b4017837d14a2274c46b8915112601ac00b801d10ee10f4484406b9c3a1ac47104035806a01861d1803304a6016c01688770352235c0dc83a3006e017c00d80171212224c1ef80b080bf37b470c820f1bc1016e1be83a3006600dc0bd8056806b0e8c01982d300b600d43938204806b00bc01a83cc80b704b41be82c705ae0b4c3178019074600cc01b802d00b6017c030802f06620f3491083cf254a242c4878877029a108c65c81db0882224c0e88231122a134445f85270aba040c367849a80c3016c1d1820511b621cc12a826b04ee235202fc12d06fa0b1c16b82d3074600cc01b820b040a06e403e825523da0e74135806b0cd201e4105805b07460184452894300be221203cc20b00b60e8c32985b100c2220c49f88a100bf017c6da406b8746434a02ec4bb025d006600c83cf074600cc01b837d1b3a015e11a83a321ae0c9c86a403780b6041c02d8afb006e0174060802d00b60e8402b803b07e214540d082350fe223cc47288ef11e214c421a806b0bc62b9492983f5117a001c14883b90d4a1f0c3dd847507fe13840448457046101ae01b81a1006e017402d83f10a2a015c060802d074208d43f888e511e22a7c48283f5000e0ee43528baf120623ec2f3843a806f0174060805b0742015c01b83ef00d6030c04a80131eee067411a87f1045622aa035c05b00d6017402b8037011a0aec1f780c10d4a03bc0528bc10282128c03c8697033a03b2052c05b00d6017402b8037011a0aec26483ef0a2a030435283a10bc62b9407781cb1d4e2f040a08079033a08d43f882ed117a022448288fb10ea15940fc403788e2093c01b40958182016c02e803b00d6022c0dd80570d4a00b41d08515011a0fbc21884c90186004c0ce82350fe2239447788ab120624145e080a50da210ec359808906e621d2045c1730a2a11da035c05d083e1084227844b089a165c02d929f0552040202ec0c100b60e8424286a500d6147c05c808b07de11342278079033a08d43f8808911de22ac43a805d1d0901e600980788117016c03580b9012a022a076c05b07420584156892d126e0f0c49885d31d0902460278078811701ac05c851f0a2a1214060805b0742022c0098a3904760584079408b8d4a00b41d0819d046a1fc447288f11206494c0ac88bd04da022c43a845b01124322035c05b07e2117c060805b0906121403f807501da02443ab856f02ae059422786a5239e2c4c366806a82af0d8c36440ed81da1214241807500b601fc06080f3805a0e8415583ad122e241c1af807d063d03b6242848300ea016c03f80c107420c1c0488afb02c10246242802d07420b848c2875705e6047434d802f0ade0594127844d089e069c02082af1c2601f4263407f87e2107c03f408980b608b404485d50bb224fa044c05b128a175c4b1402d811200b41d090c8805b03b404480f30122178c02d802d02ae015c1dc803b08ea11dc12784e107aa0f0404681a107c60254212415781da016c0168089018203cc1d084850d4a055c12c83ad0476085a0abc0ed00b600b415581570477013c22f823b017201e422783f48477120c242838f0ead055e04480ed0182121435280f3074208ec0ab40c38772112c061402d811203b4060802d090a1a9400980f30742085e11a81578fe208b2016c02d0026022407680f300b60e8402b8259075a03b453986970d3600bc04480c100b6015c35280f302ad00b614a801301da022407983a1055608ec3f8822d005a085a11dc33f055e0e4c11d425980b6246449085d30bae101c4924075884201d2116c05b12060f1c477422380762d22076c2710113016c8da805b020e) (q (ReplayFast.packedGroup 6 0x3e00081b1021a013c0a88fbb0026102c0d08591001e0c2c32480db012107f67748be521ad003e027800f05ba4604663410d8002088c22e8001009e0544009840b034216441858649012200cc06dcabf210a036a019c04f0745007e23187d307a2246a000c001003e00cc029804b1cdd00ce03c8001003e00cc0298e6b1ce2083c6508e79021a38f206bc2b70b7e035a086c2f31ce604ec080c5bf1ce900ce00f80790002014c7388e73006639e409d8e750b7e00ec13181011b6500ce10782e5046e1db43788e4703e204345f5401f8002007c019804700a607f4166876b063907f67aa804b80760b7a019c0fb21a6083c166876b2536435200fc0010612011c03c81e70e02014c3c282e51122201c3bb876b00960b9c38b81fd063a0d4c00f8f511eae37041598032863b0c7410782ff253642ea18ed0b921be0a6c193430980f20c24000413b95ca10b409d4309808e22443b5804b05ce4a6c18490de84b3124c51a8bde846f0b9437892268003000411b83c31dca3bac17f8ea483ef1dac0fb820f05ea4a6c2db423780020f0c11b8e6b1ce20bfc71e4237858e1dac11b820f253616dc0f84237a172438c11b90de800300041e18e351dd60c7477480e904b2031218ec20f11221dac94d8eec80030f0c0008e71041e38f41c18e76861300ec1d74015882a096a000c079002a0002065c51d01960c743cf80c51046137c1db400187860b1c3b581f7041e4a6c00090d483ef437c871815d891e3d5a00ac3c303ce005401d815d021e020410790df1f7a02cc2498b3904f5057618483c6802b079c38087850fa61ec4448883d0ed6007c335801505ce093c94d81f709223d3c0ae923523b2134c29484fb0826333486f865521d507de8728e01016e0f4c01140158f0a1f4c3d88891107a1dac00f866b002a00441ee84911e9e057491a91d908f6134c29484f309f6104c20a83d10772333413c84090da6468c37c87e70d5e17143d9863f045e4a6c0fb83da87bb4394107929b21d90006000836705e90f666dd84331df50f5e85d82771be501f620285450a3a0f5c005807c84b33a94778847b04b10f5e28e879f02ca15c48d143d58c4a33321dec49907790de61078080866316fc076424f8092093a12bc20f066101e61be8078819b0b640e783e10022488401d83cb001a10fc21183ef039a1a7401a84bf0d0e1a3412b8ea906f101e6066807907aa083c52783c305b222443b581ef06120da21eaca4f07860b641e34309841e0c244488e75079249e21e3d0e104e6437a1e1c047009238d207cd19704a501e603c8223078501e603c87f101f20f0c01d83c6878703347d983c3216a431c17f8f52878700ec1e143c784c637d2020d20900810f0e7d990c7075f083c44882f50eee0a540fe82b1051d0d8e14a826a866308bc30685bf0bbd0c2602482908163012405842e38d960e041b18bdc80f3011c736406f80f213140374237853a02ca066c2e3019a43145278ee9009208fc11b804f07460c248d581f90eed0c260248e19041a093e1989276846f08fc86991ab0eee0b1c737405d9cfe0172066c5e30a3a00ec0c2879f05be122402183af019a0c241e082371dd63aec772820f049d08de11f82911f7a08dc87243c180761e7c255851d06120c0422143af80760b7c02181851dce0a4486342e3875e0b6486b8a4f05b21474066803b05c60c242448eef21e63f041dec2bd04f50ebe1d790c5007606c473683bd077f0b343b543bd841e4a6c86443b78762121403f43afa18e0b64870418f841e0f4c1ad8b39031d0e9e53b8b1d210d0e961ac8c08874700ec92043a18c0e03021cec21505e50e6e32a82150b790e6614e80b8868f0d1c6224395853a0bd21c9c29d071f07e453f438b870e3cd2044c2cb011221921c3c29b01810e160e5876d03761e2c8048a8f1ff90e0e15182f486eb0a8c13541fb853609aa040d16722e21b040fe81fb056208f48f180810c110dc6021801884c31fcc0cd4033841e0f4c23f802506e216f426e826100650dce25483598eda072a19fc30715350cf680b86391e6d0cc60ac8776864f08bc135413f852a161a001c003027d0c0e00183b681f3000c07c409f8006027a17fc00309b50be6001852c85eb000c52e41258006049212dc00304b50bce001850281ab000c06a40b3800602ca177c00315450bb600188f88247000c09142eb8006289a0f2c00303c90b4e0018a44859f000c4fb42cd80062312000c00300010b1e001889682d7000c0b542bf80062a32157c00316a50aa6001888c8523000c6f8427b8006217213cc0030b8d09de0018d1284e7000c4264271800620aa136c003102109ae001880484b3000c1ac425580061f5a08bc003022d094e00187cc849f000c5bc422d80061e4a115c0030f21044e0018112842f000c3754201800617b20fcc0030f2907a600192a683cf000c37041e380061b7a0edc0030dc9072e001869e8377000c34541b98006195a0d4c0030c85069e00185ac8337000c3074005800600120bdc003057d05ce00187e482c3000c8d240eb8b0e0b3c07590f482bb12444dd410980061a7c3b6820d06d604220acc00303cd055e0018828829b0cdc1918383055d0506279814082330464804414189121d5a08ec20f01ad04667fe84d92005042610680d6820f0f4c37e4103859a0a0a080c003041a) (ReplayFast.packedGroup 6 0x2d2473c401f8a420c6c180868c80371954192400b85462f5a000c01b001e006c034803b0016006c0008fcf05bd002e0058001046e006c28e81e30e4600ec82d84771cba3d0c23d87f88017006c000851d0096002c23b8e5d1d9e413c23d8483090a01f417c807f0e52036a00dc0010036414a000c0011ba6102c00f80011772148c6e98065003600fc737840921aa009c1178fbb056e3ea4869403f803e006c0008bb91ba6148c01f8065216d000600f800100d300ec0c240018002006c800401f803e003c00d8001003e14bc800401f8036007c2918bb91ba601947748e6f008a4354117827121a5007e0008ec30002006c00f90011ca209fc03480451f2a0adc30382d280d314740718479096a0464805401f8002006c7289001003e01a402180451c5e0b7a034c01b20023ff428e87572202122403e89110699019607382a6803f000400d9001005a3ffc7fe85e30781006e00f852f0035017615280731139006e00d8fed0036007c205830b09e6401480481931e6900b67ff82d9200d007e032801f005a01745dc8dd30722148c20890590812415c01385bf04423e8a032c02d1cba006c0168fcf003e01747678045177210442d584931f4607f482a83111bb9007e016801f005a017412d8bb880bb006c7f6802d805a01742918dd30812009c0328bb908220e440348e731cea391c2df822080d3019402e8dd308120fec016803f0a460e44029802700d208bc040808504b20adc60a8f56810b3f0410b8fbc810342e412b90bc80d342ec86f82591f7d01960168a4f00ba374c3f883fb0722432c8648217218d017600d806500ba00b401d8263149e014c79a8ffd1baa0a6c1068ccb056e3e5480181bd001a11fc5be876480cb00b402e801b1ca201c41318dd500ca3e54249818f200501966ea820d149e014c8c0900508661d940de8b7c80bb00b452780be807f0a344d0402d807e01740328bb90822009402a8e6b1c6a01a4738820f04b2391c0fe8db307a600b458d808522ca1ea2034ce73177210442d58273092239d408a8e7880cb006c728805d807e019402e8bb900aa1044034804506d23bac7d48135056e36e40fe8eba80d309fc0ac81f680cb00fc00d8065004a3f9c034402580aa039401240699772104402a852302b216ac3b5849314de01a46e983fb00aa07f401283d707b101a60408fb680cb006c76180450a5609c4801405d80363b0c163876b200a4a6c1079002807f006c01f805d00aa019473682d9007646f40fa8e471ce639d406b8db280cb374c1fd8bb900aa148c0bd82d9084600ec8de81f50236062c0328eef1b720cc47764065808a076c386806900ca08bc05b8dfa83eb374c0fa8bb882f71fc40bd81fd1f720adc60190cc83fb037c8de417b9dce05ec6fa405d9ca23b0c022805c807f00fc5dc852300aa07f404090b505b20864735424f85c6468a10ccee5217a011414890b883fb374c5dc805501be009485a81f58846033613e82a114c900fe05f82d9003639447618045007d02fe00d8ffe8163129c8db408181ca0c6c04085750d1d0206911831b18da062202ecec31ffe0b6401fd0070522400a012c28d0019006e22e801b04461174012803f0036014c0008e5d008e05640f3821920ba415c17580b0807f1174066801a803f293c828401b80ba0094000801b0026102c0d0830b082213cc767804904aa007a00dc02500ba00047678001046e22443c681e703ea099400d800720aa07f482c86c10102082c1088ddd007e0ac412f828507de0c1c16a403f8d822a14660869d007d006e000823704ca1e140f3866b15ea006c058d05520b2020401d8211237a377200dc1db23ca105412780b1047e118c04b820b05660f4405a801b017e360c6f142658002086482e40bf83b647943c2881f082a093c11f8e2b0b7e118c04b85f3088e006c13280be8433079c31e9054817f08643bd877d10c6208405f85f70bea16fc133405d804a000402e81a104b7104415790551d9e096c82b405d80020abc000805d056e02c4767405d8002054401d805c855f414416c9058846f011c0248e3280bb3b3c8288e5d1f460abc15882b900ba4172046c04704e500960009053011a088c01241b183aa04368dc87af092228c2012c10d011a00ec0008e5d20aa011c13188910f0a078c6ee87770f621bfc10883d322f232d4012823305621224098812b1f45043604680cd949e0432046c0011d9e06c40668001046e418c832801308160684185841120ce13cc8c5801522c641b48348489011a0d5c5d284ed077108de0d880cd0002414c00083bb20aa102c0d0830b0822415c279841b002a2f1c82c810f1f4506c60008ecf019a00048298049000222443bb803b20a2415416c82dd20b2132c6ee40cd8362000482780cd00023b3a066c0cd0786000482a81fd20b23d0c3c287d3000208dc82e810f20b617347d1423785ee416a0fec23f082a224440e8e2b20ad033606681b18002414a066c10d00023b3c1e188910eee0b64000815120aa416426580cd1bb90436000905081b741647a182af1672467a06bc20d01ad0246105876b00f32a9c7aa400f809e012a000c0010446003c0868001009e01e42528f5505fe434a03cc40b16f5003e01d810d000206c42528079001e05643b580911d563c241078c091e1d02461de84a503ce434c0fe837921b5))))) (q (q (q (ReplayFast.packedGroup 6 0x12448749283051246c45b08b9314aa2dcc0dd829b0ce2089202dc04b1692023486b80530382016c57b84f3015e01b2015c053085a09340158ae4815f10448c590f2811b2d24131808d0bc63cf400b87f103961db40f790c7042a37d2046c08d17d202bc5f49259002e03742088221027a3eda054c0a314560924054805081bb014c1da83f4819f3c840d340af802e02ae7aa8387216d0236131801700a6070402d851b09e6178c0fb80cf05620b14168806d00a21044210838d01ba02ac11e8be9011a066c40b85f30bee06b41b0408d834e46e40cd870108ce12242488129026200fc707910b07a6382a036c1f7035e167409b402b815e00ac102405b8312060419d8a5f063d014618f805a802f005c06385e303b9005e2f18017000240f42f181dd149e014482985e302d2048415882db02b63e8c767827b092a4172028c5e3002e05a40128fec802f414c4ce801700a23b3c06d8fec80a307a481e905f002e3b3c1168ddd04b6415200bc0171fda0df472e808d20ad005e0ee8169134201440f4905f207a109c00b8fa303ea4174756806d079507d624a81f480db073c1d48d3b0569005e21380e5002e01b20f4c237133a05a411380e120be3fb47d1815b09fe07a2113c237044e26740b4810304be417c82e8fed1f4613fc0db4237844e26740b480e51d9e213c11b425f8596290c92a8a5f13a20a2a12cc2cb00c2290a128c0e5247505a60b4813f03ba000481e8143839e09941f083cd079615bc0ff81cd006a12fc104836d24a900c60188450827f089c0ee816904720df4085818b027e0062085c055177200ec2918dd306fa108c2a7810b0286033417d80a28473000481e4227949e07720fbc1c105ae122c57b822682d301d40b48173818e41420b4d04f20a605cc82f837d1fda3d0c18684ff0b8607dc0b48e5c83d306dc82e417382e607a211bc16f1cb908b602a81ff802207f601d800c83d30df472e8ecf02ff05fc82b41dd80ea41420d7c25f137905ce01d807502e6144c28d9051084e073c35a83ca82e7012c0289051084e0f2c0b982a107e506ae0719258831708dc3778e4e830f1fdc167417f8b7e05ba09cc045027105160248076824f13fc18681fe80bb0174093412fa202348c3ab412780a6147c0e0814315f5017628f805d15f501de20a85aa8053049c0978145005201dc25e40cf838247c4511406d838224d4350826f04a20c5c1b28238802f0a940e08055126a1a8403680cf002e05fa0b9c84f0355053e16581c1144642cc9164139816e167c0f34075a0b2415c03a8f430272416c205804f0b7e05cc0c3814f20a5061e51f8638829f2dec0d7905e82733d0c82b8075030e416a091c30d024504de0e0814f026e04e421584bc8273070409c81ab1136049a0c3ce5d0b7e05cc14f822d060e1ca48d8818703ba414a0c3c47d0c72173407e919f09e63b4c0c58fed1f9e061a0eec29f1cba06bc82f80f70a3a00ec7f68f3308ed06be186845f1fd901d603a904e82eb12440d7414d80aa07f209ac47d1641035e06b829280eb416409a8075027f16fc82b413584fe0eec00a40eba0be3fb416682ce8187105491a4075818601d4829849120b23d0c82b809d027d030e82e8071020501d6032807503b2026c82f4075a0ae07647f680e900e90266027809880eb416482a905d0c1a1ac40d488530bde10547678b4904b1019607480550a3e01d404c828722021d5c0ba806502960c4c0d183f30ade046a00ad03d002a000402cd05f0b82415a00ac01500b2178c1574059802a030c075906500b240fa053c3d3014d016601d81cb0de209a43f581351da210b41318ddf07a6016209ac1a7058e0d2472f40eb826a030c7a081bb10aa069c8dc80eb029a412a075d049208a17347d0810f209a1a4c075414d834e46e495f9048826b04d4061413f834e46e495f810d00a63b6a091c4ff024503ae0ee833f01d504d60dd8801034e000482f8f43029a46e4086905720ba416c23e85cd0d263e8c09f862c8187030c81f9063034e072c09a8ed1038a013428f8e5f059a3fba09ac13501ce07a209ac7af026a07a67f7804903d1099e15d8280826b147c3d38afb0822052c09a83c48187415481e80c320a63fb407482671bba098c06d8ece84cf0f4c0d381b903961ebc3f586f1014f029c58d40c39182414a00ad05520b2414481e80c3002a099601d826284bf48e435040c39bba0f4c108822b20ad0056767801520ad01d628f91010eae137c02a8485029601d204cc40b0026026406181a084b7084402f42599cba0b340ea407580ea0fca12bc3d3081908fe14d838e81b300441f080c724420f2c2b785b90b3a036211dc3871c79086654a883081b313942ca80d8842f000487741f78e8e06a20acc1590ed631120fac2bd0551078e117903c806f3ce401b83ce83af3ef47e28fc7013e3efa0d2d0c1070e3d7a0c8c0470031063e0228e5082f70114731416f808a0062063c16f018d0536021815880bf08fc2e1805e827b0e1c7924135891211ca08cc5c301b709b40e540618cfe018410340d7829a0a3a065c2c3059201fc10f8343027902fe10f8247032101962c580648177120c1db409b81d2032a04cc0130475021605d80988103147c0d2407f989e026a03ec1d70abd01ce1c38ea480cb03a428791010a92046a025c051237900fe30380b8804f) (ReplayFast.packedGroup 6 0x3600690b5001a01bc773409381f211fa044c29b043204d2037c37d001a39b402287f103f63d4a01acf4902de39b2006c00d1dca032c006c089001a0b64777803506fa2bbc775836900dd00d67758db91dda00d406a4063808a08bc0ac400d8112003416c837d1ce600a40b7400d839e031c0448063002248841f0803b0796003491d843f07de073415684e502fa181c05082ab253a0cca031c06305b20df411d807d8b823a7a031c2d9008a08bc068823f02b202dc13b81f903b609ac0a483fd0ed61e34409870d23ca0a5c14c81ef23b6018c1058213040e0814158823d050a024c1a7815500f9034611782d900c20ac460a8dc08007085400140cd8a3a02ec062406180c20822044c089216a022477280cb85b20df485e8e6b008a09cc85d40c19122077c00c408980760222058c04500923952057c017055d02260448ecf055e0df40bf8e5c8113022477390c7069239b40228f5305360bbc6fa91bd00aa3ffc0c680af218a031415584850fe208d40ce8a4c815f39b40c6829b14fe1cac07e847d2199028e0228e6e814300b4078838481130df403f810b01423b0c0448ea4814301fc085837d01420e241c98f5c8143181c05080a303a60e3a051c12d000e0ed4401836f07ed028603f810b0142010c11f40a180fe0df440184110846028406683f701620dba050c0a3047a022472881391ba902261e1823e80ff0b640a1405380762d2403f90bb1cd601fc7a8800b00a202240218047001a3ff428f805281130224117807f06ea42fa044c07f209d014e029873f08f211dc1d9816508420fca03fc07f00d2002a03fc027020200a41d0406f86b23112028c0510016031c029802700fe14740c28b7b07f24a84071806e80ff01fc85d800b004e01fc01481a923ae430c86090bd0d261ac4230867b08be3ff40b1801880ff009c00580c703ba0a7401380290181014600580c700a6009c04480e300a214745bd83f9254201be215806f0b2a093a028c00b018e009c028807f217d02260058027018e014485f80270016061403fc029070e3d72028c07520e900a65f480ae8017293c005802780760222005c03b004e00a40058051004a40048698b4904c639bc0558df7077e3112013c03b0112009a020cfb906fe3d4a013c00b004e049c01490cb0206433c8648253101a465c2df8053218e1f840208fb9036e13cc5a883f907f610ac2ed869108850106627886514ee0c5414a804108fe37d2013c03b0112009a020c2cb0206065410e821f04060bf4859812b038e028402040278016040c093802900a601fc87990ed0b7e094c09491971f8a29dc0138295202101fe012807f01e6124413180cb008e2d2406e40cb819616fc86f82571bf5032e87082571bf901fe2488053004a040c6278129034e06e43d791b9232e034403f80cb052a0cdc0f8820b0406119c2798b5107f22ff40a940d1848a0e9c7de832f196a03446e64127a0a2040603a80710111002e01d800a805731fc2df8ec88017002c85b800b24b200ac028925900560402091cc1721ad040686b8f55182e0e1a06ec1011ce5002e92c802b00a62d248de80dd02460ed45a883f509e61044093800b0e1204c2005d10d1cfa002c7b441319ea218e485f412787422f6c3038a950f62049c6fd85bf1bf9049e1c78b1b008e0f4c7384123a4b200ac02991bd01ba00a41da8b511ba613cc079838b067903ce80380f18b7e401206ec075027e41ca014c03b005102a61059106811300ac92c406d892a0aa202dc3d3042a03ca028c07520dd00a652780288097005c82c4029a4b200ac01481dd1e7a012c0818f53070e42d2014c04b02064964015807500b6496401580750096040c0148051020602242e18269232e2d24131806d074242e46f983211cd502267b090c317d20e1a036d0bb1ce6401487781231eb1012e014804b218a49640158f3d21a23ffc7a984ff0c724332025d2590056012c7958029169240040c88e6e8097496401580750096014492c802b00ea012c5a4823504c6022426180a8809700a492c802b04c6012c044806c80972fa403a81a517d201d40258253232e037410d90e721863d847048e0281bb400c7fe8f351c123752055c3ab21a9016e79580aa80a302bc02d90bc8097401485d812721dd00a692c802b01ba077479e8051020600a42618b4900963ee486290cf092a08d43f881b910d2465c7a981f303de03c410589fb040e0b0c0a340dda4b200ac09890d700a200a492c802b00ea012c0988fbb02063cac7aa81bb034e072c39a87070eda04cc06e82b1040e082c60490d8826744e45e48e2081bb126406e4131809649640158051005204c40578fc11bfa124c92c802b034e1e0c3d78cb5058104c6028802900db2fa4081805302522fa40dd883b1f8e04c4158806c8263082411e81d68253124c0dd8221236228ba014c10300a6496416581c10052053a06ecf2f0552388a057cec521d102a60e48f5b21e643a46fe8fc109220a2409989fa811b3d641178e3c80db05d47e24051a4b200ac04690cb011a42f4046807521ae014402581f700da13cc7ad829b152a1f4c2338cdd09263fa2036d25900a60ed41fb405b870e3d6a028c08d00ea435c0a880531692012c11a805b098602a451580a303860c7c12280510806087c0b684f3181e36c485e90f300da3dd4941406da1e6)) (q (ReplayFast.packedGroup 6 0x37ec07790ea810f3f1c2e08fbe806b00342498005008a09d403c40058926001457a8055006a26ca031c02505b601b402487ff00c620247e28fbd1b9a042c7e1406da016400c804805b1ba9018e01283bb036a08cc39881bd06560442018c041000600c47798039003243940438e00807343b42df90f2806300c4001808903961db4036803900c501b600680e106920da405481ee80c73af40838db680730dc40944031800600c401481a70f5e030c07c81071bf900c600682db00721244018809d1f7d00e60128037019603cc0218128806f124401ac32b04f500c67f48dcf00b63f82016c03b05ba00e2001c0031dce0b640018ee9001a056c04482db1dde3bac7768ef31d76125406a82b105da3bc2001c063218a01040318031000600b416d800c805b178c006837d005a039402a91bd006a00da016c0b11f724344867802d09fe2b02031c2d90061018687c81831ec100c6018804182b60032018c0310006433c8688f3d0336205c00c90cb0fc2431c86486b10bde023c04f40379c2e3a348908063224d00c6001800d02b600dc018837d0082437486b823521a6435486d80ab0d6218345ce4041801a056c1be802900820b6c0148e4701b23ef47df8269045e39146e6404181fe036403082b10032011473d8e7500da39e2001c00d00060b6416d8cbf218e433c86280412199000e0068003004a400c869815b02420b6c87282b101223ef2010c0970031000e010800d004a000c03fc0db1ffd000e012837d02b6048403f82db0562000c7008e7900c643b2001c09300060bb46fb84951b99024e86c8fc32012024624a827a804331cc010807f17b50086006802501e6012401090c921d24354875815b018243b2010c00d0b7e056c090825921ae3f0487890f305620662006c00d0042413a006c021001a3b3a03dc6c1012611da006c37d001a008403a807b0146038c04880550a3e1e9c57d92a10852052c204927f046102d602c8018814701ec006802100ea024407380550a3e1e9c57d84290102102408d81d10702068a048c091001a00840c587f700b20752048c07b001a008407e807480f70df403d80211fc60084829800d0fee20bc0108f4320be416c09a905680f701ec0108fe280f70084829800d00423d0c03d80751fda416c17b811520b901ee82d829f00f501e673985c11cf5019e0248ffc80570124800402180560084772402b80ce01e4010806701460034048803301fa034401540a38042019c85b8033012e22443b580b681231d9c039c1a70c0603c2015c1a70032180c093402180560084048800d00e603f447a4091804201cc044cfa51ddd0086044802b00ce003400880330042025c07e87f7000a1dac3c68a7d151e072c2db85c121f10226006802b00ce00440108089034e072c12a80f0811303cc0808f96805700ac03380798022003402a81788057019c019802b1d860f0c00687f70ed61e345478ef0807b0f0c761402b80ce00cc05a800d00ce00ac03c80a3029a00f43fb809080f301540a6803d041601e40228e3d1c8e0a6c2498a9515e901e611f87f7011a49e201ec011040e0814123815f023e2bb48f9803c805700ac051802b00ce02d4008923b001a05443fb800503ce1dac3d8871100f202ac10581f301120a6c20a8f18805700ac05a40a1808607fa015c00d00ce00440158045029a39cc72380a11ce900ae91d800500aa054400c8af5092600aa065c0f3003102d600680970fee032a04bc3c3031d022658d83d11b0602d4428809680cf02240338ee481a3430c2e090ba80cf034422f8066816f42fc85d86351cd5019e04490bb016e019c044800d2172430c2e0812b810e006205bc0891be5019e04480d1001a04ac6f990b721762ee46e9811508220fec20590c11cd648d402280b7045e1ea43858066825702240068df302560f4c85c412ba1760d0485e4087834e1ebc383808681f3439406190e0810f08541e980238046021c58d409395e6151c8d1408981a2117c00680d10256024c0448ef111ea0dcc77540898112435400680d10256024c04490d904ba0dcc8694089801a0344095809301f2022487790df1eb208540cb83730cee13f2044c0f9001a034409580930262102c09985c106e602247ab41339ec228fc0c94131801a0a7408180931cf6022471e40f9801a0344875812b012643e48718f5d0b820e72049c5231ba6102420580931de23bb471a8369053a0d4420383070d19024e6e9840b07f6024c86a8e6f21b20eac633829d02e1024e6e9840b07f62ee42088131053a024c739804502720b4c17a823d0562335a049c0551ba60fec2058131053a09dc04980f9022a39e454a82e48127024c73841319cee09dc875412b825637dc6e08dff1bf60224701412d9c0617046fd412b9ba6102c6ff8db91bf636cc14e8103808a0c9a068c0d102063ff2093c0451ca5040e06881031dc9042e1e9839a820703446f98103216e012400686031be6003408590bd01fa430c16790ba8217105418890b8820700340248891100e42e41e9821502b20bbc00c85bb0b9616da068c0d11d860344778829d1dda02cc1be8e348203180c66140f181e21fda07ec071019903e687482771ce9034600680d120120e4c078c37d031d034630180cb8f1a1dac3038a7c8143124c04e406f87a60854115400d801a414400682d90095) (ReplayFast.packedGroup 6 0x6c07d80128037000c0008062800701c4012800100da000c84c90971f623fe42df83d3213601cc00d909504660d142778f9e8037006c28e8030800701f4001406d80da000403d806d025a00a416c805905e202140308079029a021c04085c11e92124c0c190ea81030b648688493030643e203cc02913660204026c049008e23d4026807881030214014808911ea0204019807881132b940e2840901ea1492042c059041e00e2040c2c70ed6016494d82f51eb20a8c875407b805201b403d85c11bf617040278f5920ae43ac73982a308be26cc02382f5041e437a03dd05f1c063d8401b82a3009e01e487780b30206403490f88f480db01b403d807f8052009e013800c80f701b4006806d00f601f607d800a80f701b40138a4f003e2f6a036c0651bd60b64036909280ef42842e0909880db00443ce806c80e71b0c174406d9dba00cc0bd87f70ed6398c84c909d1e9a123c0094065a13616fc84c4063801640f202ec00121a1016e10783a480af083c1b5811c809f102c0278266804300ec01040558b963ad2011c3d30f5e1c1c01140538f0a079c3d8880922ce029a028c2c71d49012e34985c1065a06e2022c03b24b1002673d80472019001e003800905bd010628f81c4807b00ac00c4039a1be17048734037a1f2170487540359d7601247ca402b805600f2018c0c7025d00b606f805c805701240c7401f80a6003200ac0510019002e005800c80273b3c057800d207a000400f9053002a004c20581a10616016420884f3034e2dc43ef4015802a3f8c02c837a802b0eec00a401f82e6003411c8075003e01c4010804301690086010808b0b3a1014140402189060ec4140401f801a40f482e801f08be016402b8160803f031c00ac00d0029006e28e807a801b000c767800d003e056c00d401f8006031c0ee80c7000600340ec905108be0a1c82e8fa301fa01640d387af03761cd40748499003e3fdc7f9832b05d9007e3a6839f08220ac4149833702ce092c191401b8036000c767401b8006414c00d800320b9006e00d801f00060034012805900aa000c0d89050803f0034001801f05b63e8a00fc01b0076000c19a8003001a0a0c158827b1fd9006e16c804b000700d400d8005000600dc75d401b8006117c0018005003e0084002800d000603f447a8ef31d863bc47758499003600646dc8047005900860068003000a0264032803d000a000c006809b16160c1400fc0c71dcd0016006800303b2000c22f801f001a000c14380051f2a01240438018803f0014015800d0006007c24484990d2e1d5c80590fb08f613cc136816b0c0620c418382e1052a43dc3168671034d007e015800d0006001400f900b136607543d7874d08220684010401f809200e2002c00d000600c4006800300560014020801f0a3e1d5c1438fc109120d743d780ce8083003400181d9001a000c8e78005008212243b88fc1000a003400191cf008212243b8809b1f2a04647e34041801a000c015800500820a1c7e04041813603a41ae87a90f5e465c06782cb03660e9a01cc0e904f60ac45399185066e0a5419182f506be335a01ac00d03b2000a002c00d00060764001800d11820034001803509121d5c27980052016026473c81e51ebd00d6015800521e605148054005807200ac07f800d0006031c04d8035093200141aa90e8800b4554002826d206d00e6015849901fe000c006809b008200e402480450132027472d4041818e00d201cc02b001a000c04c84990072061c04e903a8073126401c807d015900e6081836704f500ae001845f001a000c0158031018e3ffc02480c721a23d2400c403181d20332015c02b0062000a01bc287001900c600680c7050e3ee2015c02b001a000c06381d9219d00ae0068003005618bc07f80c7006200d628f8055025e09041f98599010100c60638f3d00fd00ae074809b14f60c6416f40058f620322001c005000600ac0068243006a00dc16d8030806b090c008825101fe00c41788303039500c6008803b02420b0c05f838d062a1d0c1a1808506ee14440528095090e47cc2ce843e80573ba40918011001a09440154003800a000c0068031006a3ba41788df70256434a01bc2f104fe3eec2e781cb05961db41a482070156310201accbf05b63eec6fb90db21a600d486c4031800a3ba40018005006200dc20a90d6806f3cac6fb833921a500d624c801a80633ba4091800d004a00ae0158018800b000c0188035001a056c008800d00660944121800506d200e447a80368073004401d812102f20b0c02180bf06c61d0a002c00d048600441288033012e00e400c800505b6021a01cc03b005a048416d82c3017e1fdc1c683150e861dac042829503e613cc081808d0a5607947df40358062000c006815b06fa003401a801104a2022401bc1a7060a010c1e1810d1d9500d6006815b001a00d4014801104a201ca01ac00d002209441be8097003219ac0088251007203cc06e849113761ffc2d5840d09f613d403b819f107e104c1e482db0242134c01b826b1fd2034c1ea4031800600c402080351b723bcc775805b1de100d601a800d0396069c3d787ff00da009402a8063082248d487283391c01018e1fc83f501ea10141a540619eb217047b04035801a018c01a800d010e0b2c3088207041608a408f8445091201842e090ed21be))) (q (q (ReplayFast.packedGroup 5 0xe41a0880d0fda16d40f5805a801f3d34007817b0101017e0448f4c80af083c02b80011dea018410b84150bf1015e02f80568097426c10780891eb500fe111804b00f64264132803e80f7083c035c089007207847ac404b9cc6083c0448e3c807f01bc6f54005800a01d401c91970446438c86f815d1ce1001687080751dd6438c86f8005212e00047ab90e70546012c01f809c80b30ac403e403784460032016c0c701163d4a008c075006e00440164037806e07f2016c001005e181c0168059041a021a02ccdff1baa1ae402e405781123a9201ac03703fd00be13f802f003e00d201fc48908f606fa01ac0c720a201ec017c03500ae0adc0178173018e0212017c057006a0adc017851f007e023a017c001056e00bc87c805920bd00be00082b7005e01aa047c013038a01d2035c08f20bd00be035802e811f01ac7f6405786fa015c81e4085810a3d4a01ac27f011e007c7d88fa3006a02446e6403588be099401a8018812301e4792408f818e3ee2046c3ad0095022e15c8084800701543b68002807701245ff40038076000a041c03b01ad01ce01d807280c3000439c400581060012017c02f00c101ee063807b1ea501ae186806a811323f401c4087872e00e2042c29b00c102060bb837480ff031c85a405782ee012480981f28007000c02b407d8006047203dc003070d01e600180bc80ef000c076407380060422038c00305e501b6001832880d7000c15f4065800609e2031c0030c71018600180b880bb000c0ab405b80061772022c01100b60114009405b8006072c3b681ed05463d3202cc0030731015600181ca80a7000c229403f800600fa026c00304c2490a01ec003007901268cb8039800606e201bc00306e100c600181a68053000c18740258006003476e80131dd63a9402d8ef08037000c18382e1230a0a54158920d0cde049200cc0030031001e02e90928007000c00d8bdb004a006c001800700020192012c0c70015006e001800700020b640139092800f00a416c806a8007000c01c802900fe01dc0308007009a26cc03680590422117c178803709fa3024279876b038a008c47a400780da01fc03b80530051000e00080070006002c84b40038006001c0054003800242642df909b000e4254001806d213a018c10a80ef213e04ec08781151dba42447fc80490729001e00180010a3a001c07181ab018a003484c85bf0176426a001c0010006006c28e80f700da007c84c9097207a3fe42df83d3042a426c0e28f9f03f201540ac401b80060004036801f00c6426484b8fb1212a42441e9849304ae0d141a3835b008613cc0f1829d07ee102c73440038006) (ReplayFast.packedGroup 4 0x3bb4875800500aa007485d88c1113e401200ec0050002004413f805d08be0072002c015018e424c002801f0052008200fc0c7002a424c00a8011000a425c84f909d00721fac0858deb009e0112008c0130013088c01580091cba01a401380ea8013007c004805300590026013801f00560004111800500122b941fd801100aa1e3c01b822f008e045c80440379cd612346008e768023088c013801f002200b611180c70fe2433401d8f528057415c00f80c72192088c73990eb00d6083402980a11bf5009e0208004803f088c00a903d001b05dc006909c8037019c7724015804e0012008c03900e6014c8cb8043005607fc6ff803f1bf500360248bff1e99001600880c7000a1f8486490cb218e4334006909304a641447a991971521003606390cd219207648678253009a465c006803720a2085401f4011818e001485a90c7005e00e48cb80112126041400a4011818e414472c8f52801f031c867802d20a1001603a8005001e00dc0088039232e006c8748e75091e3d6a00dc01f006e076400680fb00721fb402590ed21de195400d811302820802025c039232e01bc01fc2651b66123c6e04011801a43c4875826500de37fa007c00f213a083c87890eb0c1a01b47788011000642fa007c04b007e015c76e90990c1a017c00790a10d26)) (q (ReplayFast.packedGroup 3 0x2c002837d1ce200c41638eeb00e609946fc40038002002c0018004801b000400580051c7a01dc7ac40098002002c0028e6b1be601dc85d400780a238f2002c37d001900060038005000200444608009010601647ab40098012003c00280110076019480440078012004400390bf00763d42004c007002a117c004801b0031005622f800f000a004403980650a5600cc6ea4007806a004400280071b820a6c1738086800f003c00280070022083400c803100f2008c7ab400f80120092003c00700fe031c00280110006431a003c015018e001c00e827f005e003c59d847b011a4332007c00f0009007606390c90012) (q (ReplayFast.packedGroup 1 0x18a002c0170007000c0038265000a0032003c00306fa00c40038005045a00f2002c001001600141be82e700e20022006c37d001a3702001c0010006) (ReplayFast.packedGroup 0 0x4002800320a500160018013000a416c82c8f4309de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31713 : (runProg 6 (evenMask 217) (s31713,get4 s31713 0) p31713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h85 h98 h101 h114 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have good : Claims4 f s31713 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R (R Z7427 u21 21) u85 85),(R u1 Z13 1)⟩,⟨Z967,Z4973,Z967,Z967⟩,⟨(R (R Z1946 u34 34) u37 37),Z5859,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6827 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z299,Z4033,(R (R Z7553 u82 82) u116 116),Z299⟩,⟨(R (R Z1278 u9 9) u57 57),Z5147,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2162 u34 34),Z6134,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3134,Z7002,Z3134,Z3134⟩⟩,⟨⟨Z518,Z4361,(R Z7712 u116 116),Z518⟩,⟨(R u96 Z1456 96),Z5282,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2316 u37 37),(R (R Z6382 u82 82) u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3352,(R Z7140 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z666,Z4750,Z666,Z666⟩,⟨(R u96 Z1643 96),Z5467,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2459 48),Z6598,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3536,(R (R (R Z7278 u74 74) u116 116) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3828,(R Z7458 u122 122),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5053,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 Z2007 101),(R Z5963 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2958,Z6867,Z2958,Z2958⟩⟩,⟨⟨Z334,Z4107,(R (R Z7577 u21 21) u85 85),Z334⟩,⟨Z1326,Z5186,Z1326,Z1326⟩,⟨Z2218,(R Z6192 u74 74),Z2218,Z2218⟩,⟨Z3184,(R (R Z7039 u74 74) u82 82),Z3184,Z3184⟩⟩,⟨⟨Z551,Z4455,(R Z7786 u116 116),Z551⟩,⟨Z1515,Z5316,Z1515,Z1515⟩,⟨Z2340,Z6446,Z2340,Z2340⟩,⟨Z3399,(R Z7170 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z721,Z4785,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2483 112),(R Z6674 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3617,(R Z7307 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3858,(R Z7494 u82 82),(R Z192 u67 67)⟩,⟨(R Z1170 u21 21),Z5071,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2045 48),Z6032,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R Z6910 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z366,Z4201,(R (R Z7641 u21 21) u85 85),Z366⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨Z2238,Z6268,Z2238,Z2238⟩,⟨Z3248,(R Z7068 u82 82),Z3248,Z3248⟩⟩,⟨⟨Z590,Z4609,(R Z7825 u118 118),Z590⟩,⟨(R u96 Z1557 96),Z5411,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R (R Z7202 u74 74) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z761,Z4903,Z761,Z761⟩,⟨(R (R Z1788 u3 3) u51 51),Z5647,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2686 49),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3680,(R (R Z7339 u21 21) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z267,Z3879,(R Z7513 u82 82),Z267⟩,⟨(R u32 Z1210 32),Z5117,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2105 u9 9),(R Z6078 u116 116),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z6952 u82 82),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4303,(R (R (R Z7674 u21 21) u85 85) u116 116),(R u65 Z446 65)⟩,⟨Z1412,Z5243,Z1412,Z1412⟩,⟨(R u112 Z2273 112),Z6314,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,Z7103,Z3319,Z3319⟩⟩,⟨⟨Z634,Z4713,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5437,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z6514 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3467,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4932,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1848 98),Z5746,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2759 u50 50),(R Z6799 u82 82),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3739,(R Z7384 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R (R (R Z7431 u21 21) u85 85) u122 122),(R u65 Z21 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4985,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u101 (R u98 Z1955 98) 101),Z5866,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6834 u118 118),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z308,Z4047,(R (R Z7560 u82 82) u118 118),Z308⟩,⟨Z1283,Z5160,Z1283,Z1283⟩,⟨Z2189,(R Z6148 u116 116),Z2189,Z2189⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7006 u122 122),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4383,(R Z7719 u116 116),(R (R Z533 u3 3) u9 9)⟩,⟨Z1476,Z5294,Z1476,Z1476⟩,⟨(R Z2320 u37 37),(R Z6400 u82 82),(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3359,(R Z7152 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z670,Z4758,Z670,Z670⟩,⟨(R u96 Z1647 96),Z5480,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6644 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3555,(R (R (R Z7284 u74 74) u118 118) u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z178,Z3832,Z7470,Z178⟩,⟨(R (R Z1041 u82 82) u116 116),Z5059,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z2017 101),Z5978,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6875 u118 118) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z346,Z4123,Z7604,Z346⟩,⟨(R (R Z1356 u74 74) u122 122),Z5193,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2225,(R (R Z6210 u74 74) u116 116),Z2225,Z2225⟩,⟨(R Z3207 u122 122),(R Z7044 u74 74),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z560 u67 67),Z4493,(R Z7791 u122 122),(R Z560 u67 67)⟩,⟨Z1519,Z5337,Z1519,Z1519⟩,⟨(R u48 Z2349 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3417,(R Z7179 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z736,Z4807,Z736,Z736⟩,⟨(R u98 Z1751 98),Z5541,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2500 49),(R Z6692 u122 122),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3642,(R Z7313 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3862,(R (R Z7498 u82 82) u122 122),(R u1 Z205 1)⟩,⟨Z1191,Z5077,Z1191,Z1191⟩,⟨(R u112 Z2058 112),Z6040,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6921,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z378,Z4223,(R (R (R Z7655 u21 21) u85 85) u118 118),Z378⟩,⟨Z1397,Z5217,Z1397,Z1397⟩,⟨Z2242,Z6278,Z2242,Z2242⟩,⟨Z3261,Z7075,Z3261,Z3261⟩⟩,⟨⟨(R Z613 u74 74),Z4635,Z7829,(R Z613 u74 74)⟩,⟨(R u96 Z1561 96),Z5416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z6481 u21 21) u85 85) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3446,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z771,Z4908,Z771,Z771⟩,⟨(R (R Z1812 u97 97) u115 115),Z5658,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2737,(R Z6760 u74 74),Z2737,Z2737⟩,⟨Z3697,Z7344,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3883,(R Z7518 u82 82),(R Z272 u2 2)⟩,⟨(R u32 Z1221 32),Z5124,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z6086,Z2110,Z2110⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z6968 u122 122),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4323,(R (R (R Z7678 u21 21) u85 85) u118 118),(R u65 Z452 65)⟩,⟨(R u32 Z1425 32),Z5255,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),Z6344,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,(R (R Z7111 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z643 u9 9),Z4721,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1605 96),Z5441,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z6526,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3493,(R (R Z7243 u74 74) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u101 Z1899 101),Z5751,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,(R Z6805 u82 82),Z2796,Z2796⟩,⟨Z3759,(R Z7392 u122 122),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3813,Z7437,(R u98 (R u65 Z65 65) 98)⟩,⟨Z999,Z4996,Z999,Z999⟩,⟨Z1977,Z5870,Z1977,Z1977⟩,⟨Z2864,Z6838,Z2864,Z2864⟩⟩,⟨⟨Z320,Z4065,(R (R Z7567 u21 21) u85 85),Z320⟩,⟨(R (R Z1305 u81 81) u121 121),Z5173,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2203,(R Z6175 u74 74),Z2203,Z2203⟩,⟨Z3158,(R Z7017 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4409,(R Z7777 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),Z5303,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u101 Z2329 101),Z6414,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3384,Z7156,Z3384,Z3384⟩⟩,⟨⟨Z692,Z4768,Z692,Z692⟩,⟨(R u96 Z1651 96),Z5492,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R (R Z6654 u116 116) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3572,(R (R Z7290 u74 74) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z184,Z3849,(R (R Z7476 u116 116) u122 122),Z184⟩,⟨(R (R Z1142 u82 82) u85 85),Z5063,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨Z3005,(R Z6882 u122 122),Z3005,Z3005⟩⟩,⟨⟨(R Z351 u67 67),Z4155,(R Z7619 u116 116),(R Z351 u67 67)⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨Z2229,(R (R Z6224 u74 74) u122 122),Z2229,Z2229⟩,⟨Z3222,(R (R Z7050 u74 74) u122 122),Z3222,Z3222⟩⟩,⟨⟨Z565,Z4539,(R Z7795 u122 122),Z565⟩,⟨(R u32 Z1532 32),Z5348,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7184 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z740,Z4811,Z740,Z740⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5603,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2646,Z6712,Z2646,Z2646⟩,⟨Z3651,(R (R Z7320 u21 21) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3868,(R (R (R Z7503 u21 21) u82 82) u85 85),(R u65 Z231 65)⟩,⟨(R Z1196 u85 85),Z5092,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2067 112),Z6050,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z6934 u21 21) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z385,Z4247,(R (R Z7659 u21 21) u85 85),Z385⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨(R u48 Z2249 48),Z6290,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7084 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z618,Z4659,(R Z7839 u116 116),Z618⟩,⟨(R u32 Z1576 32),Z5427,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,(R (R Z6486 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3455,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z775,Z4919,Z775,Z775⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨Z2744,(R Z6776 u122 122),Z2744,Z2744⟩,⟨Z3704,Z7366,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z288,Z3975,(R (R Z7533 u82 82) u116 116),Z288⟩,⟨(R u96 Z1236 96),Z5133,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6098,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3114,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3114,Z3114⟩⟩,⟨⟨Z475,Z4339,(R (R (R Z7682 u21 21) u85 85) u122 122),Z475⟩,⟨(R u32 Z1432 32),Z5262,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R (R (R Z7115 u21 21) u85 85) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z651,Z4733,Z651,Z651⟩,⟨(R u32 Z1627 32),Z5456,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),Z6574,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3500,(R Z7261 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4948,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5800,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R Z2809 u51 51),(R Z6815 u122 122),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3763,(R Z7404 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3821,Z7454,Z159⟩,⟨Z1015,Z5007,Z1015,Z1015⟩,⟨(R Z1999 u37 37),(R Z5930 u116 116),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6863 u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R Z325 u3 3),Z4091,(R (R (R Z7573 u21 21) u85 85) u118 118),(R Z325 u3 3)⟩,⟨Z1312,Z5182,Z1312,Z1312⟩,⟨Z2209,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2209,Z2209⟩,⟨Z3175,Z7021,Z3175,Z3175⟩⟩,⟨⟨Z544,Z4435,Z7781,Z544⟩,⟨Z1505,Z5308,Z1505,Z1505⟩,⟨(R u101 Z2335 101),Z6434,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3393,(R (R Z7160 u116 116) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z717,Z4775,Z717,Z717⟩,⟨(R u96 Z1655 96),Z5503,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R (R Z6664 u116 116) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3613,Z7300,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3854,(R Z7483 u122 122),(R Z188 u67 67)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5067,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R Z6010 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6901 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z356,Z4183,(R (R (R Z7637 u21 21) u85 85) u116 116),Z356⟩,⟨Z1375,Z5207,Z1375,Z1375⟩,⟨Z2233,Z6244,Z2233,Z2233⟩,⟨Z3232,(R Z7054 u82 82),Z3232,Z3232⟩⟩,⟨⟨Z574,Z4551,(R Z7821 u116 116),Z574⟩,⟨(R u96 Z1547 96),Z5371,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R (R Z7196 u74 74) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z746,Z4859,Z746,Z746⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5618,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6736 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3660,(R (R Z7334 u21 21) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z249,Z3874,(R (R (R Z7508 u21 21) u82 82) u85 85),Z249⟩,⟨(R Z1200 u85 85),Z5101,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2074 112),Z6058,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3067,(R Z6940 u116 116),Z3067,Z3067⟩⟩,⟨⟨Z403,Z4275,(R (R (R Z7670 u21 21) u85 85) u122 122),Z403⟩,⟨Z1407,Z5236,Z1407,Z1407⟩,⟨(R u48 Z2259 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7091 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z626,Z4695,(R (R Z7847 u118 118) u122 122),Z626⟩,⟨(R u32 Z1580 32),Z5433,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4923,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,Z5738,Z1843,Z1843⟩,⟨Z2754,Z6789,Z2754,Z2754⟩,⟨Z3719,(R Z7378 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z295,Z3999,(R (R Z7546 u82 82) u116 116),Z295⟩,⟨(R u96 Z1244 96),Z5143,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6120,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3126 u57 57),(R (R Z6980 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z482 u9 9),Z4353,(R (R (R Z7686 u21 21) u85 85) u122 122),(R Z482 u9 9)⟩,⟨(R u96 Z1446 96),Z5266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2307,(R Z6366 u82 82),Z2307,Z2307⟩,⟨Z3337,Z7121,Z3337,Z3337⟩⟩,⟨⟨Z658,Z4742,Z658,Z658⟩,⟨(R u32 Z1636 32),Z5461,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R Z6582 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3506,(R (R Z7272 u74 74) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z958 u51 51),Z4959,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z5834,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨Z2821,(R (R (R Z6823 u21 21) u85 85) u116 116),Z2821,Z2821⟩,⟨Z3769,(R (R Z7411 u21 21) u85 85),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R (R (R Z7428 u21 21) u85 85) u116 116),(R u1 Z14 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z4974,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1948 u37 37),Z5862,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6828 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z300,Z4035,(R (R (R Z7554 u82 82) u116 116) u122 122),Z300⟩,⟨(R (R Z1279 u9 9) u57 57),Z5148,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u98 Z2164 98),Z6142,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3141,(R Z7003 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z519,Z4363,(R Z7713 u118 118),Z519⟩,⟨(R u96 Z1457 96),Z5283,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2317 u37 37),(R Z6386 u82 82),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3353,Z7141,Z3353,Z3353⟩⟩,⟨⟨Z667,Z4751,Z667,Z667⟩,⟨(R u96 Z1644 96),Z5468,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z6600,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3540,(R (R Z7279 u74 74) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3829,Z7459,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5056,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z2014 101),(R Z5964 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2959,Z6868,Z2959,Z2959⟩⟩,⟨⟨Z335,Z4109,Z7598,Z335⟩,⟨Z1327,Z5188,Z1327,Z1327⟩,⟨Z2219,(R Z6198 u74 74),Z2219,Z2219⟩,⟨Z3194,(R Z7040 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z554,Z4459,(R Z7787 u118 118),Z554⟩,⟨(R Z1516 u85 85),Z5323,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u101 Z2341 101),Z6448,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3412,(R Z7173 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R Z723 u74 74),Z4800,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2484 112),(R (R Z6678 u118 118) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3618,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3859,(R (R Z7495 u82 82) u116 116),Z194⟩,⟨Z1173,Z5072,Z1173,Z1173⟩,⟨(R u48 Z2047 48),(R Z6035 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,(R Z6916 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z372,Z4203,(R (R Z7642 u21 21) u85 85),Z372⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨Z2239,(R Z6270 u116 116),Z2239,Z2239⟩,⟨Z3251,(R (R Z7070 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z591,Z4611,(R Z7826 u118 118),Z591⟩,⟨(R u96 Z1558 96),Z5412,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R (R Z6477 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3441,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3441,Z3441⟩⟩,⟨⟨Z764,Z4904,Z764,Z764⟩,⟨(R (R Z1789 u3 3) u51 51),Z5648,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2692 49),(R Z6753 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3682,(R (R (R Z7340 u21 21) u85 85) u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3880,(R Z7515 u82 82),(R Z268 u2 2)⟩,⟨(R u32 Z1215 32),Z5120,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6080 u116 116),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R Z6959 u21 21) u85 85),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4311,(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),(R u65 Z447 65)⟩,⟨Z1413,Z5247,Z1413,Z1413⟩,⟨(R u112 Z2274 112),Z6315,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3320,(R Z7104 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z638,Z4715,Z638,Z638⟩,⟨(R u96 Z1602 96),Z5438,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6518,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,(R Z7239 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4933,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1857 98),Z5748,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2787,(R (R Z6801 u82 82) u118 118),Z2787,Z2787⟩,⟨Z3741,(R (R Z7385 u116 116) u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3808,(R (R Z7432 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z989,Z4987,Z989,Z989⟩,⟨(R u101 (R u98 Z1957 98) 101),Z5867,(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,⟨Z2840,Z6835,Z2840,Z2840⟩⟩,⟨⟨Z309,Z4053,(R (R Z7561 u82 82) u122 122),Z309⟩,⟨(R Z1301 u81 81),Z5163,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2192,Z6162,Z2192,Z2192⟩,⟨(R Z3155 u117 117),Z7007,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4387,(R Z7721 u116 116),(R (R Z534 u3 3) u9 9)⟩,⟨Z1482,Z5298,Z1482,Z1482⟩,⟨(R u101 Z2326 101),(R (R Z6401 u21 21) u85 85),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3372,(R Z7153 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z671,Z4762,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5483,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6646,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3559,(R (R Z7285 u74 74) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z179,Z3842,(R Z7471 u122 122),Z179⟩,⟨Z1095,Z5060,Z1095,Z1095⟩,⟨(R u101 Z2018 101),(R (R Z5981 u21 21) u85 85),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6877 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4131,(R Z7612 u116 116),(R Z347 u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z5194,(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨Z2226,(R (R Z6212 u74 74) u116 116),Z2226,Z2226⟩,⟨(R Z3208 u118 118),(R Z7046 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z562 u67 67),Z4511,Z7792,(R Z562 u67 67)⟩,⟨(R u32 Z1521 32),Z5340,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,(R Z7181 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z737,Z4808,Z737,Z737⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5582,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u49 Z2501 49),Z6694,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3644,(R (R Z7314 u82 82) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R Z7499 u82 82),(R u65 Z221 65)⟩,⟨Z1192,Z5084,Z1192,Z1192⟩,⟨(R u112 Z2061 112),Z6044,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6927 u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z379,Z4239,(R (R Z7656 u21 21) u85 85),Z379⟩,⟨Z1400,Z5219,Z1400,Z1400⟩,⟨(R u48 Z2243 48),(R Z6282 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3262,Z7080,Z3262,Z3262⟩⟩,⟨⟨(R Z614 u74 74),Z4639,(R (R Z7833 u116 116) u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1573 32),Z5417,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6482 u21 21) u85 85) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3451,(R (R Z7211 u74 74) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z772,Z4910,Z772,Z772⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5694,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2738,(R (R Z6761 u74 74) u122 122),Z2738,Z2738⟩,⟨Z3699,Z7346,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z277,Z3884,(R (R Z7519 u82 82) u122 122),Z277⟩,⟨(R u96 Z1229 96),Z5125,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,(R Z6090 u122 122),Z2113,Z2113⟩,⟨Z3105,(R (R Z6971 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z455 u74 74),Z4327,(R (R (R (R Z7679 u21 21) u85 85) u118 118) u122 122),(R Z455 u74 74)⟩,⟨(R u32 Z1426 32),Z5257,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),Z6348,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z644 u9 9),Z4723,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1606 96),Z5442,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z6528,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3495,(R Z7258 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z894,Z4940,Z894,Z894⟩,⟨(R u101 Z1901 101),Z5760,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z6806 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3760,(R Z7398 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3816,(R Z7439 u118 118),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1001,Z4998,Z1001,Z1001⟩,⟨Z1984,Z5871,Z1984,Z1984⟩,⟨Z2865,(R Z6850 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R Z321 u3 3),Z4067,(R (R Z7569 u21 21) u85 85),(R Z321 u3 3)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5176,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2204,(R Z6176 u74 74),Z2204,Z2204⟩,⟨Z3163,Z7018,Z3163,Z3163⟩⟩,⟨⟨Z539,Z4411,Z7778,Z539⟩,⟨Z1498,Z5304,Z1498,Z1498⟩,⟨(R u101 Z2330 101),Z6424,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3385,Z7157,Z3385,Z3385⟩⟩,⟨⟨Z694,Z4769,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5497,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z6656 u116 116) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3575,(R (R Z7291 u74 74) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z185,Z3850,(R (R Z7480 u118 118) u122 122),Z185⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5064,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨Z3006,(R Z6887 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z352 u67 67),Z4161,(R Z7627 u122 122),(R Z352 u67 67)⟩,⟨Z1362,Z5202,Z1362,Z1362⟩,⟨Z2230,(R Z6226 u74 74),Z2230,Z2230⟩,⟨Z3225,(R Z7051 u74 74),Z3225,Z3225⟩⟩,⟨⟨Z567,Z4541,(R (R Z7818 u116 116) u118 118),Z567⟩,⟨(R u32 Z1534 32),Z5357,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3425,(R (R Z7185 u74 74) u122 122),Z3425,Z3425⟩⟩,⟨⟨Z741,Z4812,Z741,Z741⟩,⟨(R u98 Z1756 98),Z5606,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2647,(R (R Z6719 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3654,(R Z7326 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3869,(R (R (R Z7505 u21 21) u82 82) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),Z5095,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,Z6935,Z3052,Z3052⟩⟩,⟨⟨Z386,Z4251,(R (R (R Z7667 u21 21) u85 85) u116 116),Z386⟩,⟨Z1404,Z5230,Z1404,Z1404⟩,⟨(R u48 Z2253 48),Z6292,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7086 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z620,Z4677,(R (R Z7843 u118 118) u122 122),Z620⟩,⟨(R u32 Z1577 32),Z5429,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z777,Z4920,Z777,Z777⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨Z2748,(R Z6779 u82 82),Z2748,Z2748⟩,⟨Z3706,(R Z7367 u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z291,Z3987,(R Z7535 u82 82),Z291⟩,⟨(R u96 Z1238 96),Z5138,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),(R Z6102 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3115,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z478,Z4343,(R (R Z7683 u21 21) u85 85),Z478⟩,⟨(R u96 Z1440 96),Z5263,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R (R (R Z6355 u21 21) u82 82) u85 85),Z2295,Z2295⟩,⟨Z3331,(R (R Z7116 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z652,Z4734,Z652,Z652⟩,⟨(R u32 Z1628 32),Z5458,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z6575,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,(R (R Z7262 u74 74) u122 122),Z3501,Z3501⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4952,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5813,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R Z2810 u51 51),(R (R Z6818 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3764,(R (R Z7405 u82 82) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3823,(R Z7455 u116 116),Z160⟩,⟨Z1021,Z5038,Z1021,Z1021⟩,⟨Z2002,Z5954,Z2002,Z2002⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z6864 u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨(R Z326 u3 3),Z4093,(R (R Z7574 u21 21) u85 85),(R Z326 u3 3)⟩,⟨Z1315,Z5183,Z1315,Z1315⟩,⟨Z2212,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2212,Z2212⟩,⟨Z3180,(R (R Z7024 u116 116) u122 122),Z3180,Z3180⟩⟩,⟨⟨Z545,Z4441,(R (R Z7782 u116 116) u118 118),Z545⟩,⟨Z1511,Z5309,Z1511,Z1511⟩,⟨(R u101 Z2336 101),(R Z6438 u122 122),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3394,(R Z7166 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z718 u74 74),Z4778,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1656 96),Z5504,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6666 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3614,(R Z7302 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3855,Z7485,(R Z189 u67 67)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5068,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2039 48),Z6014,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6902 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z357,Z4187,(R (R (R Z7638 u21 21) u85 85) u118 118),Z357⟩,⟨Z1376,Z5208,Z1376,Z1376⟩,⟨Z2235,(R (R Z6245 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3234,(R (R Z7056 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z581,Z4575,(R Z7822 u116 116),Z581⟩,⟨(R u96 Z1548 96),Z5372,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R (R Z7197 u74 74) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z747,Z4870,Z747,Z747⟩,⟨Z1765,Z5634,Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),Z6737,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3672,(R (R Z7336 u21 21) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z261,Z3875,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),Z261⟩,⟨Z1201,Z5104,Z1201,Z1201⟩,⟨(R u112 Z2076 112),Z6066,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3075,Z6942,Z3075,Z3075⟩⟩,⟨⟨Z404,Z4279,(R (R Z7671 u21 21) u85 85),Z404⟩,⟨Z1409,Z5240,Z1409,Z1409⟩,⟨(R u48 Z2260 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7092 u82 82) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z627,Z4707,(R Z7849 u122 122),Z627⟩,⟨(R u32 Z1582 32),Z5434,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6498,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3463,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4924,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u34 34),Z5743,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2755 u50 50),(R Z6790 u122 122),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3724,Z7379,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z296,Z4007,(R (R Z7547 u82 82) u118 118),Z296⟩,⟨(R u96 Z1245 96),Z5144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R (R Z6121 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z3127 u57 57),(R (R Z6981 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4355,(R (R Z7687 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5267,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,(R Z6374 u82 82),Z2308,Z2308⟩,⟨Z3339,(R Z7123 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z660,Z4746,Z660,Z660⟩,⟨(R u32 Z1638 32),Z5462,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),Z6586,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3508,(R (R Z7273 u74 74) u118 118),Z3508,Z3508⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4960,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨Z2822,(R (R (R Z6824 u21 21) u85 85) u118 118),Z2822,Z2822⟩,⟨Z3771,Z7419,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3797,(R (R (R Z7429 u21 21) u85 85) u118 118),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4981,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u101 (R u98 Z1951 98) 101),Z5864,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6832,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z303,Z4039,(R (R Z7557 u82 82) u118 118),Z303⟩,⟨(R (R Z1280 u9 9) u57 57),Z5152,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u98 Z2167 98),Z6144,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3147,(R Z7004 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z522,Z4367,Z7714,Z522⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2318,(R (R Z6390 u82 82) u122 122),Z2318,Z2318⟩,⟨Z3355,(R Z7142 u122 122),Z3355,Z3355⟩⟩,⟨⟨Z668,Z4755,Z668,Z668⟩,⟨(R u96 Z1645 96),Z5469,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2463 48),(R Z6632 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3542,(R (R (R Z7280 u74 74) u116 116) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3830,Z7460,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5057,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z2015 101),Z5970,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2962,(R Z6870 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z336,Z4111,Z7601,Z336⟩,⟨(R (R Z1354 u74 74) u82 82),Z5189,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2223,(R Z6206 u74 74),Z2223,Z2223⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z557,Z4463,(R (R Z7788 u118 118) u122 122),Z557⟩,⟨(R Z1517 u85 85),Z5330,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2344,(R (R Z6449 u21 21) u85 85),Z2344,Z2344⟩,⟨Z3413,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z724,Z4802,Z724,Z724⟩,⟨(R u98 Z1749 98),Z5537,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2485 112),(R Z6686 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3619,(R Z7309 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3860,(R (R Z7496 u82 82) u118 118),(R u1 Z195 1)⟩,⟨Z1180,Z5075,Z1180,Z1180⟩,⟨(R u48 Z2048 48),(R Z6036 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,Z6917,Z3035,Z3035⟩⟩,⟨⟨Z375,Z4211,(R (R Z7653 u21 21) u85 85),Z375⟩,⟨Z1394,Z5215,Z1394,Z1394⟩,⟨Z2240,(R Z6272 u116 116),Z2240,Z2240⟩,⟨Z3258,Z7071,Z3258,Z3258⟩⟩,⟨⟨Z600,Z4615,(R Z7827 u122 122),Z600⟩,⟨(R u96 Z1559 96),Z5413,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3443,(R (R Z7206 u74 74) u82 82),Z3443,Z3443⟩⟩,⟨⟨Z765,Z4906,Z765,Z765⟩,⟨(R (R Z1791 u3 3) u51 51),Z5649,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2705 u21 21) u37 37),(R Z6757 u74 74),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,⟨Z3684,(R (R Z7341 u21 21) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3881,(R (R Z7516 u82 82) u116 116),(R Z269 u2 2)⟩,⟨(R u32 Z1218 32),Z5122,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6082 u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3101 u122 122),Z6962,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4315,(R (R (R Z7676 u21 21) u85 85) u116 116),(R u65 Z449 65)⟩,⟨(R u32 Z1419 32),Z5253,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R Z6326 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,(R (R Z7107 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R Z639 u9 9),Z4717,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1603 96),Z5439,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6522 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,(R Z7241 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4936,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1859 98),Z5749,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2789,(R Z6802 u82 82),Z2789,Z2789⟩,⟨Z3756,(R (R Z7389 u118 118) u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3810,(R (R Z7433 u21 21) u85 85),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z992,Z4988,Z992,Z992⟩,⟨(R u101 Z1959 101),Z5868,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2841,(R Z6836 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z310,Z4061,(R Z7563 u82 82),Z310⟩,⟨(R (R Z1302 u81 81) u121 121),Z5164,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2199,Z6168,Z2199,Z2199⟩,⟨(R (R Z3156 u117 117) u121 121),Z7008,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z535 u9 9),Z4391,(R (R Z7724 u118 118) u122 122),(R Z535 u9 9)⟩,⟨Z1485,Z5299,Z1485,Z1485⟩,⟨Z2327,(R (R Z6402 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3375,Z7154,Z3375,Z3375⟩⟩,⟨⟨Z676,Z4763,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5490,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6648,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3560,(R (R Z7286 u74 74) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z180,Z3847,Z7473,Z180⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨(R u101 Z2019 101),(R (R Z5982 u21 21) u85 85),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6878 u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4139,(R Z7613 u118 118),(R Z348 u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z5195,(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨Z2227,(R (R Z6214 u74 74) u118 118),Z2227,Z2227⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7047 u74 74) u116 116),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R Z563 u67 67),Z4519,Z7793,(R Z563 u67 67)⟩,⟨(R u32 Z1522 32),Z5343,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,(R (R Z7182 u74 74) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z738,Z4809,Z738,Z738⟩,⟨(R u98 Z1753 98),Z5583,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6698,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3647,(R Z7316 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R Z7500 u82 82),(R u65 Z225 65)⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨(R u112 Z2064 112),(R Z6046 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6929 u122 122),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z380,Z4241,(R (R (R Z7657 u21 21) u85 85) u122 122),Z380⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨(R u48 Z2247 48),(R Z6284 u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,(R Z7082 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z616,Z4643,(R (R (R Z7834 u116 116) u118 118) u122 122),Z616⟩,⟨(R u32 Z1574 32),Z5418,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3452,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z773,Z4912,Z773,Z773⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5695,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2742,(R (R Z6767 u21 21) u85 85),Z2742,Z2742⟩,⟨Z3701,(R Z7348 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z284,Z3885,(R Z7520 u82 82),Z284⟩,⟨(R u96 Z1232 96),Z5126,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2116,(R Z6092 u122 122),Z2116,Z2116⟩,⟨Z3108,(R (R Z6973 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z471,Z4331,(R (R (R Z7680 u21 21) u85 85) u118 118),Z471⟩,⟨(R u32 Z1430 32),Z5258,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),(R Z6350 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z648,Z4727,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5454,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z6532,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,(R (R Z7259 u74 74) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z905 u50 50),Z4942,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u101 Z1906 101),Z5785,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2807,Z6811,Z2807,Z2807⟩,⟨Z3761,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3817,Z7440,Z141⟩,⟨Z1005,Z4999,Z1005,Z1005⟩,⟨Z1996,Z5872,Z1996,Z1996⟩,⟨Z2866,Z6852,Z2866,Z2866⟩⟩,⟨⟨(R Z322 u3 3),Z4071,(R (R Z7571 u21 21) u85 85),(R Z322 u3 3)⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨Z2205,(R (R Z6178 u74 74) u82 82),Z2205,Z2205⟩,⟨Z3165,(R Z7019 u122 122),Z3165,Z3165⟩⟩,⟨⟨Z541,Z4419,(R Z7779 u122 122),Z541⟩,⟨Z1499,Z5305,Z1499,Z1499⟩,⟨(R u101 Z2332 101),(R Z6426 u116 116),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3388,(R (R Z7158 u116 116) u118 118),Z3388,Z3388⟩⟩,⟨⟨Z695,Z4772,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5499,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6658 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R (R Z7295 u21 21) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z186,Z3852,(R Z7481 u118 118),Z186⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5065,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R Z6006 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,(R (R Z6889 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z353,Z4171,(R (R Z7634 u21 21) u85 85),Z353⟩,⟨Z1370,Z5203,Z1370,Z1370⟩,⟨Z2231,(R Z6228 u74 74),Z2231,Z2231⟩,⟨Z3226,(R Z7052 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z568,Z4545,(R Z7819 u116 116),Z568⟩,⟨(R u32 Z1535 32),Z5360,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z742,Z4816,Z742,Z742⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5610,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2648,Z6724,Z2648,Z2648⟩,⟨Z3656,Z7328,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3870,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),Z5096,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2071 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3054,Z6937,Z3054,Z3054⟩⟩,⟨⟨Z391,Z4255,(R (R (R Z7668 u21 21) u85 85) u118 118),Z391⟩,⟨Z1405,Z5233,Z1405,Z1405⟩,⟨(R u48 Z2254 48),(R Z6294 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7088 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z621,Z4681,(R Z7845 u118 118),Z621⟩,⟨(R u32 Z1578 32),Z5431,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3458,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4921,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1839 u34 34),Z5707,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2749,(R (R Z6781 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3710,Z7369,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z293,Z3991,(R (R Z7536 u82 82) u122 122),Z293⟩,⟨(R u96 Z1241 96),Z5140,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6104 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3121,(R (R Z6978 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4345,(R (R Z7684 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5264,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,(R (R (R Z6356 u21 21) u82 82) u85 85),Z2302,Z2302⟩,⟨Z3333,(R (R Z7117 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z654,Z4736,Z654,Z654⟩,⟨(R u32 Z1629 32),Z5459,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R Z6578 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,(R Z7263 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z936,Z4953,Z936,Z936⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z5815,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨(R Z2812 u51 51),(R (R Z6820 u21 21) u85 85),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3765,(R Z7407 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3824,(R Z7456 u118 118),Z161⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨(R u101 Z2004 101),Z5956,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2890 u118 118),Z6865,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z328,Z4101,(R (R (R Z7575 u21 21) u85 85) u122 122),Z328⟩,⟨Z1316,Z5184,Z1316,Z1316⟩,⟨Z2214,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2214,Z2214⟩,⟨Z3181,(R Z7031 u122 122),Z3181,Z3181⟩⟩,⟨⟨Z548,Z4443,(R Z7783 u116 116),Z548⟩,⟨(R Z1513 u85 85),Z5312,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u101 Z2338 101),(R Z6440 u122 122),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3395,(R Z7167 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R Z719 u74 74),Z4779,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6668 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,Z7303,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3856,(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z190 u67 67)⟩,⟨Z1148,Z5069,Z1148,Z1148⟩,⟨(R u48 Z2041 48),(R Z6018 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z359,Z4195,(R (R Z7639 u21 21) u85 85),Z359⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨Z2236,(R (R Z6246 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3235,(R Z7062 u116 116),Z3235,Z3235⟩⟩,⟨⟨Z587,Z4579,(R Z7823 u118 118),Z587⟩,⟨(R u96 Z1549 96),Z5389,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R Z7198 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z748,Z4875,Z748,Z748⟩,⟨Z1770,Z5636,Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),Z6741,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3675,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z262,Z3876,(R (R (R Z7510 u21 21) u82 82) u85 85),Z262⟩,⟨(R u32 Z1206 32),Z5110,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z3077,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z405,Z4297,(R (R Z7672 u21 21) u85 85),Z405⟩,⟨Z1410,Z5241,Z1410,Z1410⟩,⟨(R u48 Z2261 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7095 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z4709,Z628,Z628⟩,⟨(R u96 Z1599 96),Z5435,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6508,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3464,(R (R (R (R Z7235 u21 21) u74 74) u85 85) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4926,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1845 98),Z5744,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2756 u50 50),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3733,(R Z7380 u122 122),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z297,Z4023,(R Z7548 u82 82),Z297⟩,⟨(R u96 Z1247 96),Z5145,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,(R (R Z6122 u21 21) u85 85),Z2146,Z2146⟩,⟨(R Z3130 u57 57),(R Z6987 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4357,Z7698,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5278,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,(R (R Z6378 u82 82) u116 116),Z2311,Z2311⟩,⟨Z3341,(R Z7125 u122 122),Z3341,Z3341⟩⟩,⟨⟨Z664,Z4747,Z664,Z664⟩,⟨(R u32 Z1640 32),Z5463,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),(R Z6590 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,(R Z7274 u74 74),Z3510,Z3510⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4961,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1944,Z5849,Z1944,Z1944⟩,⟨Z2823,(R (R Z6825 u21 21) u85 85),Z2823,Z2823⟩,⟨Z3773,(R (R Z7423 u21 21) u85 85),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R (R Z7430 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4984,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1954 101),Z5865,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2838 u115 115),(R Z6833 u116 116),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z304,Z4043,(R (R (R Z7558 u82 82) u118 118) u122 122),Z304⟩,⟨Z1281,Z5158,Z1281,Z1281⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6146 u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7005,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z531,Z4371,(R Z7715 u122 122),Z531⟩,⟨Z1466,Z5290,Z1466,Z1466⟩,⟨(R Z2319 u37 37),(R Z6398 u82 82),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3357,Z7144,Z3357,Z3357⟩⟩,⟨⟨Z669,Z4757,Z669,Z669⟩,⟨(R u96 Z1646 96),Z5470,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),(R Z6634 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3553,(R (R Z7282 u74 74) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3831,(R Z7469 u118 118),(R Z166 u3 3)⟩,⟨(R Z1040 u116 116),Z5058,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z2016 101),(R Z5974 u82 82),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2965,(R Z6874 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z341,Z4119,Z7603,Z341⟩,⟨(R (R Z1355 u82 82) u122 122),Z5192,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2224,(R Z6207 u74 74),Z2224,Z2224⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7042 u74 74),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R Z559 u67 67),Z4483,(R Z7790 u118 118),(R Z559 u67 67)⟩,⟨(R Z1518 u85 85),Z5336,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2348,(R (R Z6450 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3415,(R Z7177 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z735,Z4803,Z735,Z735⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5540,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2487 112),(R Z6690 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3620,(R Z7311 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3861,(R Z7497 u82 82),(R u1 Z199 1)⟩,⟨Z1181,Z5076,Z1181,Z1181⟩,⟨(R u48 Z2050 48),Z6038,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3044,(R (R Z6920 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z377,Z4219,(R (R (R Z7654 u21 21) u85 85) u116 116),Z377⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨Z2241,(R Z6274 u118 118),Z2241,Z2241⟩,⟨Z3260,Z7073,Z3260,Z3260⟩⟩,⟨⟨(R Z612 u74 74),Z4631,Z7828,(R Z612 u74 74)⟩,⟨(R u96 Z1560 96),Z5414,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3445,(R (R (R Z7209 u74 74) u82 82) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z768,Z4907,Z768,Z768⟩,⟨Z1796,Z5652,Z1796,Z1796⟩,⟨Z2736,(R (R Z6759 u74 74) u118 118),Z2736,Z2736⟩,⟨Z3688,(R (R Z7342 u21 21) u85 85),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3882,(R (R Z7517 u82 82) u118 118),(R Z270 u2 2)⟩,⟨(R u32 Z1219 32),Z5123,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6084 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3103 u116 116),Z6964,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4319,(R (R (R Z7677 u21 21) u85 85) u116 116),(R u65 Z450 65)⟩,⟨(R u32 Z1420 32),Z5254,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2279 112),(R Z6328 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3322,(R (R Z7109 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R Z640 u9 9),Z4719,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1604 96),Z5440,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R Z6524 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3491,(R (R Z7242 u74 74) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4938,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1869 u116 116),Z5750,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2795,(R (R Z6803 u82 82) u122 122),Z2795,Z2795⟩,⟨Z3758,(R Z7390 u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3811,Z7435,(R u65 Z62 65)⟩,⟨Z993,Z4989,Z993,Z993⟩,⟨(R u98 Z1963 98),Z5869,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2847,Z6837,Z2847,Z2847⟩⟩,⟨⟨Z316,Z4063,(R Z7566 u82 82),Z316⟩,⟨(R (R Z1304 u81 81) u121 121),Z5167,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2200,(R Z6174 u74 74),Z2200,Z2200⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7016 u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4399,(R Z7776 u116 116),(R (R Z536 u3 3) u9 9)⟩,⟨Z1489,Z5302,Z1489,Z1489⟩,⟨Z2328,(R (R Z6404 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3378,(R Z7155 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z690,Z4767,Z690,Z690⟩,⟨(R u96 Z1650 96),Z5491,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6652,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3561,(R (R Z7287 u74 74) u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z183,Z3848,(R (R Z7474 u116 116) u118 118),Z183⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨Z2999,Z6880,Z2999,Z2999⟩⟩,⟨⟨(R Z349 u67 67),Z4147,Z7614,(R Z349 u67 67)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5196,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2228,(R (R Z6222 u74 74) u122 122),Z2228,Z2228⟩,⟨Z3211,(R (R Z7048 u74 74) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z564 u67 67),Z4537,(R Z7794 u122 122),(R Z564 u67 67)⟩,⟨(R u32 Z1523 32),Z5345,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3422,(R (R Z7183 u74 74) u118 118),Z3422,Z3422⟩⟩,⟨⟨Z739,Z4810,Z739,Z739⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5597,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2645,(R Z6704 u122 122),Z2645,Z2645⟩,⟨Z3649,(R (R Z7317 u82 82) u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3866,(R (R (R Z7501 u21 21) u82 82) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),Z5091,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6048 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3050 u115 115),(R Z6932 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z382,Z4243,(R (R Z7658 u21 21) u85 85),Z382⟩,⟨Z1402,Z5223,Z1402,Z1402⟩,⟨(R u48 Z2248 48),Z6288,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4647,(R (R Z7837 u116 116) u122 122),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5423,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3454,(R (R Z7221 u74 74) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z774,Z4916,Z774,Z774⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5697,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2743,Z6775,Z2743,Z2743⟩,⟨Z3703,Z7349,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z286,Z3886,(R Z7532 u82 82),Z286⟩,⟨(R u96 Z1235 96),Z5127,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,Z6094,Z2122,Z2122⟩,⟨Z3109,(R (R Z6975 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z472,Z4335,(R (R (R Z7681 u21 21) u85 85) u118 118),Z472⟩,⟨(R u32 Z1431 32),Z5260,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3327,(R (R Z7114 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z650,Z4731,Z650,Z650⟩,⟨(R u96 Z1608 96),Z5455,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6573,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3498,(R (R Z7260 u74 74) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4946,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u101 Z1912 101),Z5788,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R Z2808 u51 51),Z6814,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3762,(R Z7400 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3820,(R Z7441 u122 122),Z158⟩,⟨Z1010,Z5001,Z1010,Z1010⟩,⟨(R Z1998 u37 37),Z5883,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2876,Z6855,Z2876,Z2876⟩⟩,⟨⟨(R Z323 u3 3),Z4077,(R (R (R Z7572 u21 21) u85 85) u116 116),(R Z323 u3 3)⟩,⟨Z1309,Z5181,Z1309,Z1309⟩,⟨Z2206,(R (R Z6180 u74 74) u82 82),Z2206,Z2206⟩,⟨Z3167,Z7020,Z3167,Z3167⟩⟩,⟨⟨Z542,Z4427,Z7780,Z542⟩,⟨Z1504,Z5306,Z1504,Z1504⟩,⟨Z2333,(R Z6428 u116 116),Z2333,Z2333⟩,⟨Z3392,(R Z7159 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z697,Z4773,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5501,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R Z6662 u116 116) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3596,Z7296,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z187,Z3853,(R Z7482 u118 118),Z187⟩,⟨(R (R Z1145 u85 85) u118 118),Z5066,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2035 48),(R Z6008 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨Z354,Z4177,(R (R Z7636 u21 21) u85 85),Z354⟩,⟨Z1374,Z5204,Z1374,Z1374⟩,⟨Z2232,(R Z6230 u74 74),Z2232,Z2232⟩,⟨Z3229,Z7053,Z3229,Z3229⟩⟩,⟨⟨Z573,Z4547,(R (R Z7820 u116 116) u122 122),Z573⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3430,(R Z7191 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z745,Z4854,Z745,Z745⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5614,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6732,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3658,(R (R Z7332 u21 21) u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z247,Z3873,(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),Z247⟩,⟨Z1199,Z5100,Z1199,Z1199⟩,⟨(R u112 Z2073 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3061,Z6939,Z3061,Z3061⟩⟩,⟨⟨Z401,Z4259,(R (R Z7669 u21 21) u85 85),Z401⟩,⟨Z1406,Z5235,Z1406,Z1406⟩,⟨(R u48 Z2255 48),Z6300,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7089 u82 82) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z622,Z4685,(R (R Z7846 u118 118) u122 122),Z622⟩,⟨(R u32 Z1579 32),Z5432,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4922,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1840 u34 34),Z5720,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2750,(R Z6787 u116 116),Z2750,Z2750⟩,⟨Z3716,(R Z7377 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z294,Z3995,(R Z7537 u82 82),Z294⟩,⟨(R u96 Z1242 96),Z5142,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6114 u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3125,(R (R (R Z6979 u21 21) u85 85) u122 122),Z3125,Z3125⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4351,(R (R (R Z7685 u21 21) u85 85) u122 122),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5265,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,(R Z6358 u82 82),Z2305,Z2305⟩,⟨Z3335,Z7119,Z3335,Z3335⟩⟩,⟨⟨Z657,Z4737,Z657,Z657⟩,⟨(R u32 Z1631 32),Z5460,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2436 112),(R Z6580 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3505,(R Z7264 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z941,Z4957,Z941,Z941⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z5816,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨(R Z2813 u51 51),(R (R Z6822 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3767,(R (R Z7408 u82 82) u122 122),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3825,Z7457,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1036 u82 82),Z5046,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z2006 101),Z5958,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6866 u122 122),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z329,Z4105,(R (R Z7576 u21 21) u85 85),Z329⟩,⟨Z1317,Z5185,Z1317,Z1317⟩,⟨Z2217,(R Z6190 u74 74),Z2217,Z2217⟩,⟨Z3182,Z7033,Z3182,Z3182⟩⟩,⟨⟨Z550,Z4449,(R (R Z7784 u116 116) u122 122),Z550⟩,⟨(R Z1514 u85 85),Z5314,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u101 Z2339 101),Z6442,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3397,Z7168,Z3397,Z3397⟩⟩,⟨⟨(R Z720 u74 74),Z4782,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1658 96),Z5506,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6670 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3616,(R Z7304 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3857,(R Z7490 u82 82),(R Z191 u67 67)⟩,⟨Z1167,Z5070,Z1167,Z1167⟩,⟨(R u48 Z2044 48),Z6030,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6906 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z365,Z4199,(R (R (R Z7640 u21 21) u85 85) u122 122),Z365⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨Z2237,(R (R Z6248 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3236,Z7064,Z3236,Z3236⟩⟩,⟨⟨Z588,Z4607,(R (R Z7824 u118 118) u122 122),Z588⟩,⟨(R u96 Z1556 96),Z5410,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R (R Z7199 u74 74) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z749,Z4900,Z749,Z749⟩,⟨(R Z1787 u3 3),Z5640,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u49 Z2682 49),(R Z6748 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3679,(R (R (R Z7338 u21 21) u85 85) u118 118),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z263,Z3878,(R (R (R Z7511 u21 21) u82 82) u85 85),Z263⟩,⟨(R u32 Z1209 32),Z5116,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z6076,Z2084,Z2084⟩,⟨Z3078,(R Z6948 u82 82),Z3078,Z3078⟩⟩,⟨⟨(R u65 Z443 65),Z4299,(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),(R u65 Z443 65)⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨(R u112 Z2269 112),Z6306,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩,⟨⟨Z633,Z4711,Z633,Z633⟩,⟨(R u96 Z1600 96),Z5436,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R Z6510 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3465,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4931,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1846 98),Z5745,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2757 u50 50),(R Z6795 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3735,(R (R Z7383 u116 116) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z298,Z4027,(R (R (R Z7552 u82 82) u116 116) u118 118),Z298⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨(R Z2158 u34 34),(R (R Z6124 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3131 u57 57),(R Z6989 u122 122),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z512,Z4359,(R Z7702 u122 122),Z512⟩,⟨(R u96 Z1452 96),Z5280,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R (R Z6380 u82 82) u116 116),Z2314,Z2314⟩,⟨Z3351,Z7138,Z3351,Z3351⟩⟩,⟨⟨Z665,Z4749,Z665,Z665⟩,⟨(R u32 Z1642 32),Z5464,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6594,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3515,(R (R Z7275 u74 74) u122 122),Z3515,Z3515⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4969,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1945 u34 34) u37 37),Z5852,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2833,(R (R (R Z6826 u21 21) u85 85) u122 122),Z2833,Z2833⟩,⟨Z3774,(R (R Z7425 u21 21) u85 85),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31713 ok31713)
