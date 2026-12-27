import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34290 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408183) (lf 135250937036836) (lf 286731)) (node (lf 11879702701) (lf 7895918111459421437968) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556295) (lf 9371873831031705026614) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980222125) (lf 9395404812) (lf 16980222125) (lf 16980222125))) (node (node (lf 927837191354318991) (lf 3408241) (lf 134154512400466) (lf 927837191354318991)) (node (lf 135802102669479) (lf 7896125281440327368728) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610195) (lf 141296639574028) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576181) (lf 108861181181966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 981886983952629915) (lf 837753097467224088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107765) (lf 8043537107742221467678) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 10066599958) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067032763) (lf 15972810772) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12282355879) (lf 954863182198259747) (lf 12282355879) (lf 12282355879)) (node (lf 1671368) (lf 8855364989270316662824) (lf 1671368) (lf 1671368)) (node (lf 778329) (lf 15973228654) (lf 778329) (lf 778329)) (node (lf 3514795) (lf 90170288537626) (lf 3514795) (lf 3514795)))) (node (node (node (lf 145140367032344) (lf 3260743) (lf 9224317882944665042980) (lf 145140367032344)) (node (lf 133603213615283) (lf 9371765723749927010320) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 8855364999165921312826) (lf 131405532717255) (lf 131405532717255)) (node (lf 110621361578709332567638062) (lf 127552744914956) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1243022086335823893) (lf 3375481) (lf 8560199075189475590194) (lf 1243022086335823893)) (node (lf 9076653868811560468630) (lf 7895918118056491204636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1107974028415385612) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537923154006) (lf 8560181040999756775438) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 17044242358287) (lf 1134990677302861848) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 7600878300367170224158) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 17248239642) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619388) (lf 1107996566926999572) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 128105521160359) (lf 1117004865827602499) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028807) (lf 7896026214343152943150) (lf 7047028807) (lf 7047028807)) (node (lf 1810593) (lf 1157536166854606898) (lf 1810593) (lf 1810593)) (node (lf 3522833) (lf 9076545766473557393434) (lf 3522833) (lf 3522833)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 7748542329347709157414) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 6420169582758764707864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965263) (lf 9150566955237920948296) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161131920359472) (lf 747675606019375118) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14429708439) (lf 3359103) (lf 9002956974950468698186) (lf 14429708439)) (node (lf 16711622837) (lf 8043591149838238384156) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 891801246435426318) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 9224443971639603740686) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843072142) (lf 810734798842003486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 7896125284738862252062) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1157562554194542628) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824383) (lf 7453232285785140805654) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11879686309) (lf 1117024657037197379) (lf 11879686309) (lf 11879686309)) (node (lf 99740291179273090748661770) (lf 9150512897748741242926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 1044946175029739594) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 7453376403172240179226) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43432789794827) (lf 3162467) (lf 137450899849266) (lf 43432789794827)) (node (lf 31339772698647) (lf 9371657641756916432920) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 9372062995410194464846) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 9224047654872394416142) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437673631771) (lf 1116971880478433296) (lf 9224471046013926146158) (lf 32437673631771)) (node (lf 105015911276699) (lf 7600977378459460927516) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 141298384551956) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 1098962979258581012) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681179164706) (lf 819750794189783086) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548465) (lf 7379481348182792060968) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 11946434610) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 8781451902290172985366) (lf 2105585) (lf 2105585))) (node (node (lf 855780697969049742) (lf 8043465042451602014224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432139) (lf 7822257255745224917044) (lf 14027432139) (lf 14027432139)) (node (lf 7449960523) (lf 1157559260223012968) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 9224480007033692536858) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1630351) (lf 3506491) (lf 9002812838871671652388) (lf 1630351)) (node (lf 11879686289) (lf 8043537100045640073232) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330887) (lf 9371927874227233570870) (lf 61029271330887) (lf 61029271330887)) (node (lf 138554170245292) (lf 82472767504396) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 3288473613) (lf 3506545) (lf 134155988795496) (lf 3288473613)) (node (lf 135802505322675) (lf 9372026936926361485336) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135158293) (lf 747686058225090572) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 130851414065166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944730714125) (lf 918817891968114712) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 7527046288075924013086) (lf 12685107381) (lf 12685107381)) (node (lf 104575551798932480008470554) (lf 891801246972297238) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204578791611) (lf 891810587452260372) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 31338833174565) (lf 1116992771199623222) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 9150666016837537234984) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 17248977012) (lf 729169) (lf 729169)) (node (lf 3211529) (lf 7748371185964799000602) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3195211) (lf 97867675353126) (lf 5033271307)) (node (lf 133053390684339) (lf 8043681215233716191248) (lf 133053390684339) (lf 133053390684339)) (node (lf 131406606491847) (lf 9298140900131284402234) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735727) (lf 137448349712396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 3506553) (lf 9224281861844227407922) (lf 1237015)) (node (lf 3825639465) (lf 9297870667660967264284) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 88520215658510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672243) (lf 8560199055398266290190) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882915343) (lf 711654507528044572) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 7379535385880762466334) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1044919784603189274) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 1126035154961088532) (lf 16980599029) (lf 16980599029))) (node (node (lf 8560118009301034123428) (lf 1144027563506122787) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 9371765740242601426990) (lf 15638012103) (lf 15638012103)) (node (lf 2105553) (lf 1107983375673507890) (lf 2105553) (lf 2105553)) (node (lf 3277077) (lf 115459056353306) (lf 3277077) (lf 3277077)))) (node (node (node (lf 94568470151309) (lf 3424599) (lf 9076707902657212792870) (lf 94568470151309)) (node (lf 134702859460787) (lf 7526974227183351070744) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448785) (lf 9372081006510169096264) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074449) (lf 909805195020632078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 684626310546522128) (lf 9076843030437243453514) (lf 1253401)) (node (lf 1531963) (lf 9371765730346996776988) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 945844441963970574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 693636807732150292) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270361) (lf 954849988058570782) (lf 270361) (lf 270361)) (node (lf 516157) (lf 9150512888952648220702) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 1157522971909570598) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099734106302) (lf 9002758787979561713686) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846773498580074636) (lf 1144050653250650179) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 9371909855430677545006) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361843598065704) (lf 1098989370558283850) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490077) (lf 8560199061995336056858) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9961593097067841052682) (lf 3309923) (lf 130855172161606) (lf 9961593097067841052682)) (node (lf 30239992635415) (lf 7895963151853741735960) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522263958689046594) (lf 9372081014206750490710) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615371) (lf 702645109250031640) (lf 32437673615371) (lf 32437673615371)) (node (lf 855787295844221082) (lf 8043735265026314502172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368585) (lf 2105364) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630651) (lf 11006148628) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 98967590600869) (lf 1080959575597105187) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515681) (lf 9371729708147047514152) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 17248600134) (lf 14967070935) (lf 14967070935)) (node (lf 3219847) (lf 8560181045397803286550) (lf 3219847) (lf 3219847))) (node (node (lf 8781505959783715618958) (lf 6862891436130552741904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980237) (lf 9150566944242804670516) (lf 13758980237) (lf 13758980237)) (node (lf 2056427) (lf 1157560360539963508) (lf 2056427) (lf 2056427)) (node (lf 3506477) (lf 7748380198661611896868) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 108862792450190) (lf 3440961) (lf 7748542328248197529636) (lf 108862792450190)) (node (lf 16174686353) (lf 6715398548333900709904) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 9372080996614564446262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929839) (lf 7748371178268217606156) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 792721505079378060) (lf 3277173) (lf 135255903092846) (lf 792721505079378060)) (node (lf 135802505322663) (lf 6420178592157042720796) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804051) (lf 17248124940) (lf 14832804051) (lf 14832804051)) (node (lf 1117027414004367540) (lf 7305712371992677990414) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 85837127663781805736280076) (lf 954846689523949592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 1157540563022135318) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501134042) (lf 1125997771565187092) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7046766631) (lf 954865381221548067) (lf 7046766631) (lf 7046766631)) (node (lf 1468220762757849154) (lf 8043618180232095678508) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827037) (lf 16778215457) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 9076536759274302636058) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155085) (lf 3375437) (lf 127554489745446) (lf 1155085)) (node (lf 29140480991253) (lf 7896134284241535614992) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 9298276008120105762874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 9002902897670079692812) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 47832447049751) (lf 3244411) (lf 9224480020227832070194) (lf 47832447049751)) (node (lf 8120639529) (lf 6862963500321660567580) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 725164211931660302) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 8560235084195285319694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 981870486714081308) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 7896044219945569435678) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 11006148641) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 8559982887014198624278) (lf 2089087) (lf 2089087))) (node (node (lf 1044936280432255140) (lf 1117009263874179107) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1663051) (lf 8855337970971087274030) (lf 1663051) (lf 1663051)) (node (lf 876579) (lf 909835987185123398) (lf 876579) (lf 876579)) (node (lf 3277079) (lf 135250265948186) (lf 3277079) (lf 3277079)))) (node (node (node (lf 918828892453732493) (lf 3318163) (lf 9003083055948826001446) (lf 918828892453732493)) (node (lf 846777897163571364) (lf 6198817661073102192664) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027448525) (lf 9372062994310682837068) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464106941382832) (lf 6051207674188580175886) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 756683904920084496) (lf 9224444004624952574026) (lf 84628054252200188107210772)) (node (lf 67624193450035) (lf 7822257242551085383708) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401673) (lf 1157555955648282638) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456441) (lf 1125982378402168852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319065) (lf 1144001175226966046) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 8043744273325080887326) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 1157540564095877158) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 111060741341206) (lf 2105473) (lf 2105473))) (node (node (lf 61026049777679) (lf 5829855753602429288464) (lf 61026049777679) (lf 61026049777679)) (node (lf 128656686547147) (lf 9150666020136072118318) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835670185) (lf 1157562556744679498) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195173) (lf 9002956948562189631514) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10671497359) (lf 3309929) (lf 115462277578826) (lf 10671497359)) (node (lf 65425170161703) (lf 7600842268271616311320) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605092925651) (lf 9372063014101892137072) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 8781388847497343172622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404224882845128286218) (lf 756688304778575896) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1126003273486450842) (lf 9371927859933582409756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564270233) (lf 111061479538708) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445884986) (lf 1044926379994693652) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1368103) (lf 1144009971319988270) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 8043618178033072422952) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 17248632906) (lf 14967038159) (lf 14967038159)) (node (lf 3285391) (lf 9002920917566147346454) (lf 3285391) (lf 3285391))) (node (node (lf 3288719401) (lf 8043483056850111528976) (lf 3288719401) (lf 3288719401)) (node (lf 14027432077) (lf 9372080995515052818484) (lf 14027432077) (lf 14027432077)) (node (lf 16846250187) (lf 639588114242846732) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 9076545771971115532324) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 4899282969) (lf 3547567) (lf 9076707901557701165092) (lf 4899282969)) (node (lf 1378133375302656034) (lf 7895990169053459496976) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114912858300559) (lf 9371846811632964010042) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 97865930522636) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 29139004497941) (lf 3252619) (lf 137455463252086) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 7379409283991684235292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269854716114) (lf 1157540562351046668) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511255) (lf 9076599803072016171022) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990879889489084556) (lf 981868287690825752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091053) (lf 6715425577628246376478) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 1157560354231730198) (lf 122610245066907) (lf 122610245066907)) (node (lf 9298289549712696230074) (lf 945866977925742612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 97318121824421) (lf 963880277192015907) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661570236615) (lf 9371756733043346669614) (lf 117661570236615) (lf 117661570236615)) (node (lf 1826977) (lf 891810593559330866) (lf 1826977) (lf 1826977)) (node (lf 3244303) (lf 7453232287984164061210) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217707533) (lf 3359055) (lf 137450094542886) (lf 42334217707533)) (node (lf 64325255864357) (lf 9372080975723843518480) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092016033906830) (lf 9371873840927309676616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696787118) (lf 9002920912068589207564) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1252047979033116695) (lf 3416479) (lf 9076707920249398837318) (lf 1252047979033116695)) (node (lf 12416639129) (lf 6862972507520915324956) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 10805690382) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050661371822262) (lf 9003056021156922195982) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7010483411371519295630) (lf 1144000075715338268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 9297996769550045495326) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1044925284308811812) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 7453223278585886048278) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11068316686594672459788) (lf 1144031961552699427) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081278475) (lf 9371864819434403758126) (lf 50033081278475) (lf 50033081278475)) (node (lf 1908841) (lf 1157552660871446598) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 8560090975604278968346) (lf 3424537) (lf 3424537)))) (node (node (node (lf 25840603766799) (lf 3473761) (lf 127555295051826) (lf 25840603766799)) (node (lf 1098981675319574692) (lf 7526983234382605828120) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027432137) (lf 9371909873022863589454) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 7453160223793056235534) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878685320454294) (lf 954842291477438480) (lf 9224471030620763357266) (lf 972878685320454294)) (node (lf 11585104751533025091610) (lf 9297996768450533867548) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 1157560353694859278) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 801725399422943252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 963862685005709347) (lf 417827) (lf 417827)) (node (lf 1564849) (lf 9371927861033094037534) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1157560355305472038) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 134150485868566) (lf 1056881) (lf 1056881))) (node (node (lf 97318524477583) (lf 6715299469142098378768) (lf 97318524477583) (lf 97318524477583)) (node (lf 1495245659191222346) (lf 9372062977818008420398) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 136355079848104) (lf 1157560358258262098) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162407) (lf 9224416956638909235226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11745353871) (lf 3244399) (lf 135253487173706) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 7527091320773662916632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133055269994707) (lf 1319041) (lf 133055269994707) (lf 133055269994707)) (node (lf 1675407238955171892) (lf 8560036925811680657422) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073885339) (lf 810731499300347928) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124061) (lf 6420223629252828135454) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 135250735710228) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204713140411) (lf 13288128532) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1324087980348203042) (lf 981883680853614644) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 680003) (lf 9371783751342576058408) (lf 680003) (lf 680003)) (node (lf 14966972575) (lf 15570108449) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 9224416954439885979670) (lf 3350935) (lf 3350935))) (node (node (lf 3288702993) (lf 6862900443329807499280) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 9371846809433940754486) (lf 1695823) (lf 1695823)) (node (lf 16980467885) (lf 7305550241306580729868) (lf 16980467885) (lf 16980467885)) (node (lf 3309875) (lf 115459727441956) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 141841429446666) (lf 3359035) (lf 137449960325156) (lf 141841429446666)) (node (lf 11879702697) (lf 8043492064049366286352) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 8855392018564662329398) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554573144268) (lf 801717702841499660) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1187857) (lf 3441009) (lf 135254024044626) (lf 1187857)) (node (lf 135802102669463) (lf 9371864807339775852568) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369429) (lf 725162012774154252) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028053) (lf 111060204470286) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119859250954395) (lf 837753098071392280) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094009373) (lf 8855193846986918133790) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 10805755926) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578857179) (lf 16375513108) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 100067236446375) (lf 963870381587218467) (lf 100067236446375) (lf 100067236446375)) (node (lf 1736904) (lf 9150512894450206359592) (lf 1736904) (lf 1736904)) (node (lf 778321) (lf 17248927854) (lf 778321) (lf 778321)) (node (lf 3547567) (lf 6567779565245240213530) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962064) (lf 3293511) (lf 9224416962136467374116) (lf 1188989886728962064)) (node (lf 133603213631667) (lf 8043618164838932889616) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 8043735281518988918842) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584176538449985582) (lf 130851279847436) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1243039678521868309) (lf 3408249) (lf 8781560004074392862770) (lf 1243039678521868309)) (node (lf 1515577) (lf 8043492070646436053020) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 1157560353560641548) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537923153974) (lf 8781541969884674048014) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 34636696870935) (lf 1134990677303123992) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 7896026205547059920926) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 891801247240732698) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 1126015363751493652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289445) (lf 963883575726948419) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593321030) (lf 8855256906177794457646) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777873) (lf 1157540564901183538) (lf 1777873) (lf 1777873)) (node (lf 3178773) (lf 97866870046746) (lf 3178773) (lf 3178773)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 8560199068592405823526) (lf 112710479126669)) (node (lf 101716973740197) (lf 6715317487938654404632) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465169) (lf 9372026963314640552008) (lf 5436465169) (lf 5436465169)) (node (lf 16175194345) (lf 9529622542) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782210711) (lf 3383707) (lf 9076743951245441122378) (lf 118209782210711)) (node (lf 12416524441) (lf 6863008536317934354460) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 1157533965415399438) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 9076897040647423164430) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1318945) (lf 819741998096760862) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8043699237328807100446) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 11140382753) (lf 14832853205) (lf 14832853205)) (node (lf 140204310388959) (lf 7748380190965030502422) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103915460010125) (lf 1144046255204073507) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233316286277107722) (lf 9298086850338686091310) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1621361844068098120) (lf 1157552661139882058) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391773) (lf 8560181047596826542106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43433863536651) (lf 3195235) (lf 111063962566726) (lf 43433863536651)) (node (lf 65424767508519) (lf 6346436649659320827928) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 9372081009808703979598) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 84671925010446) (lf 16846315699) (lf 16846315699))) (node (node (lf 50029859676187) (lf 1116971880478695440) (lf 9224480053213180903534) (lf 50029859676187)) (node (lf 138001528610995) (lf 8043699236229295472668) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384969) (lf 270356) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002907) (lf 1107970178647539732) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1315079681447600162) (lf 927837185984806947) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548449) (lf 7600842277067709333544) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 17248436274) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 9076599807470062682134) (lf 3162371) (lf 3162371))) (node (node (lf 1071961176731410598) (lf 5829873768000938803216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912724082829) (lf 8043618184630142189620) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255266891) (lf 1157560359734657128) (lf 8255266891) (lf 8255266891)) (node (lf 3375401) (lf 91270471270436) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1368215) (lf 3350935) (lf 9224173767756588924964) (lf 1368215)) (node (lf 16174686381) (lf 6420241635954756255760) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 9150666024534118629430) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554572898476) (lf 84671790792716) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 5435957261) (lf 3539313) (lf 135255500439656) (lf 5435957261)) (node (lf 100617327796375) (lf 9372080980121890029592) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 1157516373094875148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863572) (lf 134149948997646) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51129237069845) (lf 927825091356811288) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107373) (lf 8043555122140730982430) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1157533965952270358) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578660539) (lf 909824986230177812) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 2751782949) (lf 1144014369366392867) (lf 2751782949) (lf 2751782949)) (node (lf 12027664488512367419458) (lf 9372026945722454507560) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056857) (lf 16509747233) (lf 1056857) (lf 1056857)) (node (lf 3227913) (lf 8560027925209495666714) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1812062219) (lf 3244363) (lf 108862791794726) (lf 1812062219)) (node (lf 133053390700723) (lf 7600977371862391160848) (lf 133053390700723) (lf 133053390700723)) (node (lf 122609439662223) (lf 9371927876426256826426) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507191861423) (lf 7453286323483111211020) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 3539321) (lf 9224416969833048768562) (lf 30238650343447)) (node (lf 3825639449) (lf 9371657643955939688476) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 141296773791758) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538359) (lf 9002920913168100835342) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52231030431771) (lf 837755297094647836) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 7527109338470707314718) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 1071945232335880218) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 6051225692985136201750) (lf 16980599005) (lf 16980599005))) (node (node (lf 1044931881915957412) (lf 963886874261880867) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638077641) (lf 8043618181331607306286) (lf 15638077641) (lf 15638077641)) (node (lf 1712289) (lf 1157560356110778418) (lf 1712289) (lf 1712289)) (node (lf 3293461) (lf 127553684439066) (lf 3293461) (lf 3293461)))) (node (node (node (lf 112160656195725) (lf 3211609) (lf 9224281855247157641254) (lf 112160656195725)) (node (lf 134702322573477) (lf 7600761203478323494936) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965257) (lf 9371873843126332932172) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 1044913185855012878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910037) (lf 684626312694005776) (lf 9224416983027188301898) (lf 1677910037)) (node (lf 33539064487963) (lf 7379535384781250838556) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076770979996205891734) (lf 1044923633766301710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955257345633878072) (lf 738672804676943892) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270353) (lf 963857187447529502) (lf 270353) (lf 270353)) (node (lf 516153) (lf 9298086841542593069086) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 891803996489564198) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 9224119716864478986262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1433647) (lf 1144052852273938467) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 8855419035764380090414) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803273) (lf 1157559258209747018) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359007) (lf 9002920919765170602010) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9961593105863934074890) (lf 3342691) (lf 134153707094086) (lf 9961593105863934074890)) (node (lf 65424633258023) (lf 7527046284777389129752) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522266157712302146) (lf 9298239996915272777818) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727597867093) (lf 6567779558648170446862) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859659787) (lf 711652306357305368) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126004373065261234) (lf 8855419025868775440412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885013) (lf 97867339808788) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 909817289648668692) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11544101029) (lf 1080959575597277230) (lf 11544101029) (lf 11544101029)) (node (lf 2105529) (lf 7896026211044618059816) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 13556596769) (lf 14967070927) (lf 14967070927)) (node (lf 3227907) (lf 7748542320551616135190) (lf 3227907) (lf 3227907))) (node (node (lf 1071961176664227982) (lf 7379400270195359711248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738507) (lf 9298140896832749518900) (lf 14832738507) (lf 14832738507)) (node (lf 1925323) (lf 1157562559563251828) (lf 1925323) (lf 1925323)) (node (lf 3522861) (lf 8560036937906308562980) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 2751668241) (lf 3473729) (lf 8560199067492894195748) (lf 2751668241)) (node (lf 1466419) (lf 7379481334988652527632) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 8043681238323460374586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 9224110704167666089996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936836693155233932) (lf 3309941) (lf 137454926381166) (lf 936836693155233932)) (node (lf 135802505322647) (lf 6641539521041959993372) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443416787) (lf 891801246301208588) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513849524) (lf 7453286324582622838798) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663781805736230924) (lf 963853888912646168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 7600842271570151194654) (lf 12685058205) (lf 12685058205)) (node (lf 121510733373595) (lf 1157552657650221078) (lf 121510733373595) (lf 121510733373595)) (node (lf 9372081034555501134010) (lf 909835981346619412) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3288670245) (lf 981886979388497978) (lf 3288670245) (lf 3288670245)) (node (lf 118211393167559) (lf 7600977387255553949740) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 16778535034) (lf 1827033) (lf 1827033)) (node (lf 3178765) (lf 9224110711864247484442) (lf 3178765) (lf 3178765)))) (node (node (node (lf 15944059559947) (lf 3391821) (lf 130853024677926) (lf 15944059559947)) (node (lf 64324987412517) (lf 8043708236831480463376) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781587041621250719886) (lf 9372062984415078187066) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144046262788374702) (lf 7748542315054057996300) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1252030385236410391) (lf 3277179) (lf 7748542346939895201862) (lf 1252030385236410391)) (node (lf 8120639513) (lf 7600833263271384809500) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 738678859104550926) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 8781596013080202592270) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 87421577519247) (lf 1116978477548199964) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 8043618172535514284062) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 11007172644) (lf 6241869901) (lf 6241869901)) (node (lf 69827243729007) (lf 9002704744784033169430) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1417261) (lf 1117010363385823267) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 9150485876150976970798) (lf 58829979623499) (lf 58829979623499)) (node (lf 194620672196642) (lf 909835985037639750) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293463) (lf 137449289236506) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171471) (lf 3375457) (lf 108863597101106) (lf 1171471)) (node (lf 9002857885867424759972) (lf 6420178589958019465240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 9372081008709192351820) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 6124994650483552600078) (lf 16577896691) (lf 16577896691))) (node (node (lf 101165808427158) (lf 783705503086960656) (lf 9076897073632771997770) (lf 101165808427158)) (node (lf 67624193450011) (lf 8043618171436002656284) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 1098966829294845966) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812360920) (lf 738675003700232212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319057) (lf 783718698635870248) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 8855419026968287068190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1044926383820439590) (lf 14832738461) (lf 14832738461)) (node (lf 1056895) (lf 115458787917846) (lf 1056895) (lf 1056895))) (node (node (lf 11142112670088899641358) (lf 6198790635077291409424) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128657491853515) (lf 9298239972726016966702) (lf 128657491853515) (lf 128657491853515)) (node (lf 136355549880520) (lf 1157552661676752978) (lf 136355549880520) (lf 136355549880520)) (node (lf 3260709) (lf 9076743924857162055706) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11745239183) (lf 3342697) (lf 127556905664586) (lf 11745239183)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361361107) (lf 9372081028500401651824) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675407239156768852) (lf 9224110705267177717774) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404368998033204142090) (lf 774702701744513048) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1126004372998078618) (lf 9372026939125384740892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 115459526115348) (lf 16711884953) (lf 16711884953)) (node (lf 13946297033705294348346) (lf 1098969576328445972) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 30239724216359) (lf 819754092724666420) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 8855274917277769089064) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 14093533217) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 9076707893861119770646) (lf 3293443) (lf 3293443))) (node (node (lf 3288719377) (lf 6198817656675055681552) (lf 3288719377) (lf 3288719377)) (node (lf 1810637) (lf 7379535399074901999670) (lf 1810637) (lf 1810637)) (node (lf 16175161549) (lf 6051171644292049518604) (lf 16175161549) (lf 16175161549)) (node (lf 3162419) (lf 97867541135396) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 145138219417616) (lf 3162439) (lf 9224281854147646013476) (lf 145138219417616)) (node (lf 1378133375436873762) (lf 8043564121643404345360) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131405666967751) (lf 8043699252721969889338) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438324271) (lf 108861046964236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 3277175) (lf 7453376416366379712562) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7526983236581629083676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1157552656979132428) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 9224173755661961019406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990895282853224602) (lf 1080947480969109528) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 7896017198347805163550) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356763) (lf 1157562553255018518) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372076526007534436538) (lf 1044946171204288532) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 101716168335525) (lf 963880277192015939) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 909824986230177825) (lf 1810649) (lf 1810649)) (node (lf 3440913) (lf 7748380193164053757978) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217805837) (lf 3162451) (lf 7453286337776762372134) (lf 42334217805837)) (node (lf 33538661720085) (lf 5829873772398985314328) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 8043744296414825070664) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 9076707888363561631756) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 3473789) (lf 8781695123058330501190) (lf 118208171548823)) (node (lf 16711622839) (lf 7600842270470639566876) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 9530515470) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 9076842997451894620174) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8191075032088930599054) (lf 756691601501478942) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 9371783745845017919518) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1098968479837356068) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889967) (lf 7748371183765775745046) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1351112876781576204) (lf 1144031961552699459) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829174300683) (lf 7896134300734210031662) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642313) (lf 1071965573770756166) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 9002812833374113513498) (lf 3490073) (lf 3490073)))) (node (node (node (lf 43432789811215) (lf 3490145) (lf 130853829984306) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 7600770210677578252312) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 9150666037728258162766) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 8559964868217642598414) (lf 16846348531) (lf 16846348531))) (node (node (lf 118759605141657) (lf 963849490866135056) (lf 9076897090125446414440) (lf 118759605141657)) (node (lf 103916399648923) (lf 9371783744745506291740) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 84664610144276) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 891797393312530452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351717) (lf 1080956277062172707) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 9372026940224896368670) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1157562554328760358) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 135249997512726) (lf 2105599) (lf 2105599))) (node (node (lf 131403519221927) (lf 7526956208386795044880) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458444) (lf 9372080992216517935150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621220008) (lf 1126015366369067090) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211559) (lf 9224443978236673507354) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13892837519) (lf 3285391) (lf 137452510462026) (lf 13892837519)) (node (lf 101717107957927) (lf 9371765728147973521432) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055538430163) (lf 134151224172660) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028083) (lf 9076545759876487626766) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 120409073901723) (lf 810731500307120152) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107771) (lf 6715371534432717832222) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 137449758998548) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067229403) (lf 13556596756) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 100617059377319) (lf 1116991671687872547) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295867593) (lf 7600959370658021179432) (lf 14295867593) (lf 14295867593)) (node (lf 17114587295) (lf 15570575464) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 9224443976037650251798) (lf 3416479) (lf 3416479))) (node (node (lf 3288670225) (lf 7379409277394614468624) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139655) (lf 9371864823832450269238) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517069) (lf 7453124193896525578252) (lf 16980517069) (lf 16980517069)) (node (lf 3326259) (lf 127554355527716) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 1237135) (lf 3391803) (lf 7453286336677250744356) (lf 1237135)) (node (lf 16174686383) (lf 6346436645261274316816) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 9371900852629469298742) (lf 52232104534031) (lf 52232104534031)) (node (lf 138554573144236) (lf 891789696731086860) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1140973581) (lf 3457393) (lf 137453047332946) (lf 1140973581)) (node (lf 105015642841255) (lf 7896134288639582126104) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045651) (lf 1157507577001721868) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028021) (lf 115458251046926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119859250970779) (lf 900803493189935128) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107757) (lf 9371702681051725103134) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 17248206870) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578857147) (lf 16509747220) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1384489) (lf 963870381587324982) (lf 1384489) (lf 1384489)) (node (lf 1736908) (lf 9298140890235679752232) (lf 1736908) (lf 1736908)) (node (lf 761945) (lf 16375513121) (lf 761945) (lf 761945)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 9224471005331995918372) (lf 1006739467)) (node (lf 102266796671155) (lf 7600959357463881646096) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439694991) (lf 8855419042361449857082) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735787) (lf 134149814779916) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243039680132481045) (lf 3424633) (lf 9002920932959310135346) (lf 1243039680132481045)) (node (lf 3825655849) (lf 8855148809891132719132) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 1125988426924900364) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684412239320891446) (lf 9076689875064563744782) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52228882915351) (lf 1143997876691820568) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 8043600158137004769310) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 909815645750247450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 1108019656671526932) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 128105521160357) (lf 1080977167783411747) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399367) (lf 9150404811357684154414) (lf 14027399367) (lf 14027399367)) (node (lf 2105561) (lf 1157552659529269298) (lf 2105561) (lf 2105561)) (node (lf 3195157) (lf 108861986488346) (lf 3195157) (lf 3195157)))) (node (node (node (lf 112711552868493) (lf 3342675) (lf 8781559997477323096102) (lf 112711552868493)) (node (lf 134702591025331) (lf 6862891440528599253016) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 9298276015816687157320) (lf 5436448841) (lf 5436448841)) (node (lf 16175194321) (lf 801718802353127438) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429905047) (lf 3506559) (lf 8781695125257353756746) (lf 14429905047)) (node (lf 16711622825) (lf 7896026204447548293148) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 909815644944941070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393817) (lf 9224470993237368012814) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270367) (lf 837756396606275614) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 7896134291938117009438) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 11141390374) (lf 14832853197) (lf 14832853197)) (node (lf 140204310388927) (lf 8560036930209727168534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12684992677) (lf 1135043453861691427) (lf 12684992677) (lf 12684992677)) (node (lf 99740291233317385788735498) (lf 9371873826633658515502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361844068098088) (lf 1071967772794011722) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440925) (lf 9002902905366661087258) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43433863667727) (lf 3228003) (lf 115462009143366) (lf 43433863667727)) (node (lf 34638307680295) (lf 6420223625954293252120) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 9372026969911710318676) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 7453178238191565750286) (lf 16309182643) (lf 16309182643))) (node (node (lf 50029725442059) (lf 1134986279256612880) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001528610971) (lf 9371864809538799108124) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 1318932) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 1125984577425457172) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 963865983540641827) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 8855220874082240544808) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 13288128545) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 9224173760060007530518) (lf 3187075) (lf 3187075))) (node (node (lf 1071953480082833550) (lf 6198808649475800924176) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832738507) (lf 9371864822732938641460) (lf 14832738507) (lf 14832738507)) (node (lf 1630370142700265546) (lf 1157562558757945448) (lf 1630370142700265546) (lf 1630370142700265546)) (node (lf 3391789) (lf 6567788577942053109796) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1630359) (lf 3375425) (lf 7453376408669798318116) (lf 1630359)) (node (lf 11879653521) (lf 7600833256674315042832) (lf 11879653521) (lf 11879653521)) (node (lf 61028197523471) (lf 9372026953419035902006) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 9002704739286475030540) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 3178869) (lf 137454523727976) (lf 5436219409)) (node (lf 135801968418983) (lf 6198817663272125448220) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262711230484) (lf 9395511308) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135043461982863540) (lf 135249460641806) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 51129237069837) (lf 927825091357073432) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 6715398556030482104350) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 909815645481811990) (lf 138003542139091) (lf 138003542139091)) (node (lf 138005018534075) (lf 1044932977064558612) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 57727112241189) (lf 1144014369366499382) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468216364308684866) (lf 9372062974519473537064) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1056849) (lf 16510099574) (lf 1056849) (lf 1056849)) (node (lf 3260681) (lf 8781388854094412939290) (lf 3260681) (lf 3260681)))) (node (node (node (lf 5033287691) (lf 3293515) (lf 111061815083046) (lf 5033287691)) (node (lf 1482805) (lf 7896125277042280857616) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 9298239979323086733370) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 9002812825677532119052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47830836387863) (lf 3187075) (lf 9224443991430813040690) (lf 47830836387863)) (node (lf 8120639541) (lf 6862945485923151052828) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 725162012908371982) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 9076707889463073259534) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798358) (lf 954848888546943004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 7600896314765679738910) (lf 4228243487) (lf 4228243487)) (node (lf 9224362949183415074970) (lf 1107974029354909722) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980598973) (lf 84672461881366) (lf 16980598973) (lf 16980598973))) (node (node (lf 1044936279962468516) (lf 981901273039798307) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143177) (lf 9371783754641110941742) (lf 15638143177) (lf 15638143177)) (node (lf 9445732885817342951584) (lf 1157562555134066738) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162391) (lf 130852219371546) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112161729937549) (lf 3359067) (lf 8781596026274342125606) (lf 112161729937549)) (node (lf 134702591025317) (lf 7895909108658213191704) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 9371927886321861476428) (lf 5436416017) (lf 5436416017)) (node (lf 16175145169) (lf 1098956382188765198) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825410069) (lf 711647908310794256) (lf 9003083075740035301450) (lf 3825410069)) (node (lf 67624059232307) (lf 7527109337371195686940) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002144061472918) (lf 1157552657113350158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554793) (lf 747680004065902612) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319071) (lf 963857187447791646) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 9371873817837565493278) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 909818394999078950) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 97866601611286) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26941189316623) (lf 1144052852273938499) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398221003) (lf 9150566940944269787182) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803241) (lf 1107996569813041226) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 9076707896060143026202) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9961593105864873607183) (lf 3178857) (lf 135253218738246) (lf 9961593105864873607183)) (node (lf 65424633258007) (lf 8043555118842196099096) (lf 65424633258007) (lf 65424633258007)) (node (lf 1522266157846519874) (lf 9298276025712291807322) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727597867061) (lf 7453223274187839537166) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738740763) (lf 711652308504789016) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 9150566931048665137180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 108862456250388) (lf 14564368537) (lf 14564368537)) (node (lf 67627146502203) (lf 1125990074983677972) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12080971941) (lf 1116988373153112110) (lf 12080971941) (lf 12080971941)) (node (lf 1450145) (lf 9371765736944066543656) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 13557309514) (lf 17114587355) (lf 17114587355)) (node (lf 3252619) (lf 8560199059796312801302) (lf 3252619) (lf 3252619))) (node (node (lf 1450033) (lf 7600761199080276983824) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 9371927873127721943092) (lf 13758980237) (lf 13758980237)) (node (lf 16846282987) (lf 1126035157578367094) (lf 16846282987) (lf 16846282987)) (node (lf 3359023) (lf 8781397866791225835556) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 4899151889) (lf 3506497) (lf 8781559996377811468324) (lf 4899151889)) (node (lf 32439284441139) (lf 7600842263873569800208) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 8855337977568157040698) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 91268860657676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845490254913678) (lf 3342709) (lf 135256305746036) (lf 936845490254913678)) (node (lf 135801968320663) (lf 6715326497336932417564) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449557) (lf 909815644810723340) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982617780) (lf 8560090969007209201678) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 103914386186381) (lf 963853888912908312) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 8043564129339985739806) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 1157559254720086038) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372081034555501002938) (lf 1044943972181000212) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7046766629) (lf 1116994970222805027) (lf 7046766629) (lf 7046766629)) (node (lf 13893181639) (lf 9372026947921477763116) (lf 13893181639) (lf 13893181639)) (node (lf 1827025) (lf 16778272890) (lf 1827025) (lf 1827025)) (node (lf 3244301) (lf 91269800181786) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3457357) (lf 134151559610406) (lf 24740957921293)) (node (lf 64324987412501) (lf 9150512881256066826256) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297806) (lf 8855365006862502707272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913600174) (lf 8560199054298754662412) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1252047977422454807) (lf 3375485) (lf 8560199086184591867974) (lf 1252047977422454807)) (node (lf 12416639157) (lf 8043555121041219354652) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 747686058359308302) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310192311) (lf 9224317870850037137422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 105014032031895) (lf 1116978477548462108) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 8855274911780210950174) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 11006910500) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 6125057705276382412822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 26941055082509) (lf 1117010363385823299) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829040082955) (lf 9298059828740921819182) (lf 58829040082955) (lf 58829040082955)) (node (lf 1990891) (lf 1157536168196784198) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 7305712378589747757082) (lf 3326231) (lf 3326231)))) (node (node (node (lf 25839664226315) (lf 3408225) (lf 111062620389426) (lf 25839664226315)) (node (lf 1098981675520925874) (lf 6641539518842936737816) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16174948559) (lf 8855401038958056620110) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 82472901722126) (lf 16846332147) (lf 16846332147))) (node (node (lf 118757994471574) (lf 900799095143424016) (lf 9224471026222716846154) (lf 118757994471574)) (node (lf 67623924949019) (lf 8855274910680699322396) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 1157559254183215118) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 747682203089190932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 810740296400142376) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 9150566932148176764958) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1157552658723962918) (lf 16980353181) (lf 16980353181)) (node (lf 1056893) (lf 127553416003606) (lf 1056893) (lf 1056893))) (node (node (lf 11142328850567662002190) (lf 6346364587667236257808) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 128657491869899) (lf 9372026949020989390894) (lf 128657491869899) (lf 128657491869899)) (node (lf 136355549880488) (lf 1157559258746617938) (lf 136355549880488) (lf 136355549880488)) (node (lf 3309861) (lf 9224317877447106904090) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13892722831) (lf 3457387) (lf 130855440597066) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 7600869289869380583448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089990970954121427) (lf 9372081032898448162936) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675407239156768820) (lf 91268994875406) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404369013426501148682) (lf 783709901133471768) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124085) (lf 9372080982320913285148) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 141302814277652) (lf 1794139) (lf 1794139)) (node (lf 13946306040904549089338) (lf 1125991174495322132) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1324083581899038754) (lf 918833285130903604) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 581699) (lf 9150422822457658785832) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 14094180434) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 9224281846451064619030) (lf 3318163) (lf 3318163))) (node (node (lf 7583703087) (lf 6346391609265000529936) (lf 7583703087) (lf 7583703087)) (node (lf 14832738445) (lf 8043618185729653817398) (lf 14832738445) (lf 14832738445)) (node (lf 16175161517) (lf 78074720927756) (lf 16175161517) (lf 16175161517)) (node (lf 3195187) (lf 108862657576996) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 145140366901264) (lf 3211591) (lf 8560235096289913225252) (lf 145140366901264)) (node (lf 102816619602099) (lf 8855220860888101011472) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858267791) (lf 9371864826031473524794) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 111060070252556) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 3309943) (lf 9002902918560800620594) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7600770212876601507868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 1071945231396356108) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440148023) (lf 7453376396575170412558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 1116976278524944408) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 10335035418) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1071967769371164692) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402149) (lf 1117002666804314147) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416071) (lf 7600878309163263246382) (lf 5436416071) (lf 5436416071)) (node (lf 1810641) (lf 909824992068845618) (lf 1810641) (lf 1810641)) (node (lf 3457297) (lf 8781397861293667696666) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9887797112474236461066) (lf 3195219) (lf 7748434242956652068902) (lf 9887797112474236461066)) (node (lf 64325524299813) (lf 6198808653873847435288) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 9298122893429356281928) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323012656) (lf 9076842996352382992396) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 118209782161559) (lf 3506557) (lf 9076897071433748742214) (lf 118209782161559)) (node (lf 12416622761) (lf 8043564128240474112028) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 17248141326) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371592886) (lf 9224416950041839468558) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191210140627843104918) (lf 783713199668355102) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 7600959365160463040542) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1157559255659610148) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889951) (lf 9224110709665224228886) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11068316686594672459788) (lf 1117012562409111587) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829979607051) (lf 8043708253324154880046) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642281) (lf 1107994370789785670) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244315) (lf 9076599809669085937690) (lf 3244315) (lf 3244315)))) (node (node (node (lf 43433863553039) (lf 3514795) (lf 134152364916786) (lf 43433863553039)) (node (lf 1499191) (lf 7895918115857467949080) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 9298239990318203011150) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 9002686725987477143566) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 963849490866397200) (lf 9224471042715391262824) (lf 1269787)) (node (lf 138001394393267) (lf 7600959364060951412764) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 84671052595220) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 945840589646282772) (lf 2056315) (lf 2056315))) (node (node (lf 10773132750418941878306) (lf 1116985074618007587) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105535) (lf 9372080983420424912926) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 11945787425) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 137449020801046) (lf 2105597) (lf 2105597))) (node (node (lf 131404458746023) (lf 7600743184681767469072) (lf 131404458746023) (lf 131404458746023)) (node (lf 1495245659191222284) (lf 7896026217641687826484) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1925227) (lf 1157562557281550418) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 9076897047244492931098) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13892968591) (lf 3342703) (lf 127557442535506) (lf 13892968591)) (node (lf 101717107957911) (lf 8043618169236979400728) (lf 101717107957911) (lf 101717107957911)) (node (lf 133055538446547) (lf 725157614727577612) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641320629) (lf 9224119712466432475150) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 102265185861787) (lf 819738698689306648) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094074925) (lf 6862945487022662680606) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 747686058896179222) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067229371) (lf 14093533204) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 11745435815) (lf 1116991671687995444) (lf 11745435815) (lf 11745435815)) (node (lf 14228750536) (lf 7896107275837910876200) (lf 14228750536) (lf 14228750536)) (node (lf 9371950412022486253726) (lf 15570313320) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3449251) (lf 9224470997635414523926) (lf 3449251) (lf 3449251))) (node (node (lf 7583703081) (lf 7526983229984559317008) (lf 7583703081) (lf 7583703081)) (node (lf 44535523106831) (lf 7896134305132256542774) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517037) (lf 8559928838321111941132) (lf 16980517037) (lf 16980517037)) (node (lf 3391797) (lf 130852890460196) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1368207) (lf 3473723) (lf 7748434241857140441124) (lf 1368207)) (node (lf 11879686313) (lf 6420223621556246741008) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 9298140897932261146678) (lf 61028197556239) (lf 61028197556239)) (node (lf 131957100478636) (lf 909804095509004300) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 3288473615) (lf 3482023) (lf 130857453863016) (lf 3288473615)) (node (lf 105015642841239) (lf 9371909843336049639448) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995624981) (lf 725164211797442572) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641074869) (lf 127552879132686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1286173) (lf 900803493190197272) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 6862963501421172195358) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961290) (lf 1157522970835828758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578791643) (lf 16778215444) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 26940786663461) (lf 1116992771199516707) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 9371927866530652176424) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 16375881844) (lf 761937) (lf 761937)) (node (lf 3178761) (lf 7453223280784909303834) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1812045835) (lf 3457353) (lf 9224480012531250675748) (lf 1812045835)) (node (lf 133053122248883) (lf 7896107262643771342864) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405532717199) (lf 9150566947541339553850) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 135249326424076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039680132513813) (lf 3449251) (lf 9076707909254282559538) (lf 1243039680132513813)) (node (lf 3825655833) (lf 9150296715071022415900) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 1157562552583929868) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537855774774) (lf 7748542316153569624078) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870927) (lf 1143997876692082712) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 9371765731446508404766) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 1044919782924886042) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 1126034055449444372) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 828759099802173604) (lf 1117005965339246659) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14564270279) (lf 9297978763947629002798) (lf 14564270279) (lf 14564270279)) (node (lf 1777825) (lf 1157559256599134258) (lf 1777825) (lf 1777825)) (node (lf 3227925) (lf 111061009776666) (lf 3227925) (lf 3227925)))) (node (node (node (lf 112711552966797) (lf 3391829) (lf 9002920926362240368678) (lf 112711552966797)) (node (lf 103915996995749) (lf 7379400274593406222360) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965261) (lf 9372062992111659581512) (lf 7583965261) (lf 7583965261)) (node (lf 16175194289) (lf 891790796242714638) (lf 16175194289) (lf 16175194289))) (node (node (lf 963870386419859607) (lf 3539327) (lf 9003056054142271029322) (lf 963870386419859607)) (node (lf 16711622809) (lf 8043600157037493141532) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1157536164438687758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 9224480000436622770190) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270365) (lf 927828389891694622) (lf 270365) (lf 270365)) (node (lf 9371806279240076607646) (lf 8043708244528061857822) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 17248337958) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106334) (lf 8781397859094644441110) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11611185293) (lf 1144050653250650147) (lf 11611185293) (lf 11611185293)) (node (lf 120410416455883) (lf 9150548926545760272430) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445551554600) (lf 1157555959674814538) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473693) (lf 9224263834251578359834) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9961448981879765196810) (lf 3260771) (lf 127556637229126) (lf 9961448981879765196810)) (node (lf 65425170161715) (lf 6715371531134182948888) (lf 65425170161715) (lf 65425170161715)) (node (lf 12470404365078758056002) (lf 9372026971011221946454) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9224480056519836713138) (lf 7748326143371455447054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 50031738724379) (lf 702645107102547992) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001260109979) (lf 8043708243428550230044) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384921) (lf 1056788) (lf 14564384921) (lf 14564384921)) (node (lf 69827243630683) (lf 747687700647411732) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 98967590600869) (lf 963865983540813870) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 9150368779262130241576) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 13288874054) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 7453376400973216923670) (lf 3195139) (lf 3195139))) (node (node (lf 1071961176731410574) (lf 6420169578360718196752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1679563) (lf 8855364995867386429492) (lf 1679563) (lf 1679563)) (node (lf 1958123) (lf 1108019659557224564) (lf 1958123) (lf 1958123)) (node (lf 3457325) (lf 7305658340891777351716) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1630375) (lf 3408193) (lf 8781541981979301953572) (lf 1630375)) (node (lf 16174686377) (lf 7895981161854204739600) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330831) (lf 9372062982216054931510) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574827) (lf 90169349013516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 82209907429036952849072140) (lf 3195253) (lf 134156391448686) (lf 82209907429036952849072140)) (node (lf 135801968418967) (lf 6346391615862070296604) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368595) (lf 10805673996) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618382004) (lf 137448483930126) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 85837127663781805736280084) (lf 954846689523687448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 6862972508620426952734) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 945844442500841494) (lf 121510733439131) (lf 121510733439131)) (node (lf 138004481663163) (lf 1107983372787269652) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3288670247) (lf 900822184887795747) (lf 3288670247) (lf 3288670247)) (node (lf 1468220762355195970) (lf 9372080988917983051816) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 106390194915959185433296928) (lf 17248993398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293449) (lf 9002749782979330211866) (lf 3293449) (lf 3293449)))) (node (node (node (lf 5033385995) (lf 3342667) (lf 115459861659686) (lf 5033385995)) (node (lf 33538661834789) (lf 9371864802941729341456) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297862) (lf 9372026955618059157562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 7453376395475658784780) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47832447000599) (lf 3219847) (lf 9224471013028577312818) (lf 47832447000599)) (node (lf 3825541145) (lf 8043537106642709839900) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 1157507577135939598) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672183) (lf 9224281842053018107918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798350) (lf 963856087936163868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 7822257243650597011486) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956382669815962) (lf 747687708901818404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 6567734527049943171094) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044936280432255142) (lf 1080980466318344227) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044953874766045382) (lf 7600959373956556062766) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 876611) (lf 909835981346619425) (lf 876611) (lf 876611)) (node (lf 3211543) (lf 134150754304026) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112161730035853) (lf 3490139) (lf 9076743931454231822374) (lf 112161730035853)) (node (lf 134702859460773) (lf 8043483061248158040088) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965201) (lf 9372026965513663807564) (lf 7583965201) (lf 7583965201)) (node (lf 132506789224625) (lf 1107963581577723918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 711647910458277904) (lf 9076870052035007725642) (lf 5972893717)) (node (lf 67624059232283) (lf 7600896313666168111132) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798001593970114710) (lf 1071945231530573838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 10066509844) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319069) (lf 1116979577060089886) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 1157536166049300518) (lf 14832803997) (lf 14832803997)) (node (lf 9445881518900173848766) (lf 108861718052886) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 34637770711055) (lf 5756068777307456864272) (lf 34637770711055) (lf 34637770711055)) (node (lf 119860593524939) (lf 9371927869829187059758) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 1157560357721391178) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178789) (lf 9224281848650087874586) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9961593105864873598986) (lf 3211625) (lf 137452242026566) (lf 9961593105864873598986)) (node (lf 34638307581975) (lf 7379481339386699038744) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410953392339) (lf 9372063002007264231514) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 8560027918612425900046) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738707979) (lf 756688302966595608) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004373065261210) (lf 9298140883638609985564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 141300532297748) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445885018) (lf 11140382740) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12081004709) (lf 1144009971319816227) (lf 12081004709) (lf 12081004709)) (node (lf 2105521) (lf 7379535391378320605224) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 13557047370) (lf 14967070879) (lf 14967070879)) (node (lf 3260675) (lf 8781559988681230073878) (lf 3260675) (lf 3260675))) (node (node (lf 3288719405) (lf 7895909104260166680592) (lf 3288719405) (lf 3288719405)) (node (lf 1712333) (lf 9372026952319524274228) (lf 1712333) (lf 1712333)) (node (lf 16040943819) (lf 1157562559697469558) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 9002758795676143108132) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 4899282961) (lf 3522881) (lf 9002920925262728740900) (lf 4899282961)) (node (lf 1378131176279400482) (lf 7822203192758487072784) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 131405666967755) (lf 9150485882748046737466) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 7453232280287582666764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913676) (lf 3211639) (lf 137455329034356) (lf 936845490254913676)) (node (lf 7010591510958326464662) (lf 6862900449926877265948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482325) (lf 945844441829752844) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 9002812826777043746830) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 981868287690563608) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 8855220868584682405918) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 1107974029086474262) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034554964132026) (lf 1126008766681628692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 89464347826477860678582308) (lf 927851479636181027) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430052551) (lf 9372080991117006307372) (lf 14430052551) (lf 14430052551)) (node (lf 2105567) (lf 17249026170) (lf 2105567) (lf 2105567)) (node (lf 3211535) (lf 7305658335394219212826) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42333143965709) (lf 3490125) (lf 135251071254566) (lf 42333143965709)) (node (lf 31339638464533) (lf 9372026932528314974224) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 9150512912042392404040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788145326) (lf 8781559983183671934988) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1252047979033067543) (lf 3391869) (lf 9002920943954426413126) (lf 1252047979033067543)) (node (lf 12416639145) (lf 9297933718055750565916) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 9529729038) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822294) (lf 8781695092272004923406) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 122606218076311) (lf 1134992876326379548) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 9150422816960100646942) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 17248321572) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634616894) (lf 90170020102166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33538124849165) (lf 1135024762163740707) (lf 33538124849165) (lf 33538124849165)) (node (lf 58829979639883) (lf 9371846805035894243374) (lf 58829979639883) (lf 58829979639883)) (node (lf 1982698) (lf 945864784204152902) (lf 1982698) (lf 1982698)) (node (lf 3408153) (lf 7748434236359582302234) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43431850270731) (lf 3440993) (lf 115460666966066) (lf 43431850270731)) (node (lf 1098979476296319140) (lf 6862900447727854010392) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027448465) (lf 9150548944137946316878) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 6567716508253387145230) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878685320454294) (lf 927820693310300176) (lf 9224480033421971603530) (lf 972878685320454294)) (node (lf 11584834534455804051482) (lf 9150422815860589019164) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 1107974028549603342) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 10334978068) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 954855485616750627) (lf 319523) (lf 319523)) (node (lf 1564857) (lf 9298140884738121613342) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1157559255793827878) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 130851950936086) (lf 1056889) (lf 1056889))) (node (node (lf 91277957943850287122137102) (lf 6420151563962208682000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 9298276001523035996206) (lf 1679437) (lf 1679437)) (node (lf 131957033337000) (lf 1108000967859552338) (lf 131957033337000) (lf 131957033337000)) (node (lf 3326245) (lf 9003056027753991962650) (lf 3326245) (lf 3326245)))) (node (node (node (lf 113810124972175) (lf 3211631) (lf 134153975529546) (lf 113810124972175)) (node (lf 93696104730989123407855654) (lf 7896017195049270280216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119861130461395) (lf 88520082333708) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675405039931916340) (lf 7453232281387094294542) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102815008792731) (lf 783709902542848024) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 6346436652957855711262) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978131) (lf 141303619682324) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140467) (lf 11945787412) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1324087979945549858) (lf 963869282075574307) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 614467) (lf 9297996775047603634216) (lf 614467) (lf 614467)) (node (lf 17114587343) (lf 17248698450) (lf 17114587343) (lf 17114587343)) (node (lf 3326211) (lf 9224317875248083648534) (lf 3326211) (lf 3326211))) (node (node (lf 3288703017) (lf 6715326490739862650896) (lf 3288703017) (lf 3288703017)) (node (lf 1679501) (lf 9297996782744185028662) (lf 1679501) (lf 1679501)) (node (lf 16980467917) (lf 6567680478356856487948) (lf 16980467917) (lf 16980467917)) (node (lf 3277107) (lf 111061680865316) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 145140367032336) (lf 3227975) (lf 9076743930354720194596) (lf 145140367032336)) (node (lf 133602945179827) (lf 7896026197850478526480) (lf 133602945179827) (lf 133602945179827)) (node (lf 122609439695047) (lf 8043708259921224646714) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503521126143666798638) (lf 115458116829196) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801187861) (lf 3342711) (lf 7748542335944778924082) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7822131141761518780444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 1098966829160628236) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 7748524301755060109326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 1116976278525206552) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 6863008537417445982238) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 10805788698) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 1098989367538040852) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 128104984289447) (lf 1117002666804314179) (lf 128104984289447) (lf 128104984289447)) (node (lf 5973286983) (lf 7822239238048180518958) (lf 5973286983) (lf 5973286983)) (node (lf 2105565) (lf 909824989921361970) (lf 2105565) (lf 2105565)) (node (lf 3490065) (lf 9002758790178584969242) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9887797121270329483274) (lf 3227987) (lf 7453376409769309945894) (lf 9887797121270329483274)) (node (lf 64324987297813) (lf 6346382606463792283672) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 9371909869724328706120) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991730552880) (lf 9224470992137856385036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282224791) (lf 3539325) (lf 8560235117180634153034) (lf 12282224791)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 801729253887852558) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280234678) (lf 9076870019049658892302) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8191210140627843104910) (lf 783713201077731358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1107975679092113444) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824415) (lf 91269531746326) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318390243469) (lf 1117012562409111619) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 8855364992568851546158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129453998121) (lf 945866983227408458) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277083) (lf 9224173762259030786074) (lf 3277083) (lf 3277083)))) (node (node (node (lf 25840603750411) (lf 3539297) (lf 135251876560946) (lf 25840603750411)) (node (lf 31339772796967) (lf 8043492068447412797464) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 9372026966613175435342) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 9076473702282449567758) (lf 16577880243) (lf 16577880243))) (node (node (lf 17044376608779) (lf 1080943082922598416) (lf 9224480049914646020200) (lf 17044376608779)) (node (lf 138001394393243) (lf 8043681221830785957916) (lf 138001394393243) (lf 138001394393243)) (node (lf 103972048106303450790821912) (lf 90170758299668) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827377979483) (lf 1044919782924828692) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315075283132653602) (lf 1116985074618228776) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548473) (lf 6715398561528040243240) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 11946696754) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 7453286328980669349910) (lf 2105593) (lf 2105593))) (node (node (lf 131403384938639) (lf 7895891089861657165840) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432139) (lf 9371765743541136310324) (lf 14027432139) (lf 14027432139)) (node (lf 8255299691) (lf 1157555961688080488) (lf 8255299691) (lf 8255299691)) (node (lf 3309863) (lf 9224470999834437779482) (lf 3309863) (lf 3309863)))) (node (node (node (lf 113811198828687) (lf 3375473) (lf 130855977467986) (lf 113811198828687)) (node (lf 135802102669491) (lf 7896107267041817853976) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 88520081440780) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 97866064740366) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119857371906203) (lf 819738699561877528) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074909) (lf 7895963155152276619294) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 1157516373765963798) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067163867) (lf 15570108436) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12282306727) (lf 927841584031383587) (lf 12282306727) (lf 12282306727)) (node (lf 14228750536) (lf 9371864816135868874792) (lf 14228750536) (lf 14228750536)) (node (lf 778333) (lf 17248878696) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 9224480004834669281302) (lf 3482023) (lf 3482023))) (node (node (lf 7583703057) (lf 7600770206279531741200) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534087) (lf 9150512902146787754038) (lf 52232104534087) (lf 52232104534087)) (node (lf 16174915757) (lf 9076437672385918910476) (lf 16174915757) (lf 16174915757)) (node (lf 3359031) (lf 134151425392676) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d742f48b270cd21d6c2f5876107ee182c07c8bfa90c71d7c2da875d0bd2111c593868b0bd61d6c6078761181a167c2cb836f06ca07248f0860b06f6124c5fc85250b7630243b4cde51b8613fc6e944478eb61d7c2da86b90bd6179c2ee898b181e1d74608898d23d6111c3358c0523da479c6f18ddf0b6630044318769112e001400486a71a26129c6dc51e78eb61d74608875f181e111c3358c0523d61d8460685bd0b762db48f38bf8a3db1d843af875d0baa174c8f3c16506f6182a223c4470ec21d7469e4447a3d616d43ad875f181e1d84606875d18221d442cf837106ca04745648541060e1c9c45b877b1102362434591e706f6182c5fd8165088e2db40fe85bd0c8147ae2da875b0ebe303c3ae8c1117be1a348f4c66d1b11479e3ad875f181e1d846068bf90ba616ec6bf4d3d838e0fdc3054b278eb61d7c607875d18220dac1b2825b17be19b469e8cf70462089c6d340f98eb61d8460684470eba304429e80310ebe303c3a8859f06e20dac1b2868d04a2479c5648041023628840a581ff045603e407b91dd18122c9c53d855f09ba163c42c877f0f3a2214047863d00a630028f3c53d0ea20d941ae8147060e1c9c45e87810f92044406e91e585de08aa8f1c8ad10c147863ad875f181e1d74608876106de0d940e486050c1616d42e9837b0d16477e602866b1b1130063ad8761181a16a42cb836f06ba18340f384351752185c60051dd8b4a0dc41b580daa3b7047456451d98cc60b9c11551d786ee00b41e051118cb244428eac7610eba179c301484188da1dbe001884110f61dba8e9c2e701f9457e00f87d90f0f22b43c347e18fc2457c1c751d186de0d74007800903c1473e1b7835d001600140f051cd847e058a8e5c75b0aee16b28e4c5cd0db5471e1038165034d2ade8e382fb05ee2ada8e3cab1060a2b628d6c5970eb646b28e2c14f0235470e2c787371182214a8e0c14f061a0ccc1b951bf967a149a529c05d00b6294a8dec4e9093146be229856b237246bc2d683c7237713a41c251b98a8615141c251b7878e10c28daca5b00b229c2407c80f06a546be22991af0b592cf623b84790cc214aa588cb3d00ba016c5884b3d967a01645d7519ba3360d4a8d9c6bd0d7219741cb84c6a363194c35c51af874e10c28d6c431086e17bc31951ab8cbe08a28d4c65b0d6d469e3c1885ea27705ec14b47afa2761eba8d2c77d1149468e40791a191721f928cfc17d03c1211e45c884690b71e0442d858ea33b0c140de47e98b2610c20dec53d037a0f743f4883790ba20da8cdc80d1183230c4605199915e1eba80dd0210a02406a8cbc1af232b003c1d747bd91321ef28c9c2e3050a4646331822aa31f174436d518d8bd2181a8c5c207062205940e4518982a245f42d28372a30f196c2db425382ca0c4412940d382a2034a3a0c1dd0e8218e28c2c14d02a229428c1cd631abe0dca8c0c7410c65351e6a28d4706e5219e43387ae99d333946748372a2ff054427880d8a2fb054406c4139829a0cdc09c517b80de207c8bcc8990f3145de39d86be9007230c40151758bda16da8b9c353110a221c40948b1913222c28b8c3a9073145be32f85b6a2db197c35d4839918620e28b5c7db02e945a643185b2a2cf1f743d8c87b0f612dd63b0875d0eb6318c30a8c5c96e7074465e4b6f8ec21d7c5ba8b6f0b762dca89ac65d2269459633185b69047214441147798fc211b43bc8844a2c71de43f051618fc20e448afc779104945763b48375103a0e42899c37922a91e5e457879682f3055c8998178a2b70dd40ab87610ebe174c2ea839b030a0e340ba87f7904621443ef47718fee1dc48acc76f0005455e1bc849f22ab0e442369129903a219e457883c9057226441547638ec6000a3ebc15722511d9624c8c048d1f1de43eb446b86f21d7c3ae85b310c2219c3b287710f9e21040b0846b045a11fc347515387d20e128a8c37908d54406001910102c51e8e45687a2a27f055c89f514f84d6127c8a1514d86f219b43358219228211aa421c851108545268a485b28ce30de4338914b8b6611ac8a4c867228f21ec42051458ec21d748a247db8b661f6c4578862a28b0f9c301514386f211b410d9141908621443fc513f83a205e289ec6610b6d44ee45787f4a27306340bb513782ae09ac88cc5b32232086a89ac75f0eb60dac1ae86b70d7212fc14b51338fb61da43fa821aa2630424053512fa1da1fd2896c2170fea1da43ed8176a25709a468c512984d6086a893c8670b6544963f99123915a1f3a890d11f223216ca88fc23304311e4e4568792a23b43bc415511b846a16cc10c911990ce445e43d87f68ed722643b551158d3e2f62889c69d18c144463af875d04961a3287ad0f5078920b6428882c971b00242174b898ec21d7c3ad8b8d171218545b3476d878620ac3b6910f8ed6000a87ad0f51055443687b8828a2171d7c3ad84bb0d6d44261bb85b2a20f05e487dd0fb0fb544163af875b12c225c434d896c8eeb16cc43487738eea1dcc001510386ee1d843ad8bcb179e184c1e251018f9e22b43b150ff872243f640e90fb8ed21d9e3b38002a1f3218c87bc8af103943d63b690f390ca16ca878c5b5097a11f2877c89910c943b645787da9b6b0dd41bb8db4a1d7055c6a350e982ae05e2873c159042d119e1bc8466a1cb0dbc1b5817b0351) (ReplayFast.packedGroup 6 0x1c603c81b9000a34143ad876100f2477454481b900e22d6c03a8c5f0aca01cc5ea832d0012001c57285b9000a014c3af8c71056613740a480310eba31cc3a8859f06e20dac1b2835d189e02ac34b80f90d920a5c45088a30f0a1dec3e587c3025e037408d8af30a8203846078c2f013208745f741b98b520dc41b7809480f31d6c3b08a3723ba2a2403c80f7802a310a03ec7610ebe174a03cc1b901ee1d6c3b08a370ebe31c48ee8a89056613740a4875d18e61d442cf837106d60d9443085b90482014c002800700fa317c221879d17aa01e45ad856508120d340fc8b95238e2fbc33680990d962bcc450811b0f0a037460244098eb61d7c3b08c7123ba2a2415984dd029200c43a8836b06ba023c3cd84090efa0ca43bf479d8eb61d7c3b08c7123ba2a2415984dd029200c43a8836b06ba07cc047879b08121df4193877f914a03e43648697053d01f6120800700a606e443085b90eb61d848ee8a89146e03dc3af8c71056613740a480310eba31cc3a8807b00fa2d6c5ea832d03e6102404785830892032c020813106f61f2c63287850cd6228436544098eb61d7c3b08c71056613740a4875d18e61d441b5879b0f3a1df43bf88a510261b2c1a9866d060a2fbc8e38b9484831d6c3b091dd151228dc0dc82410b520dbc1ae8c4d0812467c8d6440983721d6c3b08a370ebe31c48ee8a8909ba0524018875d18e61d4462f839717aa18dc02e81f319a2330c047840908021e74663877f07d22164020853d0b1d0e5e1b7835d233d09063b0875b0ebe165c1b8836f06d60d740068009001e05040d78b5b072e174c6338395015a317c02d8cae83731d6c3b08a3723ba090454440f78eb61d8451b80f7037109060098b8a81ef1d6c3b091dd151207e407b8b9483731d6c3b08a370ebe31c48ee8a890eba31cc1b7836b002a004c6218b8b10c216e462881a701ee2e5402681b90cd60dec63241b98eba1d6c3b08c73060a056c3af8c7123ba2a2415984dd00621d4436588a30ef61f940dc40f786d60dbc3ad876100262e2c62881a702b6005462188610b721d7c63882b309ba1d74639875101ee471c5f7866d0ffa0902628c7610eb6165c1b8835d000e002c0be8cab02822f5402c8b5a81ef1d743ad876118e6167c1b8836b06ca0c1c18082fb15e62fbc617811b238e03dc003817d16b632ac02c8bd495cb16a42d2836f06d606bc1d78ae4989f1d843ad85a50b2e0dac1ae84cd053e319c05780f8872f1d843ad85a906e20dbc1cb80951886005451b4c4d8eb61d842d4836f06e2025451b85970886112462f804107d210c23ffc8c30ffd312e4548c1d90ba1eea05ec0bd22f9303e18381128bb719b42ed47a19b4e355c1b5835d1a2a0a5c3d04c0d8f72229c42b4c098efe1e72602c7cb025d300646187ca97f71fd444bc8af112d085e0ac875f0eba1d6c32986b70d721a3424d825d045a11a48a0821697f31d7c3ad836b06ba0a5c14c865309861ada5f2c15722592ee63af875d0eb631d434e8c6896ff2f6c30b8c6296db0dbc1b5836506ba002c8c44ae58ec21d6c5448b8b0032310a564cdab225635623fec6cb0ffa22e44514a839b9613fc6f547a184d203e23c1c7830f4128be002809490c316a42d2836f06d6465a3c0c7610ebe06742ea4589853209ac07c42b190c216ca0fec029022316cc88e83c080831d7c3ad8c510ec2313c3ae860b008204448c585d516fe16f46bf41118eba1d6c3af8c5118a62f948f487610ebe1d7434685b50c0501063af875b18a21d7462980410cda2b245f240418eba1d8430581c70eb60dbc1b58041036207f45bf40418eba1d8430580310eb6313c3a885a90b2e0dbc1ae85b90c0647542f485eb02222b940208a2f029607fc227864111121e043cf808f00a6079c21a8bb900ba312a088c75b0eba314c3a8859f0b2e0d941ae81470a820c1c39388bd0f021f2408880dd05de14ac60e80e7189907f63ae87610c161d7c3ad8c5118a6313c3a882b103fa16f4541804115ca15041838b270e4e162445d8641110b1dfc4424a838ebe1d6c6288761189e16f40fe82b10ea216941b8836b145e113c32088830efa229436584dd01b62a0a564c75d06d61d8430581c706ca19a412d4827910e209a53dc1c70c09135632f86b8888f0dbc1b581ae81f303e43ad875f181e1d843ae8603088e135426c8c0506f62fe23b2c1ff089e19022edc3010e4d111e2ed87610eba03e430186050eb6167c1b883650eca111c56480470239111e223875b0ebe303c3ae8c110ea216941b8836b164e0acc06d8a7a8ecb1d6c3af8c0f0eba30442d2859f0cd219ac3b24b27860e150436587271146288645c88b68bb71d843ae80f90c061814223875b0ebe303c6068c110ea2167c1b88365164e2db415881fd0bb62fec36588a3114a1dec3be88b7110619042c3844f0e4e2884183804523b52fee3ad875f181e13748ee8a7a8bb72c9c07c87610eba180c223875b0ebe303c608866b180a0dec2ed8d7e964f1d843ae80f90c0a1d6c3af8c0f18220dac5ef85b70cca2c9a5efc6570b6d2c9e12991e917bd111e3ad8761181a1d7c60785bb17f203e43ae84470c060dec3ae875b18221d7c8ef8c0e90c7059412d44478ec21d7407c86030c0a1d6c606875f181e16ec5fc85bd16da0dac1b2837b0d161a5432c816504a103e643184470b6a)) (q (ReplayFast.packedGroup 6 0x11b25bdcac904d609cc6834b798fb605da2c4cd8f06de0d741b583651a8e16248c14b6d97022e0c2dd8b7a96bb1ccc3114a2f8ebe1d6c5174b5b8ec21d7c5e08bbf0b762eba58bcc590c2a3152517ca2f162e1a6c34c8ba0962f1d6c3af8a2f01f21a745e44877915e21da038c36b06ba0a6403880f890d721ac2d94af58eba03e45fa86df17ed2bce37586e500e52bc63ad8073179e1b945d64a1d8c26287402d8b1695cb187430b804090cb21948844adb82ae45aa50dcaab1406019450d4aab80b6017458a4a8b8b6643e41c64a89975e30e430a8c348f332c44512476b824201bc001876b0f3128e633f85b6946f15b43a74a2f974a44545e349cd88c6084404a49cb88a246da45bc4590a8a16b231fc7590c7d22960fa863c91431a242a6872e91071d7416086850dad04760a7811c90c30dcc12181c88fc3031c15f80da8f97197c23e47c9860e1c923ddc4e30ae2114c2d647a18bce18e23a8c147060600d40894371846608fc78441b9856613742c78c0d01a1035e27380d681b3196c3894073837201cc3ae875b06e216941b58365000e001406c8a8b0f7609543d0875117e208d40658d068f771d6c3ae837106d606e400285a501b22a2c00387c91022272c4e687610ebe0d743dd825d053e197c2ea85d30f9606141cd849b0fc221843e180cb19fd21860658d0a8fc3338467787c38fc205da3ddc75b0eba0dc41b581b9000a169406c8a8b0f9220443af8c110f861d7c3ad85a50b2e131c26686650d711d463ad875d06e20dac0dc80050b4a036454580070f9220442dc875f18ea165c1ae829718221d440578c69098e44d4266475189ba0acc0a4875101a2341c67f87bb04d6217445486c890231d843af87fd8752174a3cfccd5199a1b0c66c46958cba442a1cbc3e9009506e63ae875b037231241b885a90b4a0dbc1b5809514720e5c00680d9002a2a2a1cbc0410eba1d6c3af8c75037231242dd85a90b2e1a546668db9072e370c218840318c51a560dc807c872f1d6c3ae85a906de0dc404a8a3900821d7c63a81b9189216ec666808507020fa464d41b98ec216a40dc8395235a1d843af85a90b4a0dbc1ae83af233e17520dcc75b0eba06e451c8c630d2a0e5c8e7875d0eb6318c3b08bdb0c6e017466843978eba1d6c6318695037228e43b083710b4a165c1b5835d01b205045458b5d00b633440098637072e2e3a3bdc85d0f3d1a563ae875b00821d7c2d2859706de0d74306861717b607a45b681810016003c5458c1123661dea039c75d0eb61d7c63a80410ea219a43e485b923ba2a2c15984dd0d962294453888300e606e451c81ff089e18fc3068015002631245c7869518c60e5c40846958b52165c1ca843680e71a54018875d0eb61d7c63a866923ba2a2c15987c90b721d4426e86cb114a229c441879b0292010402987e5147201cc03a8bdb18c607d422086170c7d1f960ff844f011d1a563ae875b0ebe31d433491dd15160acc3e485b90ea2137436588a5114e1e6c0a4804106e2167c1b58365023a2bd43f28a3903fe113c3fe8053000e023c01a8037002a004c5cb8c5318922e3c8e3837b0d291ff6020875b0eba1f9451c81ff0ea21d7c63a866923ba2a2c15987c90b72137436588a5114e220c227863f0c1a16a42cb836f06ba1ff4006800b086e07a45bf48118c2e2f6a3fec7fd010a32ac0658cae8ffb32040658c848fcb0dc42d4836f012d1f2e3af875b0d6d1dee266877a8f931d6c3ae91dd15160dc42d485a506de1f246248861075e2e3c0048013012a28e23e4c75b0eba4774545875f18ea01041b885a906de16ec67a8015019628e45178d128f871af43bd47b98a82303c3dc87268ef71d743ad8bb90ef631a23dcc8bd0f6f21743e4479d8ca616da3bdc0af1a3103de07b8af115b603b455540f781ee2cec0718c2a855b34846cb82d51ac506f68b98640823701043af875b186616f45bc40f781ce03845ac40719aaa378c1358da480831d843ad859f06e20d940388041023a2bca020c0710eb61d842d4837106de0dac1b2835d037a02a404b9189146e2a2407b8041006e032c64040f78eb61d7c3b08c7106de0d741b2836b037a02a48c48a890b520dc40388097146e1d74639811b0cd631941bd80f682370ab43ad876106de0d741b2836b037a02a48c4811b15110ab62d480710eb61d7c3b08c7106de0d741b2836b037a02a48c48a89056613741b88097146e1d7463983070a82051c3a885a50b2e19a43be8727116e1dec42a88a30d8e1a5c2648c670946129464c808b0b1d06f60de877b0ec21d6c3ce8c650b520dbc1b88071012e28dc419875d18e61504156837b008200dc22483dc855b1d6c3b082ad18851e763ad8761116e1d7463983070a821d7c63887510cd61c9a156c75b0ec216a41b7837100e2025c51b85a506d6005406d8a88837b1d743ad876118e60c1c0a380710ebe31c42d4837106de1edc45182ad17de477454484dd0566034404d809718ca28dc00980151716310c3ce815b02ca2e5401a81f906f6010422481bc8f3b1d441b7836b06ca096c0d886690b721b2a156c75b0ebe1d8463887b7055a477454442ad855a051c26e809901a11e160a485410132303a26ac75f0eb60a3426a477f8ebe1d6c8d8477d8ebe1d7424986570d15102645387b8848320441a9411b819633da03cd1a306a5) (q (ReplayFast.packedGroup 6 0x1c4c19f8a3691870aec36b42a18806230a14ec2a106ae0a72461c8c3177144ee2498382a27306440bb512d89260e12895c4f50936445288fc2c50dad145e28685170b5944761d48380a23709cc43c5119892611e288ac66108f9444e20188230721442e11690e690cb0f044158864a2130e6c1be510390460e3a08bc0ff029e045c2d650ff891211a287cc26d198d43be1c28ddf88fe45426e5c2730171371e15988168e2f1cc438ac7170b6a1c526dcc18b02bd348622883809a3710041c84d1988020e2a685c27321d1341e8cc80b899ff1f341a94cf7a21a0f12529ca53113920263e6880899eb0f5c677c47f070933861c1838109c2152c2d64cd98bae174c1628cd589ca1b5a668c4f508d93336402880e998f08cc8734cc3873632be23f838299571a942e0817699370e841c74c858d8619da640ca530b6531d620183c1221a0e42639c381070a0e6c23f838f18e344a42344c6b819602dc3d8915898d31dcc172c7f921cd0b7e16f82e498cf0934632c19b02d9318e873809d08d1318611a90e698bf117404a42e585ca0dca2aac6f70b6d0c6e2aa831b0239317639f863087eb0fd41c24c59867a050262bc4031701314e06580a098a306540af4c4f84ba4762626c8430fa931262448235188711a48a090e69883072c61fc63b0c6900fe042910f0f2a00fa61ed12502c530ee44b86a4987317b44574c3784da2db2240cc110902163a61ac7ef0eed30ce1bc8002964f198c173822894a7210c2344a1da21a0f02461c3c107360f5c1c048b9a1ee0e3a457c6550b6d1ebe87387af016d22b639886a0914f140423648a588060e4244cc63d11232214429446b82aa11aa3bcc3790ef121861888860911b056488d48878bc2440a43dc61d143906e60a481b88f73051c3dc48758eaa2c9a10bc379042d21be0ac914c90db055c8a7486994a646d242ec75911491f263aa87c88bb71d5c2ed48518ebe472240cc2b72275202e3af918e8d971d5c36546c98eae1b22087c147021d044e0a381128e6f1d4c39b47398ea61ce2363c7570d8d1c863aa872082bf05540af438b86ea0e2a1c7c375071d05860aa816082bb05540ae408f8296023a320c7590c8103460a480d08e471d5439147278eaa1c9a38fc7550e3d1c963aa872487830ddc1e043c386ee0f0a1dfc377077d0f161bb83c48c7b1d6431e47eb90321faa3e6c85d0f99000e40580028ff7202c3fd47b590161ed23c8c80b0f211ece42887b28f5721443d5478f90a21e3a2f2c8870bc920d644388348fdf221c3f747e7910e1f9a424c8a7109120ce45c8832900b22e4402484d9186213242fc87b11211efe43d87be8f5321ec3d4479591321e5226fc8af09bd2166457886e8f1322bc3c44857915a223242ac8ad10d9179643a85e48b6721a42d9458f90be163a429c8590b1d212e42b858e902b21542c7481390a6163a26fc84b09bd0d4e40a83528eef204c1a940038eee000a427c7550aba1b7c29a884e88d30de4234446d86f211b2096c145025904be0a2812e985f056488f421982b208620bbc15702ed05d60ab817487230dd41c84131828a04c24e5c56b139528de3ad8a3691431d7445040d782a2035a3f2c14b0fc91d963ac8764985705548e64253857a094a5bacae516e9025e0a980968127054c049409182a6024204ac153012904660a78118828305340a0413d829a04f2328c7610ca1036e0a880da81ab054406a4c218bd6451236dc75f0db51d3e3ad874e8db31d7c36c46d78ebe1b5a36ac75f0da91b4e3af86d28277053409d413f829a04fa3a6c75b0e991d2e3ad874a8e931d6c3a447478eb61d1a397c75d0e5d27360a989cc902f0d4c2c791a7102d2036406835298230d4c40c881697ab04cc082487982ae44e221cc375093e2f52219c5b321de21e20f5c4390b2a10ca0f2c1e506b207aa607c1d1081a1daa5aec5df16b92f160e88bc4980b0dd46024c0d83aa21fc3f6c8c30fd9301e87b87d08deb0b5437a4c0582ae1f0a5ffc15922852f5627f915496f72f543af875b16f52ff63af875b008231842dd8c3897ef177c2f18dc681b31d743ad80d897e301043b0875d18421b8462e4befa1ee1fd21c6d0fd07192f6e2538390971f2e3c6ad4b239646016c50f4a359692016451a476b80561daa5eac75f0eb62f5488980f897ab1a6434f8bfe97931d7c3ae8c450dbe31025b6c6c30d4916fe3b08b6d0b7e17042de8c348b7f1d843af8c5b0b7e30da5e3c51f07a92efe5ce875f0eb62f1434d8bc0972b0dd41c88b838d4a208444dc87b1135058e0aa8162916721ec4594b7b96f631625b2c75f16c92db63b0875f16d92dbe5dd8d8e96cf1d7c5ca8b6e96cb2d945c18b670b762d825ddcd77093e35a210dc15904352076457881d17730dd41c647cf8b66478c3e74b878ebe1d6c0208c6f0b7a2e1a57acaf515e61d7407c8af50dc2301a5d9c7610eba010463586e1184923165d0881e909f141c39b884f10ba23125d7c37522c243a2544c7610eb62a225d6c75d0eb630fc61d86df18792e8644c8878972f056488c4b658ec21d7c5b24b958b7a305a5c7cdad04d2346a0bcc6e102f12e2e16a81788fe307543e6885d0fe12c5e3b0875b162e2eea5bdcbfd0d36315a564cb7b19fe2b241368d488b131ccc2c44b838b7a16fc5d94b6597a22d942e08bb097030dd487f4b7fa292) (ReplayFast.packedGroup 6 0x17743af875b01f21a5435b828d093635c46cb837721d6449c8a38d7702f313fc236411186ee13fc5bf40f9a3fa360c22388111afe01c42db85e91b2e097407c8d711b1e01c42db85e90bba167c2cb87331b121df488885251aee34dc27f8b87030a11aa07cc44700e216dc2f485dd10221d7c3ad8d7f0222373c6e886c30e66272407c411180e216dc2f485dd1b2e0ddc6c780f98ebe1d6c36187330d46271c44d912680e3111c007807080e70de48ee407180e62edc3ae87610b6a180c22391fd0ebe1d6c2cf859707ce2044038865f0cc619942928179022235646aa8d4f1ab63544361873309fe31ba038c75d0ec216d430183f707ce2edc0388ae507ae47f407c865b02f204446458d491a9e00a40ac886482f317845fb8dd082231d743b085b50c060f9c0fe8d7081f31d743b085b50c060fdc223881107ce01cc5db807115ca0f5c3af836b06ba0a6407c86150c3605e40888da11a9e370c13586c3181504465db84470eba1d842da860307ae01c41fb80f915ca186c1bb81fd191635240148159022107f61bb875d0ec216d430183f7176e01c457283d702ae16cc41683c10052324207cc36b06ba0a6407c41799ab2373c651815706ee07f2039c4471b1219640398bf90ca619545db8c5501f32ff407c4073801e111a038c447001e1d743b085b50c06111c0bc879f00e21a54223875b0b3e165c1f388110a4a2f3c3b4804190221d7c3ad8bd900820dbc1b5888680e31d7c3ad817917b20104223836f06d601c440888871bc501c63cf875f0eb605e45ec80410eba1d842da8603088e0dbc1b583e7102201cc03888878b7a06bc5b440738eb6167c2cb86590cca14945e7807315063752039c75f0eb62f64039866d0d862e646f2822115e11e7e3ad817912e21e7a0bcc36b06ba05e4330865b0cc60a643cf8379220a37623cfc75d0ec216d430183f7088e20441f386630cb6198432a8bb707ae47f46c4836b06ba0a643cf8d49191635646aa8d4f02b22dd23cfc75f0f3e36846e78dc304d61b0c5d2479f8b5216942cb8d8f145e13240028435177e2f44203879e82f32edc3ae87610b6a180c1eb844702f2197c32c866518b60de44438d5b1bde37ac1f3881107ee055c6e88de5194e2dd62f086c300522f440884887976e05e432f866518b60de43ae87610b6a180c2cf85970bbe1ccc6ac83e707ee055c6e78525194613fc01485b3105a221a0bcc44706d60d740bc800d052d05e60bc800d088d05e65db875d0ec216d430184470ebe1d6c2cf859702f21a5432986bd16ea2e7c5c78b9b17a61b7c5e583e70a492e6e5c7849b0ec21d7c3ae861317362f5c5e183930ba62ed42dd8d551a2609a46d24b9b8c261d7c2cf85970dbe2e6c5e68bc1078e14925cfcda71a2a09a46ab4b9b8dbe19ac5cd8da31a920de423381571086183a5cdc6df10de34441348d5096eb1d843af875d174a2e8c5d38613173a0e4c2e98b9b0b7637946e98de11b4a1b7c43741798ec21d7c3ae85a50b2e2b245d28ba702f21ccc51784c908e21df45ba8b9e82f32b246f78dab02f235625cfcc030c2a2e7a6f4c25502d934f61348b96807f009401f4c5b9bb21ccc6ee4b7386de0dac1b2835d16e6351a62acd970e66363a5fec00d1591183e30785b297e345048a8486f8dc221ba5f3c7d121da05da545c8590b91111e8fe84471b0516fe87d8176888f111c3b0875f0ba60e6c6108db5151216fc3c08d69080217845454b7b87822c5e40e8828951734dc0aa8a8a8b7f111c3b0875f0ba6308458b8a89073636d487585bf1ad22ee464888250052000a5adc36f06d60d941ae915b1a8d2c5e3af8761088e175458b8b5a96eb19ac6f54b5b8ec21d741b7836b1a7a069a58bca890ebe1d8422385d523fa30843ae83f70c0616d46b485a90b2e10bc3af875b0b4a10040bf800b0d7213345bd8d8e951330846b847918f222092223cc211ae247f42238d828b7f10046b444478b5216948fe8597184210bc22383af1511111e61085a923fa165c217839b1ad210042238b5b1afd111e6bf85a923fa165c610842f16ea35a4200839b0ec21d7c1b2835d0b7e2ff430a8c5b17ce2c5c6cb8bf105d613542234b1788020e6c5fe85a50b2e363c34c86c30e662c5c6f5877d09892f9e3af876118b61d742d285970bd2180c30288af0b6e0fdc330865b231613145f38c550cda1a646f44bd195ca1d843af875b17a2184c5ec4bb7a3fa360a5d8c5eb16cb0fb41e845bf96ca2b942df4a898ec21d6c5448ae51762184c5db51fd8ec21d6c2f38632a3f7179c31851f98bd60f428fbc62f0e9d47d615d86d8a3e7150c29551f1801e07928f7c2c301b547b627484e1073147ae1d38382a3d31984290847aa3cf0e6c2eb51e388020f028f0c49f07212fbe5f790e6a3bf15dc21751dd894631aa8edca21101d473e1358176a39b09cc0bb51c98a4244528e3c36106ce09528dbc26d0435467e253919e99330c441008372992f326464b8372a30317b40ee9180a36b19543448718a36709ac87351b189da45f28d6c22d02d9469e135910b82ee061488551a391361f72885d10b02d9372e2518dcaa33f09cc353519b893e0e3a8c7d19b0e7146261258226a2e7082c0b5516b894643fa8b0c4f522a145561eb8384a29f126c1c8514d87360e0a8a4c47f08f54516330847b08f212ac28b47138e32)))) (q (q (ReplayFast.packedGroup 6 0x181c18a85510e5d2ece22a862b040a19425d7c82310e116be2d885af0ecd2eb62ba813a974f02e41c88ba58f6a20925d1c4e1173f15c41794b9b8cc608a25ccc3370ade03ec09e4b8f8bc614141e24b8986ee43d25c3c663044d16fe0ab82690b7d2e1618b91c496ff230c3558ad896f31ac44614b7789ca1b625bac4e108de13225b9c4bf16df197423c480b858a202a5b4d1a103752d9e2b9833f0d6a1d2a5afc3e723f12d6e27982c701b521ce0c885c910e605da59dc4f322f92c5e28e83d296170fdc1c04b078c862bd41a1863095eb190c31a4af38b3a166c2c88007001e1334263865d15e22b942a4854f08f52bc62a2854b08f52b96027804b04120252571c6430c0d2b662f485b68083010464c4ac98082338208bc041022d2a2602091448a2f010428b42df80820b7a45bc041116d1eee02087ba90c3010443045ad808246ba1b9c04123810bce02085ac85e301041b9425985e20d54179425784b20d7c12b4a838d3e188a2cfc59f16ad29ee0718ad8948700943b9486f830a05b240cc66508f920462b3833123851f3e3d880b28f872a840558a4c8f032a540568a428eff2b8c5a180e118351df629080fe8ed32a3c58580e7160d1d8623785268ebf055c5bc475d832205d23adc84322a11a560ab84a704e61f0a2d4c26921cd167e61480e115dd01ae3cb806a8b2f448c0b0444782aa1f3c0b04433805e0f12216c43316b90dbe893836ba22e439a1b2c1570fb644fa1aec51f07a50c165988b1f015e295a156c6df1675085e2018b1723ad0366182881680831a54020407d831a05d2020cd6900fa01041d08d7e80fb01041cd807c808301040e587610eba0dbc1b2835d01b2204422386050c060fdc0e4878103c62a0c1fc8b5b1ad1046e11f816081b335fc6108d71085a111c1b585a901b2084c10b85b900821d843ae8597055a1d6c6cb811b02f6439489a87690c0a462c2cf475b8b52036410b87610ebe1d743ad86b90cba18146cb82130236094c2cfcd891aee1d7c3ae84ff0b3e309c3368c28855b165c216844706d616a406c8213042e1d843af875d0eb6362415686b90cba18146cb8af315ea35dc10a859f04a6046a2cfc75f0eba1d6c5f48beb10de2fb2156c36b042610b422385a901b20ab42cb804106de0d742cf817b10322f540f0459f86d610b422385a901b2165c08d8d968b2f10b4223836b0b5203641098c2100821d7c3ad859f0b2e149432e913503021ae22d4c21302b21d7c3ae875b06ca0d7416482eb05d2196c38886b70d7213d4290849b04ba450c6bb436b885a111c1b7836b06ca0d742db865f2305135632e85b6888f01041b7835d0bce111a10bcc2100821d7c3ae875b06de0d941ae86530efe1adc345847f0f3a179c2f481e302f6135417585a9023636b410b877d1bb916a62cf859708de14922d2cbf1043110b65448a7b0b4a363c57285e11b062a0c2f48465008216dc331842d06de308402085a90b2e0d740f0800f086110b61fc8d8f03960dbc1b5836506ba077c21680051a8e35a45dd8ac9175d2b962f4837700821d843ae875b06de0d7430183d707ee16dc64886630052358c0ac886b10ca1db43fd83f909ea2a0c38a81e7059200148db8d0490e7458c43945a58b4a365a53dc5a514f6365a541c7610eb647ea53dcd77145f17a489e498f800e079a3b6c3770ed925c612e822d044d221e0c291ac8f3f179c2db411b8f3e046c5798b868f3f1d843af875d0f3e2bcc36f8c2d186216f45bb479f8eba2ecc3cf85bd170a1b845b8479f8ebe1d7463686e1184d16962d2804106de0d746c7879f1b12111c6108d710ec21d6c2f3863107f2221c6b4877d087235da443d1d507ae1d6c2f387610c620fe46108d710bc60ddc1b7836b06ca0d742168cbd0b6e475c32c882b23060564879479f984235c42f1837700821d843af875d0eb616a42cb86c30f3e1ccc6c185e70c620fe444381df086232f41c9802d12e205644d989c51ac61a7c37085b7130e088c4ca4971984235c42f187610eba21941eb8602910f0fe41b7835d03c243ac21685b308d635a23cfc6c3184235c41bb80410ec21d7c3ad836f06ba271c2d988230f3e179c31883f9110e07842168bb91ad1221e3ad85e70ec218c461080410b52165c0ef839508611e7e1b7835d088d1da63b0875d14f516962d28695a3a201022d2cc211b6a1b74020875f0eba1d6c2cf859706ca0d742d28d711b1e178c3618c45188e1ccc3708bc91b061a5429285e705d61a8633285b68b4b308436e85a50b3e165c6c4877d0a4a13145b78bac8d2b072c3b0875f0eb60dbc1b5836506ba263c60b8c19182a45a434d8b6721da43a45f9817b1a8d186e63883908b131b0c350446b90462ee2223c1e700e3001c0f14041808217ac03885b683fb07440ba41a980561dca088c00f053d03e651088148083111c8fe800f1b0603e4088869700821622088c0710b6e17a46cb40f980e216dc2f48d971b1e010422380710b6e17743af875b06de0dac1b2835d0d2a1adc24d91831ae235dc0ac81108083111c4088d7f01f21d7c3ad80710d72363c5db844701f2003c03885b70bd220441b7836b03fa11ac02087331bd6356c8888d41035206345c4869b16bd11ae5db8447001e00245b941fda3fa111c00786c300122f443af85a90b2e10d45b98bc081f3111c03885b70bd2) (ReplayFast.packedGroup 6 0x32242d38c0119060024002836d143e00cc1b48007035e16ac1d785a708ca16642638d031ace12841d0815302a2289c53f801316f933f6125816c9913287c0198d7a99072ec402b4a1f82a6053c1e485ef00e2012c02b407182a605341b6835b00e2020250cc6590b6d27fe063800d09891de60a6815114b602bc5a2403382a6053401981cb13fe020465c40339b4a00cc00280579b2e323a019cc011b4611942d38599099245c427a8c011b46369401980070b4e16646008465099213d46c78d172266365c6418c7d00ae2862019c7791a2e11942d38599098a00cc236883d21ee054c0a8838f002e00644ef477986b60da414f84650b4e16642628153029e324c6de8d091a96128c1398d7e806711942d38599098a00cc6de8d091a96128c3bc817480670d6c1b4829f02a6345c236883d21ee46648768175191233f4019838f143e005405b4d17893e128468b4da582a6053c1cb4da38b6e30042d0859908ca196c294865b0cbe36860a6814f06c60d6c5184d97804a32e2019c153029a053c0a880329b1f324c0128cc09b1312841348bfe93ff054c0a6805f00c601544ff4d13873606142ec40338f8600cc6894d838b4e168424c837c9aff287c0198ac4980330040a9814f1aea147c68f8d77804e35c61cb8c8e9ad3054c0a780489ac735b40168cb8980330040a9814f00961f026adcd6d005e347a6acc6cd0d1930061fb87c1991e00a46b6410f821e04b460087c08f3746943cd4d578156340a6aac659044d1dc63b8821a9aa3016463e4d4f838e05ba3b0c5430ad21d826a4c50308d9350607e8d378a92047268ac5d50bae13bc160867d0dae197c12a4d13940202ac4ef4d119a9a09cc6864d05856a05b2674c5e123c5133e0ff844f0c7d132e26785930995338615b820302f606ba363c2b30d8d32f62bd8140994f199465e822b027304e419b813f0972329a65ec665067a030c09f8ca78ade11f2601c50322a12fce2c8859d086925a62a48528838707140e082f0837f06fc0e182f0810725a40078082932f0cfc2b986b50e9d228618a88a0810725a400380828f1717c48c340918bde109c1e8408397e6024404181591cfe414c4b489cb0f1605ac0b78199033a41641d08997180641542f783e9188e2d92601c22d02b216c4201821717720f5c40d8051070a1e8c083847f014e3bda4cbc1591cfe025422b899708062ec482a49a58f0e007a46ac4a108d11e2e0e38bf28123056470c8bf312d2024473f808520a623543c5816d134a002c7a6917f180623224d2c96902b20afc77b88c901962f3a3c5c15920a639fc70c8bf312d2020c4e5809111aa0e6c04280010b6206140cc819b033a007c82c878b0f1e1e1c41588711036171c5dc82a10c760fe482a85ef0c6a07744d240918122066446bc20902d5020e0ac8e7f20a6416c20688d70106329c049899788c2115c4cb4ca792d22fcc0ac839b074241640ce89cd0bad020e4b48bf302b2329c82c83a117e6020c0ac8e7f20b610345dc881b0f0e071c0b58185003d329e0ce816b139a06fc2eb8ca388c2025264cc457192315ac21b48d791ae2fcc1fb8bd297fb0fb45e9c1c700992f460e3816a91af056473f905320b610344b480011c3223541cd8bb91036207c3c39179010a007446b806908a610dc2b888db015a2f3e0058f4c9387129c5e948d592d22fcc0ac808511aa0e8482c819d17822d6c46849a597fa0bc24b1c7ff0fc5256e0428bcf11bf237c5e8895a928f0e84361899c927b0e84065890491a3021446488d500322342469c8d3128e24f446648d392c6234c03288d692c7016449e896292df0674160816c92d305640ab90288c3b25bc4e189690c3a26924e1c6150c26258a4d4c56d0e161d2a4b7c9a91386185c4b74c8b89de13ac1c14c6f8686271a636c577067e1d2a62dc56905e6315627184e10705311e1c283d3070213a42b5854308a60bca45bc569116d24f602e805b1279311627f91509863154c08e4c2d8a9e0472610c16f057a05aa60cc4e10999305e007905297fb2fcc0e28bfd062a05ba5fecbfd02b2305c73f8c1917e607143048c2120a6100c1f39054984305640ab800f205130660ac85e70bd6416c2039054982f05640ab80072051305622f865098171b0c4c34bfd82b2055c8148bf30016003c7a69053062206140ce905907422ee440d878717f9300e0658ef6862305ac188816c97fb2fa477b4bf9833a05aa3f3c7e7100d2fde228843497e705540ac8ff297e3139436d4bed8aee1d324e3c57723ed261e4c389b30d3e271a5f5c45701292fa6065802097b31b0c5d785c889e313c48f74bd786320bc25eac51d22292f4e1c88ba5016d22de27188b68d5747d435585b697a3004c48d4bcf91a216f44704bcd856e2f0a061c33d01862f2e2ba8140979315e42bd86389787081c18582f0978306742ec49cb82a6053c5e08c8f00960db40ab835b06d20d8c6a38ce902a605340a78151000e002c0078cb91a06032c46488eb0242016c68f890b139603fa5e0c36d02ae0d6c1b483631a8e33a40a98151000e002c65c8d03177f032c04288c8964721142344a85894244ca518c2eb01f928660a98a31029a28040328a1914ba02ac59180a906d20d6c0c0829e94bb054c0a68151150a277c02d8a5c9777199423c469586ea1a525dbc3150bf622841c24bb58c0a)) (q (ReplayFast.packedGroup 6 0x2e4401a81f90cd20da41b1866d17c6096c0ad919c85ff19a40a98a230b4e0da41b181130b3e094c0fd81ff16e230944288b1f0cda218c5f142538226167c2a081531446053459985990b56057461285ff1836112401b8253181220d404783db00a6016402d83b11756307c315843484a7054c51181130b3e057461285ff183600dc0a88a7d06d20d8c3e3878517c6096c0e38c8e82bb15043aa80df02a6288c0a88a7d029a2ccc3c185a706d2050c0a7812b089e2c7c36d88c70b721d9444588851822004c1538b711586202c3578c1301ee136c2b388528227037c0a98a2302a229f41b185a10bfa17e4300872f184a306c01b853f02ba1f1c089825301322f8a129c36906c6459412a415d82a6288c22781ff0b3216ac6048835110a1f941ed863d00a6101c1d8860d086a307a06fc783029a2ccc06f81531446054453e83630b420c0c17f830717222f8c61485f9002605745b8866904a64594397415d972217e45f181531446054453e89931396004c5b8877302ca1f540ae85b70d0234ea0dec1ff089e06f204ec151029e293c32c867f0d022ba4560809d19d5224622788910ec91c862248037102a20cc1ed408b829a053c3c18dd10e42122c07191d501ee15743a9815313f214dc522866902861a0c59784d70136022a245c7830e4229146e8866902a605340a1814f13d22a5c8ea855f01ee1d4c8fb86830d0a2b4455f853109ae0274045ccfb0a0a140c678848b0bd637ac4238c7f011620528fbc14d029e2a5c198855f02a627a452285a706d229ec59c85350e3e22d445d88c1110a1cdc34b86d90b721d9456a85cd1527004c55647219ba219a43c185a706d2054c0a6814f02a2039c07689e31476475407b86eb0aba0c945498aa905f61c8445a88bb1182221439b86970db216e43b28aa50b9a47be0098a8c952705340a8814f14761a0c3428a9f15262d4e04e8cfa95d705340a78aeb01c22d4a514c7830b4e0da436c8a5f02a617342e591ef0026006451451ef829a053c55780e1160147768ee85a706d21b640a98a2302a229f42e691e380262dc28eec5ab06da194c366879f0ca147562cc835b0e9a1d2c613c5e70f392c7e3c18b1f184d167e3c1814d029e167a5f0c5a706d20d8c2d0809b0132095424c8be097eb44bc0bb4b55a2621e8c3b14b1f829a053c5aa4ac38f0605340a78bf5163e038c56151d1893e31ca5dec5e90aa9271e38c87150cb6271a37bc5e90c8616dc8e186f70c0528ce0a9814d168e28cc02c8bbca387179c3218632a383197425d847c9b1f109c6c751af83fe18f244cc1ff089e22626e3c4dd1b8d46b639986a69bdb17ac6f5c3ed07a5307636685d296b31b342ea4aed86d20d8c12a42ad855a1b943708b58855b0ab45994783829a053c0808d1e824b05341c98421165216ec6e0410b824a113c0ff881706a6042c086877b183a1f9409080d0824b07fc092412b83fe137415983070f0604960958129024a0d4c3bd8c1d15d91e0e1838541089e07fc26e82b3102e163c09381230f061f9408481b8918f0534599814f06620ca407b86af17e9212e2d3814d055e0aac5808b1d0d0e202a3e5c5a706d2053446388bf0e6e1a5c36b86690d061f2a39ac5a70b320da41ad86ad1bd61b5a391c14d029e0c7c1928b250d5e03da267c14d029e038435780f702a6280c22782f90b4e0da40a188830db2230c8ae8b570e2a16e43348ded0e4622ec45e888510b61cd426746af8b4e16641ad86af1bd6230a3e5c72316ad1ad632f822b0d6a1f2a424c68715d112a642588490951462e0a6814f01da039c3728aa8a307054c0a689f903fe2cd256bc14d029e2cdc0718ad694f705340a78a7a95df054c0a689f9089e110c59a8627165929160a6814f02a229140718a5695db1f9408480d0859f054c0a1814f02a22b4c5778aed13e2293c57582cf05a61d5415981ff089e45fe608888b0c792d5657680e116a94576070854116ad297e0a6814f02a2297c0708a4ea2b730243bb514b81560a9c67f8130a28b05340a786eb0dc2167a59cc14d029e1b7c53dca7b1671450e32f822aa26b0ad414f5111893e43fa68ccddd104a2ee250ec40107060e141cd83d7143a34622a4c549170944163b79150a1eb0b6c11450eb8f7a03ca872c2bf1bdf13b406d4deb8e9630e43a74de5808e30c26f1c2c10d0e1b6a04bc209012d125e0158002892b125424b82f29bc30f9c1e94ddd82ae000a6dac5e1005a36d26ecc319040207226eac65b0bd21c6a6e9c3d308a20f526e8c5e90caa1ca438c4dcf88aa19425dbc1c71a9e0fdc3038bb70c11370e07382189b6b0ddc20390f49b5b20bc1e24dab8af61d2a62dc5450706116462d4da7978e147c6d2c5b508f9368e1f483ce979b0f2c1e38c4697470ccc0b78bcd02d92bc6228866115e2198488a8ba308f5365e24783829b1f17bc1ea4c898f521f4a641cb5f0ad60f4a600c3792295202619182d9101204ba019c4f50b42166460084650066149c2928c83029e05348e98c889aff0ea42eb4c899abe053c0028d03029a03f41648007001235146c48d66990f06742eb4c838066358a513d15d107900ce01983c716fa015c0028a2700660fe460084f5226612846814b7d82a6053c0254a27944e015c53fc0091acd289e0a9814f00660f1c0254a1f943e00940158c86943f31f40138cb08067) (q (ReplayFast.packedGroup 6 0x5343c1853d0efe0544527815313e200541bd8ade81bf053c0478ad30b3e0bec3aa80f9029a2a8c1918151149e054c4f887830286042c37080f701be2b9c02d85652296371c56386af163d037e36e859906b605340a787830b3e023c56986e101ee1d2c3a6860d01be18b416786a90b6d042e0a7808f15a60bec3aa80f9029a2a8c1918151149e1e0c2d3836902861c9445a88bd117e230460882a705660aac5638b1f15821abc07b85670e6e216c34b84d710921b5a07cc14f011e2b4c0a68aa306460544527815313e21e0c2d381430b1a161c224844f08861dfc5758ae70bfe17cc2fd859f156e037c39288bf18220abc15382b3155e2b1c58f85cd0d55037e3c18599029a053c1ad86dd0dc203dc313874c811f1e0c06f80e1029a054c5018a5f0216048c07c82d3011e45742cf87c9002a2cfc45d888506422c5418f8b2500262c0467085b90b9e1d94575408f8f06037c52f80e10216048c07c8723163e13740a6814f064a03dc1908b15063e2c940a98a0305f216640a185ab02562bac227815d0ed218045a180370a7e0ab4444877b106e216c04783db080a014c1d88b470c5e10d2156c153029a280c227836d06b619048d785bd0c1a2c040ebc17b03c505762278035037646844408641002616e46708b00825705340a98a03029e17ec2fe8b4300a200dc647412382a605343c180df01c2280c0a787590eaa2bac5ab85fb0bfa2d0c028803718ed042e0a9814d0f06037c0708a030b32053c1ad81f903e607fc3b48b1515d617d42fe810b0c521d343a7810d8cb61c62085c153029a1e0c06f80e1140607fc575814f03f21da42fe859f0e2a0ab46c940f9829a1e0c06f80e105f2297c0a1814f06c6168407c85810b0a134c26b84dd09b62d445a78b1f167e1cd442580f718221f2c36e91450d061cba07cc14d0f06037c0708a5f029e03e415382b305562c9458f8b1d0d5e03dc085859f22ba45143e488bd116a2304086856116a21ac451484cf15d504360a9814d0f06037c0708a030286216c227873715d61a5c514410b8b4e0d8c2d088830d0a375439740f982a605343c180df01c2280c17c8a5f0286053c3bb8c11101e20d444288bf002a2cfc07c80130216043440b853f0a761dfc1bd8b4e821b1e0c06f80e1029a2c0459f815314060be42d5836d0afe043431e8aeb0b9e1944091859f0e4a0ab4313862915562d1a091c153029a1e0c06f80e11406053c2fe85fb0ed22d0c01a83dc821b014c0a6878301be03842cc814f0b560d6c306840f168e10d421b85eb07262d442b080f70e9a1d3c32d8bbd0e31042e0a180df05f2203c07c8c11117e1ddc4428c0902a605343c180e1140616640a7835b021a023c2bf8035006e1da43bf86010bfe167c5758725235e1b74156860d0e9903e60a9814d0f06037c0708a0305f2053c224844f0efe2bac2ff8769006a2da206fc78306d2054c0a68143029e16ac1b6835b02a22ccc53e8a2301be048c0ae82ff163e1d5c26e80f91ba2475407b83310ace042c612834f0b72194430685e70256307c5d98bab0f3a16dc0f980590cb21ddc8a587ef1586075c0b882988257050c3c1814d1666054c511815114fa0bfc58f875709ba057406f814f01f237448ea80f70662042c61285670246110c02d810d03f22e442fe859f0a82216c45e8726821b1ddc40b8c09021a023a07cc15114fa0bfc58f84dd0eae057406f81531446053459987830286053c1b185a101f23094095810b18520cc43978bbd01ed03e60a68b330f0616640a7835b01f20cc419680f7175618a4129c74d0e9e044e32d8ad881f3054453e82ff163e13743ab815d0246037c0a98a230286053c2d5836d069e16e432880f91822094c45f8b91006a327c02885fb0b3e150439340f982a229f417f8b1f09ba1d5c09180df02a6288c0a68b330f06050c0a781f903e62e445d581130bfe18a42cf8c1b01ee150439384490ace03e21a7c75710ea1b2c61488ab0bfa30440fc8b9085ff057409180df02a6288c0a88a7d0f06169c1b48143118e0bfc63d86db0b7206f433f8c2485ff1e0c463815d0246037c0a98a2302a229f40a68b330286053c6e891d501ee1d4c8ee8c2503fe042c608858509ae22fc61187270d0630a20aec12301be054c511815114fa053459987830286053c1a882a705660aac5618b1f17c61abc07b856702ba1a14343859f1846150426b809b0e4e1ee445e8035006e216c5c8877f089e17fc612415d82a229f41598b1f054e2b0c1578b71069e169c1b483630b4221445bf8c250e5e05742cf412382a229f42d383630b4219a43158c290e5e048c15382b315862dfc58f412386c61684334862b18521cbc2f4815114fa169c091809b184644f424c412382a6288c17f8b9103f2037c0a88a7d0f06050c091858b0b0a13743a88b1f0f6e231c1a9412382a6288c0a88a7d0f0605340a780151826048c29f853b0efe0dec611412382a6288c0a88a7d05fe2e4400a8c1303f219a406f814d16661e0c2d381430ea21f143db801308122dc4068880b02462c7c3ab83528c571e1458f866b1846054453e862b02a6288c1bd86808f0b19a40a98a2305fe2e440fc815d184a054453e85a706d219fa340c015182518ae334815314460bfc5c881f902ba30940a88a7d0b4e0da460d862b163e19fe42891e28c57054c511844905fe) (ReplayFast.packedGroup 6 0x272c0a180f914f61804566853310a620d41ec83b30ee903e604387830116038c0a78a4502a627a40098aad02462ac406f8ad5089e07fc2af8089056613743ab836902860db429a88910b1e03e42dc8c1103620c040b28abe8247053c04387830116038c52281230a6614c4568814f159a054c0a789e9002a0dec565412382a6053c04387830116038c4f480df15aa113c0ff892b0abe03ac0448a45056613743ab89cb0286004c44c88911026216c55685b90ffe03e41a982fd02162ae430887748217053c043878301c624ac0758089148a0acc4e5836906da06bc670877302e22b0c3fc80ab043209d207cc0890f06021c52284dd02a6053c04580e313d2037c56a87570abe050c44885b900262ab419683291572338456140df82a6053c04387830116038c4f4855f0112291415984dd0eae16640a6814306b6042c0928aad01be214c42d8835117a04a455881f902462b342fd80f914f62adc36e86df102e03dc196874d0c522ae2094c10b029e0da41b185fd14f6176c4318abe8247054c0a789e900720f7207cc10b029e17fc2fd8ab70e4a29ea06fc0870f06022c071814f024a2ab40a989e9011229141598757029a1124221844d159a2b3c56585ff0b9e2ac407c81f901ee0cc409180de824b1e0c04380e3029e054c4f480131489042e0a785350a6629ec2fd8acc81bf054c0a789e90286161c2248acd0bfe17ec55b8a7b182222fc392408b8f06021c5228153029a27e404580de813b16f43b2408b829a054c4fc8783029e16ac1b6808b230607e40f98769161e17fc5958449024a042c31486508117021c0a6814f152e14dc0a989f901121e0c52282b309ba1d5c0a1808b01ee157400a8b29013a048c0928449089e110c5958b35165a17fc2fd8bb30ed229ec58783030e4a0cbc8ed41258f06021c0a6814f01ee048c2ae8a970a6e022452284dd0eae169c2cc836902860d8c2d0835b02a2216c45e87c914f61cbc2f48dd50e36198c3308be1037202a414d84c90609048e1b185a10dba1cbc59c409d829a054c4fc81430b72173c091408b810e05340a78a970a6e054c4fc80890f06291426e87570286022c04e85b90216048e4488b34821716641ad864304a502760a6815313f2169c0a185ab06da027459a865101f218345778629165a204c587883900ba104c00a8387021502762cc814306b622643068252811705343c18087148a02242cc835b09f6156c2ac8b2d1662022c07c8b35013a05340a989f90b4e16ac092801502170ebc59440f98b560db43138650811705342ac8b310b0616641ad85b90116190459a8643013b1d3c3a686b315b1022e0a684fd029e2a5c29b83630b42220451087c914f62ef43974089810e1e0c2d38153029a054404480e301ce27e452b8b3701f2022c40580151651022e07c80870f060224071814d01ce2cdc29b814f0b560db43348dd123aa022c07b8a7b0aba2ce41838727116a230404e834d23061ce42e6860d0ca1027633480890f06021c07380e3029a2cdc0458a7b060e14dc39388bb110a22d4460814f1ba2475407b8b390aba03e40a989f90b4e0da4085834b0e6e1a5c36c85b90b9a02743208b34821719a40448783010e039c071814d166e022c53d83070a6e1c9c45f814f1ba2475407b875301f2050c608810b06562b0a085c753029a054452b815313f2169c1b4814306da0d6c00a8c1116520cbc2e88b0f0db205ec329879f03c503e604387830112038c0a680e702a2295c0a989f901bf004c57e409d889e113459a85cb165102260438783011202745228153029e2a4c4f4409d810e1e0c0a9814d029e054407689e323de28ea047c171029a053c1b6835b00a607440f48a9081131e0c04380890b4e122c405808f02a6053c52289e9002a2b2a047c0870f06054c0a6814f02a203b44f18a3b002a2a62044c14d029e2b5c0768aa6810f023c04e8783029e2b4c0a989f103fe2bac0a7815313e207ec55781f3157a07e455a8151149e0da42d5836d002a02240438adf0b9e06c40d78651038e077c63e409d829e023c0a88a4f02a627c4569878306d20d8c06f80f905ee0b2c17a8ab5158217e40098aaf02ca096c04e85b681f304ac0a7808f029a2a8c0a989f10246016455e87830252014c06f8ad301d20c8c0a88a4f1262272c0a18013002a2abc56f877301f22c7c3ab82b3101a090446091a5021617a4098855501ed04c60a7836d06b61cdc39c869b0c1a2b1c0bd81e88257053c047814d15461e0c06f8ad301d224c44e583630b4204aa091c0df029e023c5698783029a2a8c074893113960d8c2d0812302571b7439791d501ee1ba43ba4123829e023c5698783029a2a8c0748151149e054c4f889311396004c55787730faa048c17b82f5156a057c56081651a65048e0a8814f011e293c06f815313e2004c557801515be03e458f82b30eae2b4c3c1814d1546272c07489310ee60c8c0a18353101a09043e688c1234a042c2f485550bd2053c0478ad3029a2a8c1918151149e1e0c1b4814306b603dc6ea871b0ace198c098914b01520a6c563410b82a2053c0478a4f155e2b7c07c8b1f056613744388ad3029a2a8c19189310f06272c1b185a10e5e19a48ea86cb01ee159c39c860f0b8d03e60a8814f011e293c2d3880b1ba21a143418ac116a62ba206fc14f011e167c06f853915d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5840dc858f1d2d176e0b0836b86d61f4a2e5c0fd0a5516be218856b0ae220622d4c571086d167e42f86768b1f08cc11f8e448b1b002c72a458b88d2219c05b4587858a1b6a2c2c28b044d160e14682268b03127c221457f8faa058203cc0790375159636086768aab150c2a583d28a8314f442288a68a7b00bc001453b801a395229cc27302ee468c5b64535846646ca1f1c41707c60f42298c78710360e3a297c39107f233441ea452d89d611e2283d199016d13f611985a889f7439c0c585970fe5136e1198160899f133c33c44d7869621aa269c5e31d1d0ed61d983b52209133e42f87d2891b13fc2f18c00891714a4043444f85aa140c2d242a1805a0a82226c14b0e4111262f08a1c86df05641b7444386f23202209c1591081103e0168c56881305548904405828a20421eec159092d0f6e62383d086a305543b9434f805a31d20aec45102b90d3632b911881bf07d406f408b8616022a047c60d011d0d2e1ba8ddc86930adc682432f87ce320a195c0250b5d0ca62f69186864b002c579432386ea2f6a0d6c5eb1bc106ae0d6836703550c5e1d68d96860f137436343058bce2bd2180c56916e90bfe2f38b0685f700bc5c742f98be22c5a169c65b22ed023619c808c859f0c5c6f242cb89d6378a163c3451b550abe1a28cbc855b13bc40542ab89ca2de2153c2c7167509d619c89a884a7199411542418cca08a20ffd19b093e31c20fdc4f5093611f20f9c6430ba9075e11581bd8612096a0dcc161046608c4726415d88a60e02098c52f0b2214b2095c489180104a6253838e824b197c1478226821b1964348410b8a8e1cba07cc20103c103de18786fd0e5d037e30b863e813b3a8475b84011d51026e101833b02f60782046c70b0ada1d32045c70f05d502262d383690b560db48cb40878b3205340a7835b0f06021c04580e701da023407b809d011215fc2c1855b153a026c55482fb0e4a22ec44280df0e9a1d3c2f4810c81bf053c0a9814d13c6183431391af1549026e0a6814f0f06023407b8bbd06c6168404d409d86c6168436e918b013747543974089829a053c3c1808d01ee0224043808b01ce05440768a3b09ba054c4f187570b32050c1ad80df06920c84548812901362aa439288bd10b61124227844315362a9454e85f30c52271c3a6409b81121d5c3c180870116039c076814d02a2053c51d84dd01be0d2404680f7063e2a541908a910252042c3f5834d02a6278c0a1836d06b6026c4298885024a2a6c09587690bfa2a9444c809d01f104ae01c81ba824b026c0a6814f0bf604945524129829a053c1b185a10a6a14cc2988aa915362a7c2fb8bbd14721cba092c14f02a605344f1836d06b6027431e80f9951a18340eb40df829a053c3c1808d01ee0224043808b01ce05440768a3b09ba054c4f187570b320d6c06f888b01f21da417b81f90216161c29a853315522a6c2fd8aa50c7a1834091cbbd0e99042e45f814d0286053c2c7872501362aa207cc14f02a605344f1814301f2163c224844f153617fc55240f9829a053c08540df81121e0c043808b01ce05340a8814f01da28ec159815313c61d5c0a180f90ed2037c085c5350a662aa43008a9a81bf1e0c0a7814d010e022c076814301121d5c073815313c6054451d82b301f21da404680f709ba16641ad80df155217e42fe8aa5113218342aa874c81f30bdc0fc8c1081bf02243c180870116039c0a68151029e03b451d82b309ba054c4f1875702860bec3928c11117a07fc0fc885b154a1da422485ff153502360448783010e022c073814d02a2053c0768a3b056613740a989e30eae050c375855d064a0234554853505f61c9445e88bf10b63044224844f03f22a6c55285ff0ed102360458325010e02243c180e7029a05440a780ed14760acc0a989e30eae050c04685330a622a6c54f85fb0c022a943b482f7037a16ec1bd8a98811b1e0c043808b01ce03b404d83250aba1bac044814d02a2053c51d84dd125203bc3ab89cb0286023454c88131182213439c87370d2e1a6455080df08ca141c2f0877481bf05340a789291396169c2cc84c507262a7430c87748137053c0a9814d13c611242278a9b0bf62a92046c08b010e1e0c073814d02a2053c0768a3b02a600544f1408b810e1e0c0a9814d148a023407189f9002a021c0a6814f0f06022c6e8808d01c6475407b855d02a627e429b86690112291426e87570286026c1eb8449006e1c8442d85050a0222f46528ddb0e3e014432b8a7b0bf216da04dc0870f060234071814d029e022c6e891d501ee157407285370cd20224522814d16562ca44a2815313f213744e580130ee6037c451837b108e2cbc04d848c811b1e0c0438a4502a6053c4f48015159602342998531159a0dec568408d810e1e0c0a6814f152e272c0a989e9148a03ac4958773002a004c0458dd123aa03dc198855f0cd2022415984dd0eae050c04680df115222ac42d8c110892113c5668ad50bfe17ec55b40df90e20acc26e87571396050c36585c70c1e2262046c14f02a627a43c18087148a00545658013155a053454b808b1ba2475407b83310abe022426e8757028607fc0fc81f3011a2b545588ab91026216c2e785fd0ffe22f453d85db0215022e0a780870f06022c07181231562054c4f480df15aa113c495855f01d6022452284dd0eae) (ReplayFast.packedGroup 6 0x31760ce816c98b717d45fc4c5789de1b4a623c42918b930ce3218c298c0e180c612c319184715343974c1f89c218b21c6c3a10719306e2a184e10ad20bca45bc8b707051bbe27f85e30ddd22de1c288b708f5304e200902c981f0fa41c04ad582ae009456a4c0983a2416a03dc07b0209300672380251c092ffe0128e0e97f7439c1188e4294e70ddc53949c7805a271a52bc37714ad217e0ab885e97cf0dd43b9453d86ee14f2209c37908252f961ba8d18880b1d4c2024ab987622ae25f1cc5b07092f860ab8c32952f17c454b46fd8cba160a220c02d0df9037e22080de865f17ac19743e38bde0f8a5eec2690316176c5b8c2311df12bce0b78af302d52bd60048e748e231ca43884a9382b22a4a405c7d91df103be1348af481d70fe41e640e9894209a45b880e901de03ac4054b7184d212840ac915908262dc43b84bdb800e3a025d9c5f1115d29f60ac8a7c975717742db4b9f801e41a257ec6531ab1187e30f8afc9723190c2e94b8f8192031a5c2c3f90c352e0e4108825222e2dfe8b191a68d07127c3414afda1ee43b45dc8afd02e92de62508b7907760ef45424b7982b22e041db84128a7f17c429f48498be221225bad00f0bc240325b8c7b101da02e2074c4a101d211b2341c68308d220f442290ed0ff62a648d94b6990060b625abc6a507361b042ec4b5584d2442a10dca9904352d4e0a38b52953308b410a8a9896a705240514683893e1a0c3eb4b5189c21aea5a7c16d02de066c0df4b478bd6418a5a1c0291c352cfe0a2814901651d563a987550de124b63da916312592cee24f846896733b042f08eae966f00bc2808412966b17bc3ce4b338bd61e72598c6530d9a1a2a597d06f0bc6418a596d06f0bbe41a2595c4a109fe10048994b29880210e255ccab90bc63f6a592c5e321c12c7e2f085e3215910ce2808432963b00a47054b1b841a025258cc5730e8d2ade2f58ab68b17032c2c5486790ce11a258bc1571e7d2c562f08f56961f178482d4b078bc63d72580c6430bad2bf60c291e695eb353c5e88af3845a06145f24aef8bc241fa575c3450e9d2ba62f18f0695cf09b42518c428c3f18ec30f4adf8caa2b6256bc26b227d2b5687d913e95a700947044ad183960c12567c0cb016d2b3642181789597149c0434ac7a10a177c83f4ac3a022178c8104ac1805e00ac7534abfa0e2178c8424abda0f6177c83a477182b21dc255cc5e10bbe3f3a55bc415083e0bcc1f5851307a52ad60168e4089170d6c2d0836305da122a558c5df1eb92abe55785e30bbe3dba557cf750bc23dea556c5730e9928862f6913c86d70dac42349ad805604845569158932341ec32a907681eb00ac09080f522b125a651086b6925b372c685805f000503864a4899101da03844d6896912592ab63d880b8955700b473a46918ca61b343484aa9819608b40524aa78d9a1ada552c66322e92a8e2f89164953321bc0bb47db82b21f6c54c4a9f805a3a1254cc26906de221c0bb481182ae204254bc5ed20e92a562f8913c952709a48834a9190ae3212215c155031a10aa53ec26918d129ee18482548ee309a43b84a77846a0dba539c5e110d5297e0ca8846885743ec0fe441d885610741794a578bc216ca29fc52307a510b62ef842c889b14fc2264a55804e37ea529c7df02ed29160aa8ee881eb1efc07a4a2994a62db2513c269227d288e16a906e94431aec19f8bec943b09b48d64a03891245424fcc02f08061fac6d649f185761b6a4f4c23f1e15271e2018cf7114926a60aa83b989420dd42d9882310861cdc23683b90ee91d5e3ac87570b89264e1db846c9017202c10d48a78942229a4a2c7550eae19d23b5c37508061daa495c14702920282463c37521fa1c8a460c37507ba100c41791d6917f20bc67448bd89423d4245dc2311df521460908850916b2e0c09448a987f2453a3ecc7cb031a1f6489188469147009c0aa823f16a91c9e0ac83750e4d2266391912911a91fce3d187f28acb215c2b24891a24a0862445c48911a9221611982311e05220e27e912f0f9501a63cb806891031fe410c4875a2f62ee2431cbe7108d217e1ba8c0e90a3129c05c484b8fbe43a2424c52307a9211e1188160908308c441ac269102f062c409cbe702c120460158774901f1b042e441a986ea06a23e5c18d0f95202e68387f48fd70dd424b45a589ea16923e6c185239d1f2e13481768f9308b40b047c7904a211429747b989421ee439147c5831a046a074c83d17fe466407480b88f7344a423647b784620dba3bdc23f09121dea3c2c23501491e0e0ca857f86a215fa3bfcc4d02351dee0528c8902351dbe347811a8a8312841ba85408ed3139c06a4765832a1aae39c86ab02351d4614686ba8e730e840ca8be88e6f12841c847358942289c46a47278ede2352392c5010a7a2114233472389420e3a390c5910b36131a2a9c049009a154c8e2471f8ad647ca37ec02f1cc51bae10582110099013e0248c5f009d1b2e16086da8d8f0afc06b46b389a63a0a357c30904a51aae3c787d48d530a340c14685851e4762341d14108d11a065fd8b6c8cff20941c74641970a013231ece830c5f1784744462d87aa374c5cf462b8f56186606580a48c232f7458c80ad14e504ee2b7813a8bfb17f458d80ab14ed183e75286c31d4117f605880af14a917e61a081408b1f)) (q (ReplayFast.packedGroup 6 0x3cdc7fa864f1ffa07640038e69081a21d40c1825d1c9921d6041866506122914115825d0196270a357c28d0d5e1bf2327c083040319943cf41d9810618744c781819186020c63b81550002193c0e5820103b607641028ffd1cd2060465291f100163fd479b840d128e400463489b9176a175c2f5839b03d621d44bf80ab121526e6041895b8cca2b624a3c40d010605540008323103e45e45d0806f16ba3e1a0c0c1810c9f230c041815500161aa40c18f372002001c007825d1cd23fd425389470c96193c1088ffd081a2e9c08f88d30b52236a4a3c4a70bae17541cd86c11169230e041861d0b82272c63d816b062205b4178804104161aa40c185d7064a175230ec28516ee094a192c4ef118508262c283250106251c0cc8fcf04021aa4005820b04120d644e585c1037e2fc463b8007001e31ec4dc861d154a060c4ad863716ce1d2c5e6c56d1031256e04189cb0b5a378a30ec0831396256c51b861d1bc62f340f5495ba10e388c4ad8e88937326e46f24fcf928e06640b54de39032307c270857109992efe7ac8e251d162efc78149b99bc6262c3618e8711a238824c1c9b313061a6c4dc4de59d1a23447134de39c4a23447454c0b9d1a3ec40908f5a93172474470801312b9251e4a38083194a09044e585c106660bc4185817f02cd251e4a38c55128e164c2d1859b13961704041824705e20a141298335066e0b8419c919304962fc46f18665103214ac4c583cb0b6d262e003809511a63a1c7468c0b1d15251e4e585c10106091c178828504a60cd419b82e1001e464c1258bf11bc619946f2881908f2150c4a385950a56262c5af494793960bcc2b589469bcb020c4e585c1048e0bc41428253066e002c19a800f04962fc46f184cd0b2a15c44a3c007075e02544698e871d1a3a2c4a38e809bc71704041866513960a3437e86b904a6091c19c82f097e3199429686fd0596092c5f88bba864b16142e080830cca272c192852d051a1bf46f1825306120bc40d88b77866a060a296c6d916ee14b26f1c36106b2020c0aa85b1051a1bf412982cb000e003c60f8bbb1cd23fd427a849b138e3fdc3c5851f05dd0c960aa8ffb0b0a17040418665139616c46f1828d0dfa1ae435d82530e62126c25f84ad09760c2419c8ff505e2001c73482af07420e3c40d881f0f0e2e8419281830396076c7fe840d0c450c960aa80071cd2272c0c28203040e083400f88d3010a383c192804d08a2472a6f1c1550b0a40047fd8c770016003c79b8ff51bc6129c0c28a4502aa003c7fa8ffb0742002c79b80cb1bca241427189129f0f400c09091d91f013ade0078ff49c9b129c0418155081a0e445d388210242226c7c091ad164e400a51bc74f146e15cc40c4de3894e0e841c7881b0f0e2fa452245c198ee020c332827b194a378c0058083048629140aa82bd05823cdc2e08de582aa3fec0078ff501960e8448e88ef120a16f41d7845f123517060aa808304863cdc7fd8a45048a3ffc15e82c104f6032c0aa891d11de170436189052002138c35d4de3810609ec65282bd05820d9c1ab8183000e07cc0f34c77810631dc13d82bf1949139e27384ed08f126de36189b292ef26dc4d9866d12ed31de00580d28b0b020c0aa8ff90b0a3bf4123824b0486055c81789cb1bc63d4c06980cb18ee06640ce82f11bca0a1432f8e459a0a37ae19c822a9a0b197c35c8d0509ca1b2a63bc08302ae40bc6f5828d001e31da6f5c08302aa3fe42c2824302ae40bc4e58183001e31dc32f8ddb84560cd46eac04102d531de832808302aa3fe42c28efd1bc63d4c065824301a6420c26584a7122516160aa8ff902ae40bc0418dd5033637ac2c286590106055c81781551ff237540cd8deb024a420c0ce907d18ee1b546ed90809bd73d4c77e8c7701a6032c47c4ddb8d8625ea63bcc77045a05547fc8157205e020c77e8ddb033a066c6f18f5301a6032c6f285838cbe160a6f2d07d2102420c36a86c31239378e0ab800b205d37865e1816e9bb708b46eac15502da3fe263bc1551ff230360418617939631ea0fac0830cb2272c63b40df8c2e037c0fa8c0c827f0c54397413d827a001409f4b9b85ba2e6a14bc29723560a7a079c50101e5294e5218a52974719641258ba29ba3153c24c4dcb8626047269bc31318590ae608e8d370a9e307a05ec2b9017904be196812e9b8f06441d086949b870de43b94cab912e43b487b849f04d632ac8cd4dad8cb208a2554cca5048205b40b7827d050e2f0a308c66518d6456412e87a91552089a2fec5fd0c2136ae1d585d69ab3150c2b682f29a77076c0cf81829a33370c8a84d079a0e3e4c7c484ff1f0d341e80d85050a06404260fc66508f515562aa8c1e9317262c5e691f30709262e2a283c70a5509fe121827f1949261e14786be92cb2dcc25f828f024a4394063494b930e1a6434e898a91b7252c4b2805911b5341632f828d0d7d24ee12991350481233649d88eb0026233267dc3f916bd33861208b9b0261334607e8cbd867a08aa640c2f5190132963328226993f15ec3a64c898cbe198c3a44c838a9e4712640c2a91019121e1b091c48907121c241885a98ff244c4c180ab129531ee32c824b18ef089c5d1cba3045131d632b88b708f131c632b847a98d31b343298007030205f435c8b590c520d0c10281e698bf439c3fa90f70251) (q (ReplayFast.packedGroup 6 0x32947778247045a094c58b8665000216c40b2881908f213d45cc91b908fe123c15c833107020f5c1ef902d0c320f0c41587a68663055c1d2902b0662032c47e80b111d50ae64e582f30a2e1464177416582ae05540c08fe301063bbc1259035045a00442c286651396059445b82cb06760e6c24d81570302004481885850196186448e87a50d8643dc81b838f05710cee0ab8181002240c42c280cb123a241436183a1206e0ae625d902a832f060458b80df02ae004481880830b0a0a7c15c8eef032e206460f849b097611fc815831d045a24f4198c39b071e0c3c40d41978b0a272c0cb846f17c50436125810c832f055c0c082b91dde2c5c00880830b0a199423c834d091e1b6c18e821d06620e6c11680830b0a199423c847f02ae060400890310196186448e89010f4a065c3c4845f17d216f448d43318b0a020c3328479091e055c0c0801120620e04065891d120a24042dd819708b6246a18ec15702aa06047f180df0b0a020c4e581ed04810ae604185850cca09d206fc5850106199406f84e701b5037e041858504fe0d640ab8181002240c40aa8fe30cca272c06f8b1712ca31ec0068005206e14b40d7903520561b0c4c583a1012a11844ce40df82ae060406f8eee84ff199419b8cbc81bf0d640c08011019606bc0ab818102aa3f8c5e883550302161404181571c2a037c15c88e681bf060404185850cca055c08381091f2a035e1708cd08023055c0aa81811fc6020c2c2866501ae08a41158243048e3bbc008902b001a002458b82751cea032c06f835906760cf447a88eb00ca01644858beb1191037e0ab81551fc6272c6a381a304fe05ac46481bf010a3852008c18102ae020c0aa8fe30b0a035c77786650452091c121822d045616e44e5831d1a8e068c13f816b037e01041058e150662126c40c847908fe439446f8011000a02fc73a88d30b5a2342008c387162e0044065861900a6240447a88c911de1e9419080df002e2072198c18102ae020c0aa8fe30b0a199406b82290486091c6a381a302d6082c4e5804104fe3bbc125822b069e09d4198434f82ae001405f80c511b639d2198cb170196244c15585d4863b06040ab808302aa3f8c2c2866501ae08a4777822b04ba090c116828705122c5c13a90370196129c05b89130f5a0594187c7a30c3109fe0d188d684eb139c8be4209974a0e3a0cbc1810106161433289cb02ae206423c8d590a2e249481c88a10dc224820accc132065035e0c0815701ae2c5c0028e750b0a056425e902b097212bc24d80830cca272c2d888b709220bcc1d5838107ae0f7c1a7902c82cb020c2c28665139611fc45b41598302035c58b815702aa3f8c041858513962aa409ec0830b0a199423c8819139608740ac856f01f60cdc09e41598fc213b406340d78106161433280d7093620640ac8165032e1ada0b2c0830b0a055c0aa81811fc6056413f866501ae126c23c88190152272c3678209194a1afc12391b1067202346ac8d4702ca192c6d5420982b2020c2c2815702aa06047f1827f13960a2410e81ed9bc205b20acc0830b0a199406b849b08f220640ab815503023f8c81b827503da090c125821d0412252a06bc15702aa06047f180830b0a19940ac869703da090c125821d01ae206423c82751306082627586d681af055c0c0808302aa3f8c0f68eef043a092c12186970152161466a80d7041209de065824991fa247434d89248413020c19c8a370ae62a943a541ed8d2e02a40ab815503023f8c0418585194a0ccc14f819f856e05b20acc15702aa06047f18585010640dc13f815904ba0a2410e819f09761ac48158209071e20843d881ed016d08260ab81551fc6272c1cd8de10bb1067e0c0815702aa3f8c04190370b0a199413f80a9033e1adc367917d122607b60658eee833f020c2c288190cca065a0acc157030216140418665206e056440c86bf032f1e7c04641598106055c0aa81811fc6161465282470cca40dc2db827f015216e406b84b702ca067c6a381590d721754384864b0e9905660c08157010616140aa8fe3206e09fc65285b90152035c0b2819f1dde092c81a822d0d821ab40ac8b99183e11fc33b862b112505660c08157010616140aa8fe3206e09fc65282471a8e07b477785b902b2032c477892511d623f41528197066208220cfc1570302020c777831d05c20cdc19a8f95033e048406588ea8413258c13b419f82ae060477780cb02aa055c47788f511fa07c4152819703a61fb43f1416582ae060404181551fc616146528eef048e09fc2dc86651396068c0b282f1063a0ce41708337066a032c35c8f9511e623d449288eb0ba217340f78121120a246c0e9844b0c2a1fb443f863e8303020c2c289cb02aa31dc2e08209030206740cf800b1e6e0924178828504a60b8419b80071f0239a409088eb01962912124c155030206740078ff5033e002c79b85c118ee020c3579001094e0c3c1248241194a0dcc522809f8196244c47388f909c2027c48742498106055418a8249148a3ffc065891312421394270891d0cd6243a187c155030206740078ff500163cdc04186af2002129c63b8665148a032c48984cd0ad215cc48b8925061e0c240bf822a861f020c0aa824117360c3c80186df12410766336891c8303003c46181550106272c30e85c103020bc435790010016) (ReplayFast.packedGroup 6 0xe0218ec15701c240dc04182a7a056089c145c001093e055c0aa80e11fc605bc09e84650106196481a9111107a43dc1c7839b07060e042a58601093213844bb416581c2055c81b813d000240c40b29035091206041168c851126210c2349111094640ac122c00d162d0606113808282cb055c0aa80e11fc6462404140e18106272c0708c7b001e091405481810106038432c816500021194265828b0ae61ae41a782a706390d3e12280a90302000423284cb01c2020c32c8165051615cc35c86cd0b2616541d7431d82aa091405481810002119426580e1010619640b2828b0ae61ae43668ffb1fea24f409e428b848a02a40c0800108ca131c2d184e30302272c564424582aa002c79b41818106038432c8165027a00040aa800b001e089c79b8ff5048a032c25080d31225038609e800102aa03847ff848900163cdc0c0800f01963fd425089ab122609ee27680d48303002c00084650302126c0aa80e100163cdc000813d1ffe1224234816510761e8c30c822d04ea020a13bc4e1032f152c24c40e1801609ec09e800101060aac0708277032e12241c1838508b20f5c1cd85b101a6001c0078e8b20d6085c83b915301262efa0cbc00b01060aac069890f0516020c0b282ab01a6243c4d88981000211940cb89cb0106091c0b282ab05e206644ab89b11302197c35c80070d520abc020820512922fe44d780ab0b7a3d52145c9b102ca020c145865f1bd61ae2145c16513020004232819785161a740cb428b827a032c7ad42778106059415580e1000211944e5816d033a0a2c32f822504ee002c007816f01a6132c18e8bc284ef020c0b282250516197c0b682ab01c209ec09e8001139612241c181ed09e20ce4005813d212a09dc7ac428b8106059411340e181c205b407081650106067436a82758cbe089a070c1650106272c12380e1033a066436a8d0505e2197c6f540e18106091c13d8165027a000423289cb05161b5466a86d717f2166c2d1859309de13cc0c18041001e175c005800706e60cd40ee83412326316c4e68275086e2f441e8811d177e3794292810309120cec0708f2c8517020c0b289cb0cbe376c354427b82ca020c4e582ab051613ac36b86db0cbe06745fc837304f605b2155c19b048605b2145c47f02ca020c14582ab09d213842768bc1001e45b4005831d80020c7406f834506763d647a7834f1ea90cee00084a318fd0c760008f5b20da422c1d0889885570a2c155800108ca12642c8859d0a9646e41c0800f02ca0004232808321ca0ebc0ce85d503060dcc0058007139a0cd41a183410cbe041426488cd01be302a155c16d033a0aac2cd859d0a9646541c042ab800211940b78165010612648de84e109da0e0400782cf22da002c04181650556037c19c8224855704f40008f5b20da128404f428b82ca020c4e5828b03da0892145c1650106272c123831c84f701040c141658002020c12e828b051a0cec7ad827b02ca3d647aa8585093e0a160078f4e84f7020c29682ab050a09ec4e5865904961a340b6816f03322f5a19dc083051a000419d84a309421736007906c8677020c146828b04f604f419d80008b1712242c545c1907a16ee8cc8ace82cb14b4155819d02ca17522c2c13d00021224514452d810609ec1468155200200041458f37094604f419dc46501a6032c0c089128557020c146828b04ba04f400081550d820aac8008f3709461a94198c89d05731ecc56742ab9396020c63d8083051a09ec36a86d7033a13bc2eb816582da020c142827b1396091c198413d8002020c4e58157148a3bbc0b282430496091c09e82b9050a0a2c14682ab05e23b3c1538f050dae066425184ef12b2266400c891285730cec0ab8eef0572020c32f8a4502ca092c7228373833a060c19a822a857304f40418a4502ca092c1218c8b0dad04f60b281571dde000423280830572088410e8373001e0ce435c813d1e090dce04181650572087419dca4502ae3bbc4e5808302ca091c121831d85e206646ea81828573020c18e833b1dfe0ae4115434f893e26da15cc083148a05941258f0302ae3bbc14682b91e090cee18e8a4501060594123824302ae3bbc4e5819d0baa08ac1428331a2e60bc218ec1571dde2914000831d08fe0cc477f8bc107520e6c0058ef911323b3a198c1650106198c18e88a108fe197c7828f07148a092c781822d00021b0c6428995138a224c372875a863b020c32f8f0502ca29141258f03048e055c777838504ea3bfc15cc6c31e0a055c777800108ca002c0078ecf0996128c4d94275833a2fe42ff8d14832f26ac0c0c00f0995059613a81971e0a055c777800108ca020c0c0828502ca08920c0ca45030205bc4e581c284eb055c7778583010507d664586d8832f06040ab8eef148a07d462e86d48303055c7778c651489059619c800f027b002c26580df9296260a008c3a10b922ebc1c74001810616140ab815503023f8c000824306923292000c157030205547f180830002185c81a400182ca11fc00080df02ae0604008903102aa3f8c04189cb063a08b412382cb1a8e3bbc09e90370d863214447889310b21eac05281970b9206140e1816a832f005400c88e1041a257209ec58501060a3c25f813d04a5059604185851396307c5f18bba8003037c04185850cca065c13a81570302020c0aa8fe30b0a)))) (q (q (ReplayFast.packedGroup 6 0x168429286d51ada35d427f8d928e4b172c08985f58b3216ac3068053086a193c2d3836906c60db400687250ca217d42db875b0b96195433084c90732173c6f445cb8b3205340a783630b420d6c17585cb010d1d6e2cc814d029e0d8c2d0835b0cca198c292808701fe0bba3a7c5990b42149c17385248e4b0d6c2cc860d0e9e1c5c2d58053086a0db40f18369029a054414f872514e22c4c6ab8b9c8e2f0da41b1836d06b61c5a372c5990b561834029843506da0d6c0f1836906c635b46a3840703a21b92392c36906b60a7c0a9814d080e21ec6e68d1117511c5e0e88d468dcb054c0a88a71142a004c5b146df824205343bc8b208dab054c0a68a1b14651b3e20084071981193e327836d06c62df40e446ad88062ee2338c46f010d19b61bc83771b7d193e1b1836d07ee0722325c2e9159518fe1ba83771b6118ae07687d480030004529461d8002290a30bc0011b8518460008610871b00041c6458180021602300c0011259135e00084d6891b000424645b3800229ca2d8c0011359166e0008a568b0b00044fc43b980020ee224bc001092d153600091008a8300043b541a9800206a229ec0010fd514b600088c68a5300045f344f380021c92261c0010a7912c600085408257000409543b580020ed2221c0010ee9103e000840e885b00046da437380022e2219dc00108850c76000842c861f00043b64073800201ca163c00110c90ac60008c6a854300043b3429780021d8a145c001221d09de00091588443000443542078002449a0fac001056107b600090f283b300042d9419f800245a2001c001000505960008b8082b300043384157881a0e4207ac00101e905560ca81911a5d00fe000803e81c3054c0a680e0827b45bc49d410d81fa14a2076c0010ee5038658880e1142601944fd40e182a605343cc40df89ea0b24043409f8b3205340a785a10a4e149438680fc81332e34040408385d2021a000c15702aa020c0708fe301be0004121819e800303840ab80830132197c81b80df043e19640aa8fe302da05bc1038001069e0ab4145902a8003037c041821f02ae05540708fe302de197c81b8659027a000423283830702152c1678499191613b4145902b001a2c5c251809e8133055c070800101da40dc086847f013240ac24f84690c3620f487b838f07360e043cf83e702b102660ab815501c23f8c04189cb013231ec18e409982ae05540708fe301be020c4e58ba302ae03840769037206a0264361903107520e042db80db8be6174a04cc15701c203b481b8001013209dc11089b2813303840ab9035021a11fc076903701be097409e800108ca020c27491bd0752036c8dc854f0a9a40c448e89bd1266271404c897b190a08744478995112e1b94351871720710436070815701da40dc0aa8fe3027a000404183830736076481583a9206207d40869035091205920ecc0df04ba055c0aa80e11fc604f40008083093e0e3c41091471136444435290350d820432076c0ed01c2020c06f828f0512055c0aa8fe3139607b414b40ed81c2020c06f828f162e09740ab81551fc604f4000822d0496087481a848901a6186406587a50f4624048cc883b0166454408f84f501da04147ca418191160c3c41d40df82ae05540708fe3027a000404185b101be1b0419d902b030240d424482c7045a090c0ec8373111e224c32f90f70f5620b442180a508d2222c064849b162e031c1158005066e39d4150902d0b6e2a8c2f78c9f0d7d0b1e06f815702aa03847f182c7010609d41b9c001027a03840ab8181206a122419d902b01be40dc36b8cd5093e13ac4d54345840e06ba19dc15702aa03847f18083139631ec06f831d82ae05540708fe300021194645831d032f0e0c0cb8380863b322c15683a90d9605b2163c2c502d907660ab815501c23f8c041822d049619dc81a40df8106037c32f82c7063a1aec35c84c309620cec1648001027a03840ab90350912126c234883b0f4620fc4588b170e6216c42db870901aa40e4065861903b21bc219dc0832286037a18ec0e102ae40ac000813d01c2055c16390350912020c06f865f0d76126c234883d21ee0e3c1cd8276858f020c06f865f02ae055407091891fc5092635c870906720bba122c659231106060ab815501c230347f141658d8626c206fc0e1027a059406f80cb0489037e0708157206e020c0aa8fe301be090c0b682c3034a40c40b2818106ae247412486c30ae61d2c3a782a7987240d20c0c0e100020604110c4a3048906060ab815501c23f8c04189cb13661b0c63d903482cb03840ab81551fc6037c0418243054e40da06fc15702aa03847f19037027a00040418181045a092c123903509120594815849f222220f441d90f70f46215c1c780a5190a0e6c064903104ee174c2ec80df041e351c1a28619018e2c5a0b2c001027a03840ab808302aa3f8c0c0824b206a1224116903702ca126c13b8469075220ec548903082cb000409e80e102ae020c0aa8fe30302092c81a8489206e272c06f82c7074e0e941d4903102ca1b0c3318221136240e445089951ab2271437289bc858f03841c190e5001a002458b82af067506060ab815501c23f8c81b800108ca020c0b6816f040e0c740c086590cc60d3c1c1838104ee152c06f8499058e0034276833b162d0d3e1d481ae84ef0004232838304ee) (ReplayFast.packedGroup 6 0x54c0a783751a3e0e5c6478ce522621e8c14b476181da1f7a325c151029a022c325849b001a031c1478d751b1a127c6b347178e2e3602392c153029a1daa325cd750066172e27a85af86f2192a292c9ef141e00ec5164017811616640a6814f0b42005c29391d30a49005e6b6800d0112022c005803309ea0da40a9814d06c616ac1b6835b02a2359c6a380050b5e078465c840300a20efc43f8829093643dc87680c7177209740bb801700322772028c153029e0f5c2e58051191d19fe076884a8ce343dc0cf408b8116357a327c51f0a4619fa325c77908d9022e006808b1acd16963f08d4c85cb03b4172436b829a053c07f42ed91721fd2174c37508060ab63b3838a81f308c41b5408b811616941098369029a0d6c0a880050c960bb4174846f018e002c14c84730b6e11bc10984930b321c9407c85eb23e503e628e83290e0e46a415680f885d3022c109836306b6021c39282e885db084c04582ed16e616941cd836906b6002c14c814d02a2031c24d862586ea1892325c08b0b4a0e6c1ba8153029a053c654864b09260dec669864f0ff203b4019804b01fe287a327c235011605340a88c61043209741648671018d192e1ba808b04260da40a6835b02a22dcc1768003104a0e3c24d887b018d0bb60a6814f06c60d6c019808701fe11ec33082ec8b4b084c0a6836306b605442d2864b0c9e031c3b08082911f126c20747618ec20e0a43fc403114a44341df464f8c961694005808b042616641b485a106b60a6425f865d08fa2b64295464b8116192c25f865d0c9e11f243ac3e70701193e32e8381079216da325c5a50016022c1098369029a0d6c0a88299018e192c23783828c970d8c1ad80828b4b022c10987248117022c6ba44c5831615fa045c64f098a192c43a8375042605340a7835b10fe03f407f82c90066223c2d286cf19be05bc04591870cfd1b3e3678c2e8b4b08d42d2488f84262bb243fc2130915193e3258d86898b21d41c382130b4e16640a68151098a21fc063464b8426169c2cc814d02a2192c327814d029e194c07e80ff111e1c3c2db488f842619fa327c2130c9d192e43f89fe8917122c3c5864a811f352c6dd859902a6053c2d5836d06b6330421b81e903a2023c4f3805b157521fe1b4835b10f7002c14c4875801a359a327c64f091520fe1d483828b4b05340a7848901fa03fc16485a48ef3000c42247638e1e22ba367c0ed0ff119fe6d0848a8c9f22bc2f8864a891716642454625800619fa308c6b90c4a174a2e5c153029a172c308864f007627d40328a0a8c9f054c0a6814f13ce01944f14611829a053c01c805b006e2a3a2e5c42f006e1de2217c153029e283401d89ec8113022430880e186521db42e5408981121844327836d06b621d40f380e1033a1aa43b18ad90b95038607085a70c9e16ac41f83af0b3210bc43a8d6302a6053c6628ccb199e18f466086cf0742071c5bd8a2515ba00dc63e40e186da0d6c41f887503ce03846b34875800e022241fc00f01111d8e32e865b0ec5184604480070112003c044800b1ac6184441f8cad1a1a342468784031a2e059241fc089001618442d38599099a16ac218883f10e6358c43a8cf11952100c0b2487590e6032c52e8cb890e712842538dd6907f33046de8ced1b6e032c2518a5c8c23359c308883f094e363241fc0890016340a308c0890016340c41f85a70112002c2cc84cd177620646b1863f0b5610c427a847f0cca16dc2ee861114ba271c435c0cb19e118463088ca88fd71fac656483f8112002c044800f0c7e359c6818d63107e367465f8da9080621962538164907f358c32780891b1a09b425387ed054120760ce818281c303846bd47eda1ee225c35286c10fda0e3c1cd83a11782332a3f6c8a5071e0e6c1d08bc11b8103862d385990b560e1c1d08431075e03823f5c2b119511f8e13482731b511f862018cb48f4f1b0c439475b85ce1484043474f8e9e36c43678dba8e9f100c2068dc48dcb02b40b240f98dca3602044c0f9000a35140448d670eb605340a787a70fc203f4681874f04021c92380c3630b420d6c380872f19fa0baa3f0c7a70eb616642d086d51442149a3d3c75b029a053c1b1835b010e03fc1748aa50da91d3e16484f50e9e35d46c48d5e8f33006400b89d68ef305340a78abb00b22a723bacbb90ecf000c41240f9811216642d5843106b603e46b1875b06d20d8c1b68d6d1a8e32e46b384030ece1dce1c0839b17c91d9e2f385ff0c691d6e044864f0b320da40a9814f06c616ac1b6835b085e078c03881c71ada36046a38cb9191e1b3c0e88abb142a00dc1b6835b03c616642d5842f06d2054c1b181511ada36046a38d671972178436781d1042e29c400a8a148113022436a875b145e192a3adc0890bea1b562cc83630b420d6c36a40898ece02246c0879f0cca1d6a3b6c65f0f3d1dae5ce8a1100b62c323b3c7250eb51d8e2cc83630b420d6c1758525010d192e2cc83630b420d6c325475b8b3205340a785a101fe149404f8ad88e4b05340a7836306b61df451846d585de14ac04345f58cc62b62044c089001232e2044c5f50e4a02242e8c65f15b102262fa87250cbe16642d5860d00a610d4327814d029e16841ad874d0daa12ec1cc86bf0d6e206429580fd043a05b42e880888dab0d6c2cc860d0b56014c21a836d03c6)) (q (ReplayFast.packedGroup 6 0x44604185a70b32054c0a6814f0b56054408b8a4f13c229b401a8c9480a3358c1bb8003105e02241b6835b1972364c2f183c507860fe446f805081e300d463e40db86d6020e06d80830da9037e3e18ac4810704f46c680831ace0c0c68f84a703be053c0a98d7681b7347c09e8d8d027a169c00b85990106133406d80df17aa0c0c0a78153072e13241b4814d06c60db41ad84f310e6122c0b287df07f202040e580071a16351a06fc14f02a6036c1cb84c901060c0c0a680f10242037c21081110fc224a2088c0db029e054c1cb84c901be0444210c303094e077e67d816481bf053c0a980db072e132409e80831b7a0dd406f40f18606053c0a980db072e13242f8813d0b4e005c2cc8083099a330466b8375094e000c5ea87c71991036e08680830c7e04f41818153029a1324210866101b634b46918d25094e059415083f90806100487b8cb11a56149c0ef808081bf328466b8cf90212037a06dc0830c7e005c21084c909e609dc3d482a10b4e04f406d849308fe1664266808901e2168400385a48b4332842d08de68b4b43dc181814d029e054425385a50db232a463e810911461f0c3f68cb28db30c0c25388a51ad9169618184a71b92229466940f18842036c2498c8f1b0e04f42798089010618fc00b842109920c0c13b87a9054243dc14587bd0cc2036c23f85a1094e0c8c29385a501e209cc45287ea8b4333e445191311a7e08b40b745278606054c0a6836d06b60c8c1fc808122ea078a279c0831acd108626480db08fe020c31f813d060610846de8db71a4636c425184f2899323bc68f4421827a0c0c43980830c7e09dc8a384691ae9036e09e85a7002e166404184cd01b605546b38d5b0606020c31f813d10e60a8487b914d071d055633084748223020c691882901be330206dc13d0b4e005c2cc8083099a16848df408381b60d8c1ad80830b32168408881550a5644f4293415582aa166400b85a7027a1474264830108421bec32a86d90752360c1e383988db316ac1b686511201108608885b687970e541c0430188422d7a0aac00902220d6c09e859906da1d2c0aa842111be18e20aac0db06b604f4004814f02a60e5c00b836905360c0c1b681e7001e32e46a287170fc628440428c8e82230d6c00b813d06d2036c14d8303022200241e585ef079247c41c2800f060232e40aa8d44822316642d085e90a5504360448d6881b704f406d836906b6005c088810c81b71b6438785b7027a169c1b4836d0dfe05bc0b5824b0dae003c06d470f8cc6199446940db869e06bc06d83808dff0d8c1ad82ef15460222086c5990b42021c12985271546043236cc6d90bea234a36cc13d002e0d8c1ad86d905de003c49d46d9827a005c1b4836306b61b6460f849311a11b66332813d0b4e0da41b1851d11f21c3c37f8ce104b6124c345883f0db123e609e801706d20d8c1ad88af11a3096c0888ca48d63197c1a6849308f61c3c37f86b104a504f6089813c917310040b2487b9bbe0dfa09ec36306b604f446847378ce21cda245c0ed0c2e0dd46db413d86c60d6c43d848b0cbe0d8c1ad813d051a479209ec35b0b32122c2d0852b11f21d340a78153072e197c1b182ef04a609746a28905027a20a445c85b7079601c209ec2410cbe005c1ad813d09760f2c5dd86b707320ea41654905860605340a78151120a0dd44748929015a24bc25d80cb19d92416245835b06c60bbc120822d006609dc3d48ce518a60c0a45cc375117124061f385eb0c0523f62f785b68917122c32e85b70bd6122c32e85b70bd21b5204cc59902a605342d580988d631ac434548f98bde45ba47ac7251ae923ce06582770f520282477c027191d23ae1e185e31b25239e46d88e1006e00ee01d89d491c3054c0a7815111b628fc01c89ce81bf0c0c13b87bf01bd235e25081649193235c46448db829e054446d8a4891bf003c0f048db82a60544535803513b503c6013830319e2331408480df824203c406f88c291af054c0a6814f11ae2a6c01a89fc91af054c0a6814f007600e44f148d386c60d6c468c2ef0219233625185ae9193054c0a6814f16122a3c01b89f4918f054c0a78a2b172600d457048c3824243ac14548b9991e32e456a8d80821b021c2cc814d029e1684086487f894216ba43dc2ef010d212e8a88bb908fe44223cac68f04411dae3b5803c8c9f05340a7864f01fd1dae3ca828a8ecf05340a780fc8e4b147c1b546df81120122181c0171a0505563f181550e4a0744695415582a605343f186df02421c9402e89f68287448c08d412d804e03b2087c787052d03361ba876102e9023e203808b8bc210ca00bc01702aa02246b48c8e802f001465c808b02aa022400b80a906d2054c0a68143029e0d8c1b6835b02a2002c0f081a718f2351c699818b010a28244f289d313e6281c50285370606038c2af81ef039e043c09680cd19fd022e0aa8089002e05340a7816b0ece0674045800d000a03fc6b486d5154a1dac04788299a461f86676810919251dae0028cb902aa02240a6815102de005c043808b043a031c24d840f1ad91d9e0aa808902d60da41b6800b035d055600b81ac818b03140aa8d528c972d84503801514c903160c581911a71005e00b808b06c60d6c3258665001a147c28e82ef0456359c062851f06b60d8c28e82ef04822eec23f822d0066) (q (ReplayFast.packedGroup 6 0x1de63bc84688f8314048a8802f06f21de23ded0e70fe61862256c65d08f611e428584ad01111eee28f83e907be0f942478089061a15d42bc8da6861b041407f830d18611df66f68bb10ad60fb443a815d070a13a48dc80888e27080c0f08357035d087e3618a8b033d087610e821f0e251d9e13591388eb71e44010474f81fe0cdc081474b84d61e9a392c5e3212d1c7e200846b0b3519de33b871790ae07d2387c7011ee612f485c4701897612fc7b346ff86f2009c13b46fb90320bcc60f46e581f6329c4b2449d8be2127236fc60d03a21ccc4b0898d06861d2236cc56b08691b5611882351f1d19c611a82190fe60282336c4910709180e3018dd90c0d0ab61ba82ac8c9f00bc0138e1c8c7f00bc0138e068c5b00bc28285e306e5189e0c5861584d6218a2e7c4e30111172e10785cf18290a661148298866f0cdc0a0404588ba0112055c5cb015629a40588a66815702ac0568b6a8b972bfc52880af15f516b632e84b708f916ae2bc8bf68b4f0c2419a8086861f13fc18745a58c8647ea2d0cb5f035a025c43a4599891e02222b0c39508a60eba2aac3d1012e0f4a293c5ef07d20432292c3750ce2466a28bc273094e02da16fc49305bd14467b88f3904663d7a259c62708aa022425991de89e70f5c163441b88360222266c3f7070913261bb8442819b062c066449d8a220f4a24acf1f0462429215fcf1104663c9a069c2bf01a5122e2b58543091e054c04480971a41113608488c281f7259425f804901f62062217c56f0aea2062210d0e922ce02e21b2c5df06c910763fa883d18c50f6e8a98b6508fe2e121e5c451078f0eac1c0436d88f21c7c23e436b87020fc4078436989fe0dca181c30308f10d8e0ba835b8fee0e4200bc01718f50c0e00b88b685e7005c2aa42f1802e18b216fc01718e9088e00b8d588393005c60d41c3802e2d3a0dfc017156d054e00b841c82a3005c24a414f802e06fa0a6c017038504f600b8af08223005c5e1410d802e0f6a020c017008103c600b8ac881c3005c54440db802e145a062c01705bd027e00b87ba8133005c4304097802e16b2048c0172395022600b82f2810f005c1784083805a000a038c017010201c48b8408187be0f42038cc1b07a901661f383cb16bd015e1f3838480a3108c5af4049851e450a022c045012d00ee0b583810bfe175a01cc1c1041e05aa01ac5e106e500ce28c847c802f053c0a9804900b200cc1ba80ed0ff2020c0a6814f006a0b2400b91d30bd20c0c6af91b7230e363201ac7670105005e00b803500b200cc1ba8003105e0f5c06d84f511d635b201ac0830e4a35d402c8303094200cc2e580da802f014465c8c8f00e2014404180170b4e16640a9814d029e00e439280db098e13d401a8b5f07f200ec02b8b41154200dc500403b87020e6c0a981510076015c04089de80af015c1814081829e05445268037150100ee1ba8033060602b41564039802e169c2cc85ab011210c446480390e9e016c01d80e1099900ee18188c9007602b40a9814f0a4901c61c38059806a13d406d403b82a6054446d803b11c10146041814d029e03fc02884f502a6053402c83f90102072c647808902a6054446488e7060600d41ba803301da1f7c00380ab21d2351202cc08902a6054464788c911ce00d418180330dc900e60a788c7085e00e401b8ab280a30c0c04180db09ea00d4048807107f21c940288057894235d2028c03502ca00ce01980da80930e5c36f403580a2359c24d8303006a02b4007808700ae020c2cc814d029e16ac1b6835b0112078c04c843522e203fc07e808d06d20db40d7835b03c6054c0a7804902d6016202bc00f02a60da40a6814f06da022404f81af02d6012406289f3151a015c57b4087860200240a78303015a126c041814d06da0d6c0f480f1010e03fa078c5ab06da19441b481af029e054c1cb8083029a03fc07e808d00b21c0448040598b560db43288369035e054c0a6814f06c603140e489f315f22c145468b0302222bda01ac5990b56002402c80f1086a027c007808906da0d6c0f08034813f020c0a6814f107e03fc3cf8473013d00d60a8815306d2053c1b681af009205ac0628a3d13a6298c5329185006a3542078c08909360db41ad800f03c235a48b8836902a605340a7836d02a206bc0b580c5147a274c531886901e10166041814d029e0c0407e814f02a600240a8814d06da0d6c0f381ad021a28ec4e7805914810436041864f011a0c0c0a981510bd60f9c09e80b1021a088c4ec410d8106193c0a8810d006e29e4111c2230b6d04f60418725029e054c1cb83b106060da40a6836306da0d6c0a889d114c229643a98561006e113424e8c96822300d430a8c9c80b3016465c410d829e054c6b8408787520e641e3838080af00d464740519ace01440a78153072e002402b85af11ea020a028c051010605340a78087021a1f048e9877d001236dc2098d98810f01446b18111010e358c2d78cf2810f020c18191c90a421d6c6768cf10976021c675837719f20b2408bc0ed0ff246da088c08900a2020c08b83770cda1484088411780a2045c6b38d6301060c0c00b813d0fd632fc209826d1992335c0efc4bb239104f61818d631ada357c158842d04da36041948d8c82230c0c4358110822f0c0c6b180510106476412e82b080a329fc6b380511ad9) (ReplayFast.packedGroup 6 0x15d61bc877889cb16540e44463a1ee118c1c744dd8d7e1ae439085950aea13940444463a1da466405b801902ed0b7600781aa8567118c16e40d189ba0acc0688306921f09a407c490b96d22032482c4a31e9d23e6016905491eb036c88a48ef84623bf228dc51b011113b622887f3012213b2475c3350081082e105865090d315142b480888f0321a44ee89d100ca275a06fc0df0f0202c40578a3a8edf1dbc77440d198960342473c4bb0731238661e8c2e91bf440c14148db8412234e28c808891a30a3c02484bf011a231a464c40119ee346a463c6650d7d2316280842c8d6b0a4414080868d1314848f48b2705ce476434491b50e2a0cfc2f686b5146d19ee1f391bb10e917de2a885f70e5e19ec2db44ad883e105404484eb0959230e32e847c88d70e842358282916f05dc0b0886b84ba227a14dc29b010e082c5ac45d38a3e0d741e785b5083e105423d847d0e9e13842a7808884df0ea42e984eb107d09864358b5c83f306441d084a10e46301440d826f04c21e1c8918855003e31440b085c703f21f9417e915a871b0dd41c6486786ea110a3e1c65d0f3d1e361a08bca8edf062c0ca8ef08ed7003c006829c8e6f1d4c8c74675846607d442b86748b2b16542d184c68e2f027c1c04711847e32140c6876f1129132601484c88d9717c41e6467187be02222fccc571b2e1b4a2a4c18d1025083e27582cb23ea089a0d3c6cd183a176410781a68a630de40fa44ed8caa17a438844bd881a1cd222ec3790e6d0a4e2498c7085070dd40ec4081882a020210bc32f02a210645af420d8d761ae419c8aac841311f423d814b896a05262488088828f1c5c642404b809615240264145851a476209bc41907a101fe2bc807f0bf103ce0218d6501e6003468040f381e6010c6b280231ae605240a281370f5a02cc12e81471a8609cc1348d8b1aba19743f08bbb044e1aec3e1834d0d95051e021800f1ac904de67180431aca1e1c3d188b7118503ce0a4814b01e604dc3d68787003504de0218d65004635cc25e8d01093605240a280b481e706140218d65004635cc25a800f1a8606446bc83a91afe0e04036c45b01e1010e1ba80231ae605240a3814b008611fc67180a30f4a1ea43c48277003a0e6c5858c8d004e00a468e8d6b008f147c0d64043804635cc0218d0100da126c23c86611b22011c646915307060e146b5839b07ae178c10b8866808f008c6b9806d093611e43308d91069a36145dd8d5d08ee0dd40a4814b008e0e6c00e87890f0e0a8440d8029177233ec6b54047804635cc0a4814706fa0f5c67180470ce235ac16a851f1a3901b68a68149029614c2023c147029600a43b54043829205141c1839b0086082405a4043804635cc24d84a716de362a011c14900863404011814500da359405a87b110421c8c1cd9199107a32bc46a4043800a32dc023847f008600940168c8d22a635aa03bc147028a03ca023ccb7008e00b42d08d6a808f01b46b2800b1a86008c1a58b22808b178c1b4404386f205240a582a10f12453400e402380da35942508d010016338c0a4806d1aca350c0118d310316052c00d878d0f52127c6c584a11a02231c495402380460e0c1c0854b07ae01b46b28d430942340424d814902960a0c022816b02de08b487280c7008e0c4c6718dcb238a231460783f1008604dc1c4800508622772023c149028e052c4e78a4708ba08341c4809500ee292a022c3830702152c0368d65094234041bc8149028e052c0a28045008e273c4f189eb07420e246bc89ed079615e42768088808f06cc1eb804711910a0e0368d65093e362c2508d0106f2097414782930506357457981b3029e2326646803f10cd231e1168231024a3572011c39b1a86008c0c2818b1a6205b41168ce3118b05240a5892b003a1e243d24023873601b46b281490296008c3c3881b17720fe44628b5f1ad523160368d65094234042018867800a32da036c149028a0034680806d07360ea46bc88b70f1a1e3c3d88871016a02cc24d84a304ba362c0078d43032209a46ae865f101f203c35d406d801e350c1c1800d1a0211fc433849b073200241fc8cb700da338a20dc429083501b60a481470296051405187a50f121e5c8cc801b00da05cc059486788fe05240a288670169230e6578b52916f05240a5839b0752008c6bc8191001e350a45ac5e308060da2298c5310039227e1168d5490e70a848cc80b48ea3127c5ca83910c3619bc5f747098f6a227a37cc4f5138d0fb61368c5e8687066c140818286171b0c253826d11690b7622e8606848b179c5d883ed038e2ff421389cd0c0d078e0d1816a82d30a6c1aa825482cf078c0b483430556076c043830b0b4e05f40b341e385ba0d0c64482ab03c61d3455687490b260a343a88bf9048a1b6a0f1c2dd068605a40f182050e121be4302486b918a0e420b4c343055605a464482dd0452091c043820302d521867a9854120e105ee2ee81d882d30d0c15581db010e091c0b4817b044905a615581db010e091c0a68168889b009422642dd86860aac0a641e385ba021c15581e289e7100c01684f307091fa62d187e8905300b42944069804a021403482a08fef177c0ec47f38ad6114404447ed89de1b5a3f5c37905411f8e2b880f08fc30ea425d865d073220fc245847c82230ccc0b7816d056e04423e1c4eb16a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x308453d4423925e24e434c8934882b0fa4186441194463e920a4c4e102910fae1ba906887270fac25a84ab0ce210541c9814b06fd0fae25a84ab0ce20fac1fac3a507010fae25a84ab0ce21a4c1e743cd81021a4c1e643e1813e303a1ecc4230ba50e8e1bb8eab1c720c6c04288ca816f09b405b426784ce236218dcf7101963c7a178c089058712441fa42a38242250a133c8e30cd62392107c3a5070506fe1608cd483270dd4831413f86ea0ddc83140e3831a1852067c6710bd6262c06783d081b3036407140eb89ea03aa071c5eb037e0f4206cc5eb07d60f8443482f0819f10543494037806e315409f83ef07e6022425a80cf09820fdc1bc83771e323dac004876901260364071413f870a00dc62a8381074a052c01b80cf02730ddc1bc9070802738dc6fd8e1703a2004a071c0cb119503661bb83791c66021475340cf8bd6015c04081c9035900de01b80bb86ea25fa01bc0bb006d02f6336808881770f9c2f5838508de0bca01bcc55006e033c21d83ef017a0e141ba8377019236bc6d9847f08de124c13d90e51bde42dc7898b5b015202ec65282a305861c3c84d816d0f0a08d480687a90f5625e44b98955128225f44ba87d31126099c0c9855f0d8a14cc61580d90cf1033e01b8c55019e124404484b904f5033e1c2803718aa0fcc04484b90ed100de1ba83771e260b7c0718c55006e033c04483f30709033e1f78384806f0ddc1ba80e3006e3154248846f011210ec1f780cb019e1c3c7b3870102720eac3268cd882730ddc1ba90b71b5e36cc62a90b50d861b4c4df89a10a660f6441b8833111220542ae855f0ab627244a789a718de12cc48d896d1382183442e40e3806e0dd41bb84b91ece0dd41bb80cb1e2502de3408c60806f0dd41bb8f1306ea0ddc62a8379093600dc36080e307e60fbc0448869096e277c25c8f67016e09b484d8665183e083c2db849306f617cc66c40b7816e1c2435240e3870a242401b86c106ee0dd46d78db3092210fc21e837706f20dd424d847f092211bc23889190a66156c1ec8831106620e442688150822142402980dd01c6028c47487a50232137c073c39b1615038e06e80e301ce23b409c8902806f0ddc1ba8daf1b660de448f82df216e04fc23f849108de246418d89090a66136401b890d0ab610f41d183d90f5a20c43d18839109a1e1420885092136014c06e80e3194e23b201bc37506ee315404f8571161602247178457006e232a26cc90908de2464248847f01461e948cc83a3087f1c5c48643a38a660ddc1bc83750936156c21e83d9106220cc41c884d102a104428486c50e1e048405a431b923e0b7c09f846f123211fc1bb8375216e36bc6d9837909360fbc1bd80f10fc6241c2ab84b70ae6277c25c890d09b2249c3618f67087e1a6c1d180b7104e1eb442987a30a6e028a09fc37706ea42dc488866b0cde248c47d83850aa20fdc09f8e2f063647a447481091f81278632b879e93bf430c25a90b893bb0cec66185248a1b1984248850d08f5276e18b89d713b30fbc1e349d78cc2022406d84b908f9137615784dc8b83170423649d584560c2411349d1801e40ba3aec75d18822742349c5150d2519c61f5867093a709cc8e691a30d4d27460c885c6939f078c04349cba0b21d7481449c78332066c04349c58332066c0e1824f010d085e1f3867b035a0e148dc8217093115962ee86b70aca07d246ac723198623524e1c49f114926f6015886692e325c40b049b9845a097465249b78bc608824d9d1cd13631e643ef49af8a2a142c2cc8bba927b24f46038c9a80231b0c24f8195002126b6368825a93570b0412d479986ee1e624cec02d08061dd24cbc5e31c391c66331822b0e321c542f689969333307c1208d3702051f1e24f84890ae91be624f87c68cff0d34149849b0df118ae3158db889c70adc15e8ca4834316d400581a10da21aec48985d9098f138c263442183421b4462d85d48723179c571406186ea018421080b9174e1ec4031827680c30dd44cc882507220194030867e9333458c1a5805f21d126562068322931f1004191498b9ba60f4c1f58088884b10940444873824200ac0658872821f043c0104987832a02aa4c1c5e30885260608d8c4d21fd020e04185b292ff0de4832495d84d625721a8c18d06a122461188891108d0d461a8884692f71fd487347958f2a211a3bfc77f140525de244833a86a30d443ea459b86ee03b42cd40e58a02280a053c23f02361f543d588430912280c05380e50c2d258e135818d12bb2fd4663495984d6205a4abcd19014d252e24487bc929309dc3d486188f3300b4076464b832207f2009c64b0f32284c0098a6e8d27142c044468d846624f2275c68d0d2613ac8fa425989d2088a098c13105de09641998ca4928f08a40888274927b06540b0477586ea1dd2464c5e1119105a615a8168896715dc259430f8bc60c3a49dc28d1a0924ce2f38c3281d30dd4074492d86ee2cda305c60b02dd01de01780769257197c4c3492585562fc2490c653154d24762f68c468fe715143f9491b8af62baa345c0231ae5010e0218d64876b0ddc1da44d786ea135a18ac6cd0ca61a2c18a8690922f31a40c149138d7615cc35c45cb96160fdc0e38bd11a9e172c8c6860a8ef3118458d460b82d60e141c088a10c1618242f385ca8e430e840c8875b1935) (ReplayFast.packedGroup 6 0x1b4c00481090406035400a837702da0c445e8825507460d5c0f0896d11ee2f2418d80b0844704e4248836c8407004c88e820305b9084608483770a2202c44be4203801204e400980bd006e44741a6858707020e141d28229001e088c108800d09e2042400a837707461c4c4b3896d11ee02c40578203053a2582114c65d0d6e09644614203801e004c1c083a5027202f41c28491011213c401b911d069a161c084801509c610bc1a7831b040623da111c01307022f4c108c0090ef104e60848138841317ac304410982120dd41bc805920c907266d2835c8213004c1c28109002600dc1a68119027a12cc0d6413f823204f622a8b5e81bf124c1a6809f06f902ee16a821880b717ac48081ad01be181a00ac01300b6005405d8109225a04641b64131892204f409884b3009611841c04131892204c209ec51f0263206438b8da2802b005409f41198bd630a2085c419084902ee00a80ba81bf0c6408540db86ee410c78d90131eda062c2844015801e0054004837701b63a0c0e8902c81b7002400a801306f20464040c0bd010101766e78b5e80b7004c1c0805d002a1834009845f070a13a406d83a9182a082c1ac836106ce084401c813d02721bac00984e9006e124c2488089001a37bc12d83a9057604f40e58377072a23d439780090c120e8c2da820911b609642b781310d6e037c14c822900b60cfc7498e77110639b209ec01500260de40408051023340bc0e88e8481b70ddc1ba906300260e1422f832f09d20de41ba80890922419202ec0150c1a004c06d800f0232117c1c281c9000e01742d483ce8233003c009837f10ea017206dc01301b621d41c2845f001e001c2aa85b5023202ea06dc013070a003c02ec37706ea3c4c00a860d000e002c74e81eb139a3d9c13d80cb121a017446540658a3e0d741e790f107b10056009801500ca04f406d838482ab16442c9849881b70de41ba90650026123c06d413d802a0faa084c01305f1036e2f783d107a6105c3494065827e005606d813d074a0e6c00980bd010204240e5801506ee05541a682bb070a1244044800d0546003c111848b08e618dc35b90c5219a433c82280651edd0a8e1bb88c3001e0a8a15dc34d074a02f462b86db0cba0aec1c286bf0446230a151c819054610a46d2863486db004c1c242a38aba433a0aac013096a05241c2413d80260e02093c491029623d446d836d073102f624783a706fd02060938081079a107c05e4127872616d423c8381074a0466259847c8213005400980db02120c042f58393069a0204105865100ae18241b08bd509221cba084c00901b600541bb90750396004c1bb800d05be003c4e680370c8a0e041c2879f0f860e6c1d3839518ae124433287a104f6022414e857b01be016c72c8eab1cee3ab4032c2730f4d016e0e583770f02016c032843f016228d206fcea91eda099c3c040db82720de4180907e802b4474009c1550a6e004c01b80db0a6e004c00a80df0a9614641cc857907ee0c3206fc53708a20e6206dc45708b20dec1d388d308ed005622b84770a32083c8f5808880270f9c09f80370a8a0f9c06d84510026470425686d880270f9c06d84510a8a00341bb80150752003c1a684ad08ae1b642d58383062e024440c813d04f61dac08c86d706ae0d9c1af82c503d202542fb8c830bae17fc2a98013024e39247328e590212037a08cc3a9070609ec007854507ce0ddc3fe83f70bf604640938e491cca3ab42118dfa824f0ddc1518fcd1e42049c71d401587ce036c2288545001a005425684350b26035200ac3e701b615140068377002a396421e84ad17ed10f61bb83e70a8a3ab475485930af215ac23a86d31d561b0c2ad433f86ee3dcc058843c802b036c1ca801486370ddc133831b0d860cfa18dc5571369099e0658f1a81633dcc7b686c31ee1005606d845107ce15140068377069a003c25684350db216ac2c9857710321b4c14e8015124e23fc47689150d3e02c47b94015869a0f9c1bb831b04ce0052256c4510852152c22b8b3c802b15141f383771ee63db47a081910d86267c4af80151636238a06dc0db0731099e1bb8267067f032c790426784ce25344a7843f0d320a744a8833f146d099e1bb8121015a3e647e4899b003214e206dd171001e00341cd845906f60e9c06d826685470a7425682a304e6250c4c280ad11fd0a8e1bb903b1f3209b415144ad853a0ddc7af8f751ede3d0413586de887f02bc056894284cf2eec2a283e706ee0d3422b847908ee2cf42da865d0ada0a742fc83f7012610fc3d08631039617ec1338ead21a612b471d42678a8a0f9c1bb843d09821b0c1338ea9010a38d2260c377214a3dc486a90471f9609b45c5443f87ce0ddc260843d0aba10fc86a86c3219513062a283e706ee3ab486490cf209238ec04284c08abb431485190cd0e9641122a5c54b0b31156e4da891f0aaf02b44a7415587ce04e206dc0db02a91516004853688af151422b453786ee0f9c0c94509819623c226fc819177614642cc406580ca017446744d980120792260c64b0322457a259c48f0d25016e46e89a300b62532208c41120a5049e084837706f224a449c8931126e049c42744758926195c23a44ad810a099a238c65d095a25a222bc54b08ed10fe399843d13761a744c644238212108a21ec9c9136a1a7c4c4443b82de)) (q (ReplayFast.packedGroup 6 0x29f2260c0131a7912b60098600892f004c3b8448580261f6a215c0130855120e00985b088cf004c408445f802629da223c013092d10e6009854c886b004c45143dd80260f7220cc0130b7d0c76009831c87ff004c6ee42b180260ac2150c01305410a5e00982968517004c1454277802609da110c0130441081e009820683eb004c0fa41ed802607b20ecc01303b1067e009819e8007004c001403f802600fa1fdc01311190d4e0098b96859b004c89b4091897e0242131c8770c3d083e23f883e83133e5410781891f22098c7d38fbd059a3f82187c2330026062c22342cd8bc60c6c7714263841e06247f08f9104c63f747d385e304e23f4c00984ff0bc6062c110820708461a3c459825d02c208b411282c902b21bca138c66509d5098e7d385531fc106261078f81086a098c7d38271061e117c2f1818907b210620c4c4ff031a06240c38d271a523ee476f8fc304d621b41188439093e0b341688c4307f60ffc241835288bf004c7df8fc71fb209ac24f8cab031a04e441e8993033d0c3e7d3830f0bc6108c006845e861f3efc13584c1084509c618784ad002613fc2f1818b0832081c8a3827088333ed430a8eda861f12b426c883e85fb0c3c67a848c84c710d47c0820f1f4e155c1314271893e237c661846684c7004c20c818b0ab6178c4db820708462b6c347914704c609c46dc816105fa07bc242823f02f2127c7e2448589fe178c7708cdd19b63b6c1a98439093e14941fd83ff08ce0e7c242885a8833156c2f184190845156e0c58fdf06f23b922abcf81041e3e9c32c8555891613aa2a2cfb91f761f1476c44fb9e623ccc3e28ec889171e7c55c4435841e3e042a2848b086a3e9a245c0131f4e0b7c7ea8fb70bc6122a256c18b095910d627d80130bc6062c2aa89b708461a3c13584348aab062c77086151f7513ee7df8ee504d61b5427d45459f4e15147d486650bc613aa2a9c5e306b502f62db83a90be6193405e812706f915167ea85398cca14de2db85dd09d5145e0c8836c8a2304ac769426f9afe1ff4137911e8a13127c2d7420f841e3ec221ac11b1db1083e7c0820f15be2b64331843489e30b7c7d4420f841e3ec2262c0130989083e7c08fa7041e110a275c01304421a3c0c589710845083e2f48adf22ca13c40c584eb12ba3f141078507893e0f32275c4eb1f7513c61d48b0b041e062c1bc895d1db113ae2128fa2841f004c7dd8e0d031600a43b091ce81c3083c07044e9907a264a273c49f09c72b3414144d988fe1232263c30518da470a260c4571f4d12ce32c879e895b3efc30a8ee4891709ac3db8edc88eb00a429440ed802603b2204c013081111ce8748177039606148e181f30e621b04351445f84d609cc79744578bc63eca21ac4351f5d110e5178fa8887f09cc1b6443d831a0db221acfa312c63eaa212c23312b1108e0c5836c884308b440b4419801a09cc79644178b96179c5db43eb87421492078c6bb1226002c2ca84c701e10f6624f89dc879b0fdc6394331866246b21d3c6591b5a089c27582c90e3a1bc2192cb01064a07ca15bc47f0b01069e3a191c28247194c366879d034e17641ab82b7057a244c35c861102462bf2124c5b704921b344d643a397b2466a1bfcb8306fd0e3e24f83a117b2326a1bfc68306f7330c8cd4379891208fc08d898110261f4c34e859e86ef128c1398acf22ce473216ec2dd10790dd6009826b05ca03b411687df0f9a05b21b7c6c105b90db6009875e86b7004c0c5819f03ea43b489188b6869f19742db819d084205b418882df04a90cfe2b6870723e50c6e009818b0f29023640c8bbb04a6231c2b6808d0e7647ca048c81917762344147896505a6024218cc23304da129c87c83ed0bb61fd400c850685f3004c1b742f38dd21a9a174c81d11d62fe216ed0f721da0e3c15dcd1302ed0a8e0098676853f032c28b429d80261d8489f417b802605ea088cca50222090214ccb910b4a1b04456427b8026260a133c3f90eb909668b78707002908a624d834c8447064424d84bf09763cac7c282690742301204ec09d0446431420190ba8447103420390b4842309ac1348f72840715a42e741e980262b6a0c9c2691eb5054e6a0810482730d6c0bb410985aa398a06fc47f0f81036e32e847b05e6230a058c02d05d102be0098442815b3d3c0048e548157139c06a4091885e47ca01bc1c70721004e08483770026064a00ac6b713e21afa009c2590272005425d87e100260e141c082bb0451005601b8091002a0e941cc4015802604e4101800d017a035488e834d0da6088c00780ab09b2042400a837712a625b44b588f7016216f413340ab82720d3400a865106b20d841b3820500720a7c12d896711ee258465280af042102461118109012200245f94091806e004c09c80df017a054c084822304b2022404886d90af220640078013027202f488e86d30212080c00680d50446005414e833f015605b418891c704aa0d5c0f4896711ee02b449f40ab815604241bb825701b61dbc4c385fd202e08d4802425980260fd2111c00d002604e405e82230836003c1c28013027202f401b911d069a1b4c00480d504460e641d288f501121e7c2f3866508e630a414e89cd0c8e096412b821104f618a42be834103c109ee00a88f712ce2f2421f425982721e7c33285e7002602f401b911d069a) (q (ReplayFast.packedGroup 6 0x3fca297c2831086208c24f852e8dab001479b46cf801203a47fa44878be2121a09cc273094e04e2338c6b118721a920aece8510be41fa074c0e90be20574243c0dd0ce1057607485f101ba0fa45b2815d07a61274025809595ca121c04a46c58eea21141cd887a8d6f00147a6467787ce06b45af84f507f2212a1b8c11f018d03a6074867706e203a45518e190be2461c71386f904d61fec87382311c0119ae0d68b5f09ea0fe48ab40e981d219aa34cc26b05c919ae54a8efd025a1f540c5811b01d72b7c84040e981d619ac1b880270be20d2c37c918720be03a4349c0051eb519de54a8e1e8cd7009c33b46039046210c1bd4435891210d2075c603154603ac3488e7f1d0e0d4472140eb9546180c07586910d26154c3ef869900fa19ac34886b706523024360c3511e011ade54a86b68d3341f428e866105263bfc8449149086903ae07583708d27386471083511c0103ae348834b108a17c41f38875070a0e6c23f877501d645421bdc37b1675180e2f885f50c061a4473f918701da3a343fc826b17f5180e2fa85f10d2216dc32a86930be20f9c30146938d321a4a35cc17704ba2e1c11684c48cef062c33b46b79c3e415c8418e8520fa09ac0c680008d63415c841853521011a9682b908315ae41fa34fc18d091511ce13584728d3b2b7c745437186e2002434e85f1012d1a761b880090d220c042f88bb30d26459434c86831cfd1a6632284c50466416a349ce8b0c8a423a348c027005637d2341c233098919c61f48b6507a601d4025464d822641b21b8c77d06e1025e1f48b6507a6025c1c046038c86180c37b43718bea193426283710ce11a062cc91508cf3063433bc6170ceb15ec3ef822d02ee09745c3467195be41aa335c02b08551946015829c8c9b009c70d464b8aca05da323c51d0be21bea322c18b0aca07f231bc02906e513a624f8cab04d613a409c402183ea448c0c683a10d1a00822a3c5e10a8d18d643c825d0f922e1a2d7c5af023518c61d0871e8c3f178430f462b845a09742a446298316473a300c34d0c020a4a30fc4010aa913be2f183b888b30e0c1c2845909de0eba078c65301e118762f1852a8c2300b4466460584da0be219fc49f081d03c636680f083130cfc0c444e38942138a19fc113067d180624d84f5119117f613683528bf3190c30245f7a2260a0a221c4a705610cfe22181899f4e115c0c48007067d17ce25181788887062422185f51f623e0456f800b1f463cb476b8faf110a09b44a545db832a15e22e9c23305f117468a382068b9f13fc21645bf85de0d5c1ac833503621aa22d8c49b09ea230a2b6c6cd04b515560b2912b06e515162788d1a8a5700b4057422587f20e6c14c40f781ee089227dc0ed1139136e61d819e884320a4141424984da0b92111c401008906267ca822304923e9c2aa842103123e0422b84fb031a07d48918fa30af2136c77044fb9fae3f642f184ff02563b7a0c4c1130311122e87690f70e7617b40bb817504ba072c16988a90c7110862aa818904923eac7c086530b6e17740c68fa30af23b5a183c859033d00860cf81d9015e1e2442c87990052008400f85c70b920c1c3cd87e484473ea421085550492062416f856d1f4e197424582230b6215147d3865d091613ec5b984bf0922123c23e830f0a5515160fa91230a8916f62d7868c8b633ee418d8ede844719747c58f831f0a064411183a1033e0db442c825d101d13ee0c684fa8b5f1a3c11044fb83ea0db4891826909f513c687b819e884315540c48fa7084216bc7db84f11fa208cc262802d0012399a2d7c249031215b42cfc2df097619748e08479091e0c3c8f9456d8312197456c44219f123e0c32e800d05be3cac7c785b704d2177422f8ed2862b07440f4430f8ada005215dc25d084109267c0831504923e9c0c481130576115c7d1830f1f5d0aee089847b0ca61e7c15d8fa485bb03b444042bb8d9a194c7d98fa31f5a3b5c27f8401046244cc24d86bb04ba0aec4bd4249862a06242e8824905ba14468b785dd0b5d0b762328d071f1e45bc2ee851084933e9c0c483150ba245bc366847b04920b748b785dd1f4a26a479645478802117216ec65f08ca3e9c7c98d071f0a3cac3dc859f09420e6c308817904ba0b7218ac1890aaa0c547d4447b8752048a18acf8102260c5219fc441015d0c5623d8fa70cba122c2db8faf062a3b5c5b984bf047e0cfa23dc65d092644ec59883ab069a11ec2a382028aab06247c081130cbe15547d343098f222fa215dd0f721da0aec5dc428f8cbe083411542498cbe0494024828f0612092218ac2071e5a445c7d784fd1f4509468c3865b0d9a124c358831516621a441288bbd056a1ae22d7c65f09d516a61db81648b4b00b445a459f8cbe3e4c7c6858716563caa2ccd14704ed16561a588be8b0f0124147820c8acb03b43ef433f88fe11f419f85648b03098c0cf4013802626da0a3c013028d159600985648aff004c315410f8026043a2bec01310e50d4600983508af7004c2bf457980261e522b9c0130f0515ae00989488107004c041455f802619d22aec01311e5156e00987f680d3004c03441178026045a10fc013043d0d960098364889b004c22642e580260b922abc0130d9d04b6009812c8003004c00045538026187207ac01301e915360098a928a4b004c5bc44d98026) (ReplayFast.packedGroup 6 0x5ee1b1807d005a1e643ef86290c8a05ec8c346458c8a424461c87198d0642521b1c07d01d2418c07488bb06c51c4e1359073031a218c77d47118fba445c45d91b28c5f1e7c3174707846213122a4cefd1e0a077c77c41bb85ee06ec3f382d886c7003441a8f50864b288483a407d864a39fc192870706c603a4037818900fa41642a4832920ae417c8f4847f15be41743888ef680fb1c1c19287130e32196c3cf807c8e330c941b190588e270d8c1929059031a417c56f905d06f23bda2a4d05900fb30244d8807c864b0d8c38380e900de06248ec825d164e08b42a48e8700de2a94074818923b20974593822d0a9200b414e9086843b087439483248def461c82f43638bea1c1c07486f714421c4c82b85e9230e39fc201838720be127c22881cb06c51c4e2f491870e0e17d437b905318721c3e321826e8def39fc0168b0f015d1a2627889c2856b47242908689164e47641738719056a0c96396825a8137026c1924451a3860c1437b873f08a210c2383c0e900de0624375c2bb20a91b5e280802f006b100401a408b8802022a35cc4070bc2475a352c02f0ceb062c07686748d3f18f4057466f846639722c2c02f011d13f673f84f99d0e390c0718e8c89d3208c64d4405a0be47347a64127880a4152070c6610fc20ea40708493091e09bc093845b223911ce84583511e09112e11882e4888b3d4427e9076880b023c839406f945e01ba1dfc63d09d20ca474643b5877e41fa18acf6d12c63dc20aec3d721dd01de0c6831480df0ed4742815d088a01dc07483b520e22b0420282a10d2e1b7482b907d0d3e01ba202d0711582103c24d8277222e1a5c36e905700de1cec169892104ba331c840406f933a103c26882a10f2e0d2c43e840315de41fc2c288c103a201ba0aec44500ee03a41da90711582023c83e899d07362b04150834b10fa0574375848a82bb103c24d840315de057483f8f5303a2188c398892a858b0e1c5808b91030a0b1436b840502e9111622580e9076a2b0415090ed088a41f482b871d210511165608472880b1fa4568406f80de188c22284f9080911ce076866f20ae11cc841466f854243b43524635831a1f543ef8634889701dc07483b520e22b041a5887d0cc6420c20784030f3e2bbc83f81d1150619421dac077076a03a40898e83005e14042848e8c876b03a403b802b0a7a20bc1da85f5089511ce44e87df08e517163e38f0a889706a43fc85e915be461c22544338a0216121dfc1d104c50ed6201823d933a1404219839b077e0f5c1da847f06f9037e3e38efa811f03b406f407781d201dc04740df8fbe1712047c5e9158217d44579187047901de03b80df01d2023c74145e5a30e41e2215c00d1ea1023e03b80e908560fdc1c2847f0f82044c01586170ff2023c56f844a811f00ac30b87df011e171455290c48b8b063435c40df87ee037a215c02b0c2e1fe421585f50e1e1c6a225d05520f214d483b442b87ee418c06fc0df0709023e001882f011e10aa03bc0770472044c074870715be08f607687f90d6108e6552907f01d241c433185e109d501de074870700ee08e46fc8dfb022637fc2fa8df70e1e37f40c686151be108e613b8003228e20bc11e81130896023c38785c515be09dc8a386170ff208e40728e030a6a08cc2b98e3c8473185c3ef82391c5917165528e228897044c30b87f91c7617d4715853515be38e211ece2f15be38c40728e0480ef03a43838077047a044c74185010bea2b7c387844b031617143418e988b8b25744668565801a395a225ce971d723b0c2b28766847b3a0403bc0e90e0e154c3ef8713022617942fa870f15be01dc3418239847206341a891cf1e4908e631490da80ef09dc8a3870f000620bc04787bf00ee154c43887df20ba03943e08f0d031a01f42bd81cf039a08e411e866f0b921714225875922fd1c3e10787c08bcb044c2a987f90dba17d438d8adf0c8a154c3fc87df0bca1c7c29a82330e1e432238fd0c721a61c760c691ce8bcb154c3ef80031b3e366c85290a1031a01f4110857b039e07342f28239047a1dda38dc5e9115e461c13786430c8a428c8678535219910ae21590728e271c1c8318003105e023c13b91470aa61f7c2f491870e262b7c38b80e50d063c2238bd09d0c5242f2389caa520d11c3e0c6857a8e1308c44ab4707805e00ac52a448791360a62074ca9501d2121c7fc46c5934a0a5a074c6ff01d2121c54a8fa880c312841348060890f1df437f84871f021bfc2438aa30d8a3b5c7d1818b10c609a40028f2c8e0309ac3a8407b8a462124173807a85772c9c15d91d886c7062c1b146c58dfe1b12379c9a510351b162438e0b0dfe1b12375c18516011b1636284871cc600940018706817f148c42485f1017e1baa362c4870de61bfc36246f38de61bfe1f3853e8de7121c5518fa28dd7198c17386cf0aee1c6a367d1d905ce316408246c59cc63e94705855306021f7c7d68ad70f163ec205fc52323b20b9c05f8104890f1b1424386cf01d2383c01386ff0696451c38046cf8d9e1b1236fc0091fe91b1637986df01d217c437583e916ca0f4c1fc84f51cd200ac1ee86c48dd71bcc07486eb06961c1e4228701904a19da379c6df01d21bc407486f304d2194473446f381d21ba2378cff506023ff2375c027005637ca374cff5001a3cda36fc0e91546)))) (q (q (ReplayFast.packedGroup 6 0xe642a1851923da0e94044447b84da120a238c2f91d1608cc734444b801a3d72214c3f5015d10562f1908c880b14ac1fac5e320c10f962f19038835728bc0d543df860211c2093c591024d064e1098192876b197c2c3411987ce046202dc3e700b5068614081a086a3197c4a3434b801e11ea192c3df0709052e247814a857f147c20a40fb805e2c72048c0fb0121072628f81c884130f9c10442bb87ca19b205fc46f09c901ee03d80be84a30f7c1fa402182b60082036c7e105be09bc25a83a900da447211cc7e105be09ba0efd171223a10a42a5883e837309b422541ab801e39d430e9038817b0b7c05e826e824f143c0938c1e832708c415f41878112143c23b81278a9e1d3a071c0ed0ab5023e0748ff6811717847fe40239ff20086011808f0116008477f818b10c600141348f54804700840028023024e3b3a011c02100460014047808b01d2061a011c023011e038c1188127004203a41a8802f0312472424d80051eb6077c49e8f4e8047008401181b9024f023c04580e90152061c04787cb0fba445c3ef87b3104609a40c684190fb2008c074802f03123bf429091c9093602e408f8105059246dc64d8548815b032c00d408f824e023c0c980ad0356063416f905d0d563bda0d5c08f0c05049e0d5808f815a03a40c981270c6a023c3c787391df5049e09380230471064e128819320a506ae0119056832703a4010862b011e0c92056c545015a049c07482b5004206242c283b4824f03a415a818901161a9483940ad804606ac7a94023804602b409382bb024600840c680051d9e18c411888471eae064c24587d08577049c0568023011600840918628815b0aec011802100a60014004880b01590aee011808b004200140048f6910823c52093c023011603a427e80a9030d008e26d808b004203a409380530046358482c9055031a002482982bb005207e215dc4a1015203b43f581650fbe10041a58404824f03a40938675005e13e2093c02309b6022c010805301d241cc6b781270576062401381f90649023e074808f005e1602315c08b0042002483344db89fa136c2a24629800a3d52301c08b20b1136e30180e909b61602301c08b03563d522c0c189164e18ac8ec45458d6e008229acc4f031113f601080e9076913e615d818889b700bc33c44c3986a0752239c501005e0dca222c5e10a89022e517808a8327062c4ac81931025048e29283b88117048c0458021077f3bf40c5886304d206e60028f528247022c01080e9024606e40c58005077e177429291871d9e18547ad43bf86360ee476741b99df608c418d89590371048e04580210012048a1b1c0291c11048e77c823112b21932045c08b06c60084002844501160efc0b8818b05763bdc7a684a101960ddc4c086f720be41742f6812320b60e6c3ad8d1a888b022c01080090576414a1dfc0e90dd50d8e15d90568697122c82d408b945e022c074818906c641c401780ed0ff2166c1a5436381d2062404586a520e10d2e83f8c3906521ac2053c8bb12b1022e1b180e90312029c56f8501005e0efc1a58509105e022c22283290e3111160899090877f008401786170fbe1fe4004864d04261a5c29a8716877745541e143b5800a3d421b7c23311c10d8e0d580e90312008405385f50a0200bc7a684c3119a20bc37b80090bda414c045905a814f06ac0748efb01d206240108f51064a0d8c83b818b014d0d8e074817103160ddc83c812307360c261848722864b00248314251801200820dcc5dd0bc906ae0028020830f41cc77d87d91ea105ee0169070819b009470e407d831a09a41b6406f96160fdc0bd402180fa03a40378189019a09440dc802104263a141b18e872392220c72a84bf09f9008674181870356008474341ab9d063a1c0c683be830f1b740d582c5030d06e612880cd00fa03a4037818903723a0c192836f1d0a4724510849b0a8a3a22192c325030d0d8e74283631d15061e13586dd059a08841b682f922c6061c11790e906420b640798cbb0c510c967418e850cc218ba0dcc0e900de3a0c192836f02e208840ec868f10463a341948e8908022ee41cd818b024606e21b7c5dd230e3a32192c6dd03560b1424f826b033e0dbc26d42c5877a0eec8ab4251819a0944131c1131d19094603e8251019a1a5c27c425181d201f40668e8304a23a0429d826902e23a3432d847b0c5e174c74542518c4e390a0d5c26b01da1a643ef87f9045e473c87487d7030e02bc19082d90bc207543f7880682f70eac57240cd84a205ec03e80e900de098c0d5802d08e60ca406681d10d82421a0d5c0e900de01f40bd825104c641e4194838703d605c4839907503ca06340e8840d03562d8a131c6450e250946074806f031201f40bd82c5064a09440168403081e0a8424d91c92106461c19485dd0769094603e80e900de062483c91870bba2a5c83881d1081a098c8e482510fea12fc222432584261a5c1928799081e1f7c3fc849b239219c2192c71115ae0c9483842c58c061604016899d0f320e6c3ef80cd03a2044c8488c390589160683c91870bba2a5c0e8840d0b01180e24f860304d61b743ef87f9113a473c87491b30fae1a9c0c381cf045e1d4c16c80f30c51191601687990fbe1fe436e826b0d32473c3eb90e9045e061c0c681cf05b203cc6be8629900632021b1c49323d1) (ReplayFast.packedGroup 6 0x8c412c40cf882a41ca040c4251fed01b6392907680cb18342f08abc8027004c1c9800d002601b41808e8900da39fc036811700ca033c72a801301023a3c0848e74822f045c03680651cc5045e08b806d1cfd045e036811700260c04744411780da033c08b82d50bbe052c72f82cd1ca5052e16a80dd0856042473d411780da038e5178e8e819f01b40b8854480db038c036800d019d038e007806d145e003400983011e7e3d5c2618f5c81c30c0483080e320b5033e0328f2c80db01b425d865d002628bc8e084790a1614541ef91ed019d03661ab874c80db02a4032806d1f6228bc007806d20be00ac009830101da1f7c81b84c1144e438a036c013060228bc00780a900ca01b47ca8fb308323eb2036c00f015201945178013060200ac07687df00da40a46048d0a80db09b408b84ab20710196009806d0a3e019406c8da708fa107c32b874f059e30840b7831304a9036606c8012817b0094705408189762f5203bc0251c29004e2878405002601dc040907900da03840c3408180ee1a5c040866501790206517806d00ee199400780130f3e0b7c332830308fe04441168abd0442458c0a582730101052e8238147208501de009814b030e41e4009905504da052c03682df002601dc20b907b132e029c01282e480ef09b403b414b8026415403686611756121427240a79df608d483b4081a27e41d203bc2210ff641dc6308efa80db0204287808109a602042a680210026061c0368077214e199405e86650042435c864818d09b61e7c86740778042061c009800d042213f2036c54d0042061c0368665017a01b4332879f002615340068021014e3dbc7b68aaf00ed029e0109075083241ea036c54d0042061c053814b0026029c1d4800d0a9a00840c3817100da0b7c88e917104de0fe41e585ab0c762c2c36c830d031200ac11c80030a921ccc2ef887d03a21882053c54d00260d9400682df014e0c547af40a785be09cc053851721490d962a68013001a008416f854f1ebe3dbc1b28f748a9f153c20c90a3218a220c866454f8042432c854888321a90e4e1288393135e20622a6c4e501030f9c0404549a1463c740dc8f6e82970b7c0a544e5802613922a2c00f1ce912ae7d986512125036625580d88a872c645e687468a77147c37d4239805643447ba82392095145e4f488168a1f004c74144fd831603e479040a78602029a27cc30120f51396007902c89b707442ef81e889a7004c7fb44c38bbe119a1b2c26b06c9045e01582d5022d130601582d5092d12d611880ba8213177c08484c088ef126c23b44718fda1752215c5df0bf9106e118802b05aa0b7220cc27306c91016009842a87f709a41b243a58bbe0e662238220863b00ac74140c38456030c080427b9d9600847664259846a3fba0e7cee704663bca09dcbad027644520c3c7e10b3e12ec16f87e10cba00348e084790a1e14642478187002a0e94473841b0e9a25a41ab86da83570b541fd40ef8a2e3fea009c27b0a7609ec05480ef002606ac0178e630a42472425a86ce83570ec413d82590d3d004e1d8801301de09640e78399035609ec18e84831d1a2f44139818506d90e6612c827b063a02ba12cc20101df06ac13d801304b219843cf8e7f01de0ec434f425984f6134c00981ab04f602bc73f80ef81de120a070c4bb0cc220645dd801701c2123c12c427b945e09ea1a2c419110e1362154c16d068a05ba0e7c0170fc2073a13dc4db040209ec15443218d32221c8e742a98a56178c225427b89b61f0c20281ab005a004c154827b21310aa601684d9045a1e643ef886f239909c658a80ae83e307c419082f50552130a009ca2f0025073e25d859f177619941cc848f12d2005436d835717d9004e0e78e690356073c238831d04e2004a26dc52b094b17842f190928917178c84c41cf802619940e744718402004e16f8012863b0ec427c423984e60a720efc26b0845073e5d5852a802706ac11c8013039e3a5474d8e6b0bc60634110868f0b1d073e2028013802608e40e7831d0356003423884a5091639c472885e104d2077a252c5b30442178c760448b831a1a3c8b181610f9619ba238c00d0356396c75e82690bc6077a18ec4d50bba14aa0e7c7c3002708e40d58013001a073c58f822122c614ac74c8e951cd6446c72b41cf863a136c1d88aaf0a55004e11c81ab039e11c474c8e951d3639ac0c6801322c647342b244718472073c0d5800d005a11c413d900a88e311c40c6852b0bc63d944d990b088e300b413d90aa839f08e400681ce884b178c80141cf8356073c18ec48b08e2178c75e8ec5110639ca0e7c02d0c1a073c05785e31efe3cf47bc89631ef9073e016826909b2125c3cc82a105ea1f7c44e9199167e02bc20c854d0bc60aa40f881cf063a408c81390250d862db435184a50e6d0c763e5823321b908e63f0800d035608e4272831d076208e42728aaf035614ac72f8e5d084a3942272c2390356139458f852b1d3239ac139842289cb08e40d583b109b6139427cc5e31671139623881aa89b709a4016829d09b23ff41198b25015d122e72f8e5d1ca2398413582330bc60be211cc643047111c61348470863b3d8472b8f651ec6101c0e8831c83bf06ac110836d22c6062c89c8e6e829709bc41f81df0c92052a0efc26f0c92077a241c029005a37d21ccc8191776)) (q (ReplayFast.packedGroup 6 0xa4433446588022d72099c13301f9118e5588f5687ab0f5482d442ba12e177c847442985aa3eba212c6a7112e067a20fc93d20e510662028efa882b00a470c43fb8b6e037c4c8420b805222e2104c209041624021f8c3f520a90f562ef90608793129455e43c781961f3c13b43bf81f23ff21dac3a111bd0eae25085c0873b129c5ab812886e711c42eb43319562076214ec59d0b46126207cc0f9002618341b540f99ff218341ce833106e60eac07c8fe31cd23fdc01688c50a6a0a72198c60d06610eae30680f901d23f8c1b9c60d06e501ce139807281f33fe419880f91fee01641b5439d86620e740418e68873b0dac1ce800f1fee03a47f1439f80263fd207cd00309fe03e21cec33106e63fcc03d90031fc639a41fd86e886e701ec75b436b80f63fd2198c07b0dbd0bc6017861e81a71974181848f01a6230c28c82f1062f0fc41e340d3896e034c1b5430d805a103c0fd837281b7147c06d426184060982011c0231fd10b6e27f863684c32d7c197805b027a10da035c02500d5089e012852883af00ac06a41bd880218b20b2c4a704c1052660f8c1910310356206816481a70eac0a440918a02142203dcffd00f63fdc2f0840101a63fe40488189005e0dcc2aa85052005024603d80d31ff203547f98ff7056a400c0488f3703ae00b40148e691c1e001c7f182db044e3ba40de900085b718c47fd4227862e0b0c58583ab05e2073e25b84de837b129c0e7409181a63fe406a8ff3056a400c03d8ff708020e1c04890010a861ccc0058fe3000a07ac73481e5178906ae37e86af051a0b7c4d5828e81df166444540d580f606ac0de8f371fee178420082df1ffe075c0168e69000e3f8c13480ef062e3ba41348213046a032c630825701aa1ef43fa8a7508fe118c1c287f308ed075e2f0840110ca0dcc0b285b1200106f67fb80a900163f8c0eb8601037a3ffa0ebc02d000a39a20dec5e1080234d41c3804308ca3ba411a83730eea05942ca86990ab20e741cf8533095101ae042806b054106ae7fc80d38356400c0899001093e01ec7fb80d300520f3470741ab80f63fdc5958f3709fe001407cc42d1cd1034e200849f02c901ee069807b152a0e1c1018b5f065e016c09e8007086d034e77485eb1ff219ac800879d1ffe044c1c3848916be0cbc02d83f9027a1cd436a843680f701ec7f98fe301d20c5406940f18a3e0a4a069c0d31ff22d7c0d685a107f213d454286d481a73ba407490030bd60f9c101835d1ffe06ac7c0407b824a01ec07c8f8120023fe424f8aa305b501ee0de80f9070e01ec18a830d01a6197c146858322de068407881d681a70e1c0de807b062a03e47fe8ee920023fe48018733093e25dc7ff86590016132c79b833101960974113822b01a60b843a48a86837b04940de80f91fc63e048008ff901d2127c16dd0031a9220f48a390f7064a466c707839b181d06f616d81258bd645ba024c3b5024a012436886cd03790b6e7fe80f9200201ec7f18ee920063fe424f82db1cd200140e78f3685b710340e8826081f303e4096c665175503e61c380f9026204b47c040f982620ec428f810b183e20641498999030e12443dd82db023a0f3c07f8571086e027c19b845501f233621ddc40d23c10c3618683bf07750f0610b85a087770eec7fc90030be214ba1dfc3bf061b0c34800828d0cbe0f0413a822b000e17c45d9893b0e161cf41ea8dd3086d0f06146865f13aa16fc115430d877601ec1869001077e408c1f59020861b01ec32f800b051a160c003828f09ba275416582c104b61e741c2915307920c321dfcffb07763ff47fc849f09d2156a1ddc665072717ac2db438f83220e3a1bdc48f11e90d36422837a864b009c13b420389260d3414982bb04050c5680185df1ff909261d0824884070f9c192820306f9099e1d081d903ea0884411885522c609261338bb883bf103401587748217147c60f881909c212443dd810a830f061c7fb413187d204c48a9412d9c1e04b4141418796be19ec2b088748217042c1e740f98cca12fc468847c80fb061c01080f9091603e403e818700420e4c0ef802d001220fc763847f0ba231120efc003108a20bc88e883f07ae11fc12440f9830e00840ef85e301f101f60c3802100fa178c84c85e3004203e6135818b01f23c1a03ec18703be002400680af005a3aec03e8e5e84f7311427f847f0775077e0ef8186849311a41e0849b0629061e0c3800f206d061e1c9800f00120034124883f08fe0efc1c9883f08fe09ec2468186877f08c45738f3e84f709ec55a857484f7128c13d431587f245c2124c00d0012003c1c98249030e0efc18a4249801a00240078249082a10642ed8e78883308c401681b90ae63d12124c009001e39d42f085dd001a003c01687990faa106412488af021110667a28f470d1a30e47a4441583b21e647204405805238020c3ce7d005a061a1efc4ff0c21061e7a5826d0946061a1dfc8430f3239f473d85f31ca50e4e0098ff900260e4c817801307be0efc54f43df91de13121c9c171002627421b2cabf015d0c562f181d88563122411a81468003000444382e484df1fec5bf40d98bc240ca009c0090025005600a80d90db5096683c80291c4d08e63cf8abc842300a470a41cf84e60cc20c3cf4b05623bd2050c1070141052e4cb8e28822f10a482a4109839e) (q (ReplayFast.packedGroup 6 0x168482a406f80de0b7c0dc80a101563a14091858c815701bc055810f014203c474140ab8142390c03780a10372074c05581b511fa3a0a0dace89046206dc0dd85db0af20be40da8e868377081c44d800b037506de2ee879d036d02ae0378c390142043c0dc80ab1d05074e3298e8d0b1a08c4253826d21ce16ec3fa41bb9d0a3a3474784a91ca906de2ef8eaf1d6a19ac76340eb88060c32071c44503f600d2050c06f05be0282068c3a1218902860dc806f01420ec43cc80d1083600b415090f7138602bc2ee85e30f3a4262068c66901d600b4057802d0b360a8487b89c3187212fa050c1b900de038c2d0907101a2028461383d920f106d612e8185122d02860dc80e30b4201bc83880d120f617740508025132e06dc2839070814319a429482a10142227487b9073036a06de3ce9078836b127c8f082252335034683a8abd01a106a63ce908282c738a42ef8e2281c72b7c03740d1881a11741ee40ab909217c42918dd30a7e0e1c21b85910b2613b2050c2a121ee14a443887d501a101be055806f0b42043c0dc8e8b1d0608cc06e838701c607d420482f90f46448c18f825d02c605840d981f705ee0a940d481b50b7a02bc7448e87090634ec0058e43009e395406580a0836b08cc17c81f522460584152840902c60bdc0fb831f033e43dc0f68ba1070e05c4200804319763a3c60887770b7a22ac3f784451772074c268862308ca1b24370855e83531b7416c804319763332071c5e301c502ae0dc80ab021e01bc0d48233005a03741c384210f3210e42bd82e50bc61fe402181f7054a103c617849b05ee0c7c8e481b6835306e4055806f0b4200b421a879900da0a0a055c06f0b4206e40d480ab20ea002c7a883190f8641e2055c1b90b4201bc0d483870c1a10340f582330372002c7a882571df60c64065907914ea197405541a98b4241da037c06f1d0a01bc2c6806f037216840918e8280df06d401881a90466043c06e806f005a1e6421c857b05ca14ac3fc81f70bc630bc18f81ba80df06d400581a9046616840dc90711ea21284037841e836b06a40dc85a1021e077c11980dd070e06d40168799087215ec17287f903ee0a94617831f05ee010c29585e3036f365448541b584660e1c0218e1d20e235bc83d8025087215ec1728557036a06dc0c282a504ba0b440c1800b03963d44035887f0e4e102c1fe84f70901077e36e823301ba0e1c0ef81130bd21b7470e907120f200941fd41df805a1e6421c857b05ca1fe444981f7054a30bc17b831f00860b644018945101906a60d481b90b42077c83b802d0806420484b806d06d1077e1fb81132102474484a41a9837216840d4908120ee425c712806d08060b6a0d4c113210241dc19f9094821f08a47d182291cfe08a40dc85a1035241540ef853d021e20bc82d82fb187241820efd05708661b5c29e83f5104a132a0d4c2290b4206e482e81df20ae415429e81a9105e416c17d8a2120c1077e82a8433047a17748c383f4835306e40d487d500560e1c306840d03be07ac1c6825704c6166c1cd90a11e1608fc08d8185003217645ad8a7484c714f4417802b214a0bec30f90ae847b00ac29e8825108a08f485380e51e1d08f64e185c4812b02543208ae4845308a47318229037208f4741844104ee445c8a388b304c63a2c1498e85052a390c25a8e8e852b30e430f8e8885273a0c49688a70a021b5c24d849f1caa3a247468653052a0b4c35f8e8f0d661cc437a426384ee445c11980bb1d1e002c72a84b1145e3a1211ec229047a098c1498e8f06de177c4f08e8886df08843fd84b51c850a4e28e829284c708f411481b91d0a17ac335879d1d1908f60dc8229047a3a2c54a8e8f05aa155c1b7869103660fa40268c0f0586118404a423d9d0a3a2c119823d1d1e0b54227855708fe454c348423d8cd6098a114c22905be08a40dc85a10479106e55f8282847b08f40c443dd80163d4211ec3dd105e00ac56f841b05f608f220dd07b08363bea265cc3920fe10cc4e184bf8bba1e748484229837216840c4822907ba20bc25f8a2f005608cc2bd818503521fe4663825d017641ec0c1800b039615047ae44c380163d5a25fc02b20ee0bec84b84358cc245d430f908e845306e42d0818903521fe40158229086a3c0c11980bb20f608f611e908488f70f240574229845217b421a81a90ff200ac7818233198e15ec12e800b030a060c0e58861047a3d4423d85e4886b00ac13b87a903521fe43ea83dd108a08c442382e5030a09740058183039621843848489047a41da114c3dd108a08a478086dd005602bc2ee85e120e2461c1fd9078845308a483f908f01ca41d2114c02b03be02bc1cd85e11616387483b843520e1043e015822901a9034652f83a1032a466c1d085c9021e14b4068423d880614f4417823c85f7100c17d44bb8a7a209401588a501aa433a0dcc00f03723a0225bc779009906e60dc800f0b422cbc295906287c3002c7a741c987d2147c0e482c307c2368a255c643086d12a62518a1c89270094249406f96160fdc03783ad1ba20e12249c0850d8906e60dc8c16890b020c834447b894611ea0dcc1b91d6d11c607c86f0837316840078e811df2418c01682310016000c7a7882f037215ac836847f070a0ca41eb847088fb12248354477804a387a238c6b920d1101e203806a88d3) (ReplayFast.packedGroup 6 0x47c5c7801a816b3fdc022c403005a0114801405f873e168402f406f8c86016a02fc01100be01bc7f18ff7016a2b7c01690011ffe3ba411a8698816b02047fb867f20023ffc774826b18c220a43fc406f8cba1e7c03d405f80f6179c0378a210102017c7f9406f8d424012008c011001e0dac03780df0eda02d206fc01100260dac100806e81ab0a0c25384e8816b02d40088e68816b00447fc80b50022400205ac00f002201bc2fa85a1016a02043448ff6816b00447fa408d89fe04aa00cc5f5010100460378011040200440378665016a0a3400c82b50dfa1abc12981b70419006605a806f051a004433282530032083404686fc8033004400c8a950312004c7448e8105e23a0a05ac0b50032163205ac01900de004433280130f3e035406f8e810c7a02d206fc06f002219943cf80d500323a0a06ac647035502d60ec88231d1a263c74440a980263a0200cc06f0022080400c40358cca45d200cc00b00323d5c00c80df002201bc05482b5016a2abc06a849b103213d47a8802d006902d628f881900163d5c24d815710460cc2054c01101be00640548189016a002c55789bc81ab13c40ab40b5898600ac005861f1ea102a600c800b1eae006403780110016191c79683a51eb9017e33280ea8033017c00c806f00221bf414682b5051e023616086af05be096a00cc011002602d40f5806f00be1bf4116828d0152037c6538189011a00ac090849b0d8e035483a840314b60ab400c857a816b01bc008805f015202d437e851f024e16b43a781311b9502d637e828d152a0a3c16082530d5e0bbc1ac83350d5215b40d8405f81be01bc008866500be02d407a82b520f20f2407540f58022004c05a81eb00be037c0378ca7031200ac07a90910c3e41e207ac4bb09362eec40c84f50a86048422380f5105e0b2412088a102760bec867840d169a1b845a5413ba1ae10b487140b5802201bc05a806f002204ec24d881909ea017c7d881311c4e1134782413b81be017c84881d71f61017e06f8011094e017c1d88403114a20843d8813b094e12942fb413b802607ac25380a900de0ad48c9813b031228dc0908851169a2d1412e869b194a094c5a481bf0d0e1d8c60f40b58bd614ea02fc1c90372037c253907520f63bec206899502ca208443287b100be032c05a41c98372037c0378011056a062401584a703f506e60088a950357004c13040df80de004410080de8293004c83140df81be0044009848481bf037c008801307c1037e00880df029201bc0088013035641b20dbc2df13550526037801101be004c83186970152004c0db851f0292378c1e7842f057d06de0098b2d0371037e00980d1952a418a058c3b9058a23341db88d6812f003c83240118022168405881c91d09004606881cb012e03442d0806f0022037c7418e8d154a139c74740df954a1aca008c09701a216840378011154a0f6483c85a521310046037879f0966198c03680110142052c06f814483432c1c7a840df893e103c06f4145891641e206fc02501bd00460368011019e178c1d0819507464262008d07920e6004483b40d1812e01bc0db865f04120894068806f00163a247418e55080211cc5958189028a3a3a068c20901a201bc32f828d045609d41c385b70342089410240d180de197c112828d00160e1c0688189028a160c14782cb08b103460158433117a0342112cad907910826092806e840b08b4005822103b21a3c4118161030a1aa42d382050bae0e6c3918bb9081a3d5a0dbc0970b4206dc7469091010641e20dbc06f036e3a247418b290bea3a3a0dbc49f00de17d41e481b683f7103c0fbc0d520e906de2fb81d9104606da0efc0251c4d034606a840f01a2189204bc09703a7003c7404097801e025c83241bb8ade050204bc1bb012e072e3b6806e812f003c0dd80b10016025c837906d20c60f7c7a7409780de17bc04b8a1920da3d3c8358e1b094600942ba84891df1026e04d84c6839305ec1b241bb8b42003c058906520de41a42e7906283730e647d2413d920204f410440b18bea01be058806f1fe502c603780b11cd1069e25382ed236d02c600585a1016206e40378ff700f61f0c201802d054243dc79b8323200102c60d380b10b4206e4037901115861082058c1a7037201bc2d0800b1fee00b420180451e7a00b425080b119861c9a0d3c1a700de06e40e481bb2022100c016807b0bda0a8487b9187203e0c8c0058f3a839306e4037807b034e06ec0e48b0b06520e6c4ce90188393127c2078ff6837706e4037807b07d20f8c29f849d0129069e03781bb0392069c70881b9080600b41d8806f00f60e1c035838d0396407418291c30aee074a0d3c1b9080600b41d8806f00f60e1c15090f713860114709902700d60e3481181cb060a069c0e9c3cb086107260dc81bb080600b41d8806f00f60e1c0e48e1100d60e340e58451203907260dc81bb005a0a8487b806f138601ec1949000837701bc2d08ff6836f41d483c83bb20e106d6250849f1ee502ae00180aa82472c3c82a41178d22398a087d079184e41da050c3f712660e12037c06f014239fa055c8250699028605080ab00de06e41fa8420814302ac050810f0372223c8e440ab821e028403780ab0b42045c012905503923862055ca9520a902860379057014201bc0dc8403005a235c5e740a180de))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc0098e1b01d63be201ac03500e6040454a80fb01c23e9c30f8fac806b00d4080c665072603847d3845700e6090207ac20d0b5903864ad8665072604441168665060611fc03980e11c5203ac78340e180e603ec07a80e11df503d603980fb022208b4332830308fe03ac4cb80ae81d708f419240e18bc6135a049c0050dc901c6835807120d901ce0b8803880e3051c8334039882e00dc01c40658cca0a24032406b8c1e0a8a032c2e1045500f683c85e12121007623b8e84803700a41044001803a006c1808001002603ac0b88ef71c32417482b82510912002473f81e5012600942a98085181201ac50b80e10fbe0fe42f8807101e9006e000801d002603ac82a8ef71c32417482b848900521f040708003052e03247d1879309ea01cc73f808504420edc1d98069007e00f408f81b3020e10ec0804001821a007407580130012033400180ed068a21143ef832100ca044c746908320f2389c7828f5b212a000406490ff093602bc1db801a80cb00240668345019a096c057401d81d6019400e8a95042e086a00ec01d00ca03ac82a8ef71c32414c82e80290412416c194905f0f8e288482b401d81d601940c781e1152a17c43c581cb03ee007401281c8803b07dc00180ed108a1f7c3fc83211e0a06fc83690831d1a318400e90fe84370f9c33d8875070a12640aa859d23721cac1d786cb095624020f0c06503c2063a0fbce1b1c3e0dfc71341e1952a085a0e5d06b212a0dfc840418f83960334032834501da1f7c3fc8321031e086c172418f819a063c8318e1d1ea241e47418329003a07da0c7c1e11eb641b4713818f1d190786194859b03c1082620082a50b2907867ab8e8920d2063c71141cb81d601940f080fb0832098c00291e90412072c15641e181da1f7c1908345000a3d440df832904e1072e11a826908fe1ef20c7c01d081d05de0c8812f8742087a032c0651c3204341f8826e81670c1417f81cb06ce0782032c10d052a03ac066864f00a6001410482ad04d2106463080b30ff6019411040b384d2318406587f5233243b456780b321d205dc2b1832d031e1fc409742ad86c63d42104cf5920d638941049076852b043414a42a587ae1dca14ac47b01d604fc07580ed0fbe0c841a287f90006211414a909720de3d7484c8f071c521f0c630908521fe00740028e8e852b03b43ef83210006211405782450bc6043c0a282350f860b7455f86ed14050a4e27f8a02827f0f9c33d806f10ea0e1409f83ae84f708d416e40eb81d60a5470c827b05262ecc075829318720a5482d8e1920aa01cc73f8c09080d01ce00990571dee00147a680730226417a14ac0eb05260a545d981ea852b0dd41a28113001a3d6a149c0eb05263864070827b804a002473f40e18026415c0018845105e038483083f104f64152149c05903d60dd414580ae84df132482a41c983923a02131c0cd04de001420280291c36387c1318e08835309a41d540eb95be03ac70c82df01d641848299057035202ac82f8c2720b6088c5999054835300a40b1c10d20a903ae56f81a91c36058c08680cd000a382407588231086235416f8e1e82c70dd471386530f3e058c057410d8bd60f9c086428b8bba1e740a2410f821e0f220d4c2df035200a414541a9800602bc1ba8825108a17740d4879d20da19dc0a2428b878209be83880cd20c63bec0028f5104c709a425082b901d509860f580ae84b700340d042579df20c0478042459e0e178c77d424181f6135a11ec7a9226108ce0028ece83933a1473f81c91d190826014847509b2082424b422980ce02ba112c0cd015d08362c98569061d075e00280cc80eb075c5d8807517f908263ef8a98840b2c043f681f283f739540158f2c83d7002406641e395a639520a7c14f02d5075e1228bb117fa32646f641cb829a078c0f041c984de1be201cc3f7038e2f44610918d007206ba01bc0370b9506fe1a28f5a83733d5c3188f54806f0fdc01b415d874205720dbd09f0156429a0d8c14d139d06ae83990791b8e3d420b9c6330c72116c21841658e66467a0aec0850de61ab209dc3070b8d04c609e8c1506c21cba090cc0320f504667ae91cd213103ee32780fb1f4d033624180cd1d05045e0cf8207228e43dc46a40f582e230244e540eb8fbe1fe45aa40bd8a1a276a033c067022d023e108902c80fb056c03e4067805602f202fc02f063901167f48023800e004200cce6900be3fe40088fe300463fd41df801918720c047fb83010102019c0018845105e01140ae83c2808b13fc801401980463fd4022808f0a5617847fe852b008a03ac00c81130e1d03ae29580eb0089006607480191c1e3fec7f9811320020cac876876681d703a400c8fff1fe6044c585870f20020e6c3a58ffa81932f844228a02808b01140408067015d02d61f4838122a60e5423f91611b450176180805707ce046488e805d027a0d84611404588e2008e02f8ff9004602d456f8044816b008c05a8ff700f617bc800849f07b62ffc05540b580f62cd47fb4023816a032402f8011004503260088fe3016a032403d8aa51fe5037e03d8aa52009032605a808f080603247ff870120010326194807a816b017c7fc85a10169019e0168ff6803b126c12e82970f0e0a2c8bc808500360e2400f801d02e603241b880668037097401282970f0e0214035806902e6) (ReplayFast.packedGroup 6 0x1ca034c001043e03fc00d816b034603140b78073062604cc07e80bd1cea047c034902e80e701cc0d8401b81fe000410f85dd15b222bc33182a9003609540d7831081ff000407f818503360af40d28d4f000a043473a82171c2a40c4006815d2055085e00090431a9e000470b800d042e40fa07fc10d0002002c07f821f87ca40b207fc00117a2002c00280ff023e39d40348a2f205d01a6047902d0bc23bbc70a903304ee01a48a383b714060a9a07fcbd106be03fc6188c2d070903fe5e8835f02a603fc3868ad8843742ac31390de842f0e84249420f801640c2106c00700cd08260ad8022829f319c4e2814e840b0e8418541ff87ce123c1be40e9800203a20fec07b16e907ce27d8b6c83e3008400080e900863fda0f0c005003107562ee842b14320f520e5cf010bbe3c1a08dc23f0efe046c37184ce837316dc32d85b7033a19540f9896f040906ae330837b08f1064e56f903482c306740b6879f007607cc4b7867d0fd904f60118fe28193010c05080010032400c103914701923fe40bc84a10da9032600080a100323ba416f8fff08be09a436a404380420004050813d1a6a0e1c021807b0c1a006402980c9200209ac16682f906da067c87681f121d1032609e8387019104f6000802100321b7400481aa8143178c050813d0356000401081e4827b04f40508021000201ec5108ff8827b0284010800100f6177409e81b9115e044c7ff8ee92002122408c413d81420084000807b0f3e3ba432d81ca815b0b1424f85a9082502861d88001015a00a405080810c4e0912050c4a50bc617741d88001010205141458e2909aa02840b0908c815b02b409e85e30002064c3839026832717741d880010f3a02043418724827b17742f180011dda3ca43ce8193098902b62f1800120061a641d882310489015e05684f90bba02141e4805d00ae28e409e40ad894a0ec40f081d500fa004c1f88abf048a42640c584b301590786000808083ab17743ce81e0815b0de40364085800202141a5909903ee3c1c0c58013210a0ddc22540859e0e0ea40fb818b00ba2c2c0ea90d51c7e00a41508789001a3df4056808500123b120eac00d03ee062c0ff811b0ef61f44065800921da39840ea81fd1eea0c047bd41ff802607dc79190d91eee08fc0c5811b0faa1eac107861883ab3b4473081d51ef907de00081e5801200620f0c001200600840048f07212e3a3c0eac18b047e00b42bd416183c207940f080211e0e06340f4820711660884347843d04be09940ec860d0f3205840af822f042a07bc3aa81d50d1630d20f2c02115d107860c688470faa1e6489187d900420ec40fa8b07039f001435941cb8002400424f826b1956107439041c980023ba20dfc49f0bc60ed20dcc00100423fea0d5c0011fea00848374197894612b421f89d3108a1b9c236419181f23fb20c7c02d205906061e98c9107a105de56f905082a3094402e832f02a2015a0b8c18d0b5d052e2989123021504e61f4911c826b192c435857a8233127c59d81ff0c3620f41cd83f9112e0a62037c8fd0cb201ba085c18d12e210f2080c4a7239a1a5409c87dd07360fe4243403589fe00d2064c02100020ca41b540c7898a26e4325400182e200e400040bb8176398a061cbd1038e0fdc25b8b0a81833a941948ea280370d9c8e382a88003006c00040bf9c36009c7d2401b8bea006a059c2e3050e4642046c5531c8501d603a8bfd17a2071c2f580090119006e086801a813f0c0409f408d85662c6a041c3e7027a0e14612860a80e704d40a940358a063e9a00dc017082e020c01a90770036418c0f5807320e63bec01a9071091241ec0648be1015e225411c86e30ce6197c36190788107105c046809f006a01cc0f5800905fa38a4747908d0106154c0c890930fbe1db40068118811b027c00d8b2f1df241bc046906a813f105c01a801b20ca2afc130407380120ea441f911d032e055464591ed17222fda00dc417002e006c77d803520e241dc03987c720f2197c26b879f079101ce77d803520e203340028f51094201942c5822d04e60d4412c40718eda051200dc01b00e23c1c12284e304661694721407180e201b42348e2480e3006c03880290f8e082413b9147052642643b6909280e3052c0468e28803700d455f8e1f005201c400d907e80e300d403889d91dfa0e1c0b8876d210604047a980051d0a02cc2798155086101c6840907d0c6205dc83f876d210501962448180806b01cc01a806505ce14844cc40658cca00d40708073060630b4032851f0216206406180ff085e030419b4065806a019404f8013165e0444116866501c201cc1818c2d08fe005c87280c700e2044412186650606124407080be813f00d433283030922063c28f87bb10320e0404f83ce831f005c01a80650cca03840398303185a08041e48111048608b4248847f21ca031c05f81ab031e06fc0a381b91e0a09642b540658222090c3328303092201940a6860b07de073c2a541bf9c4a3c0c7ac80290ad502fe0d889d905c202fc26f40c78222090c3328303092206fc26f83ef0c16031c0a641bf800a044412186650606123c248846f0972030c04482e107de053430540c784fe0a1c06340bf802602fc4cc418f9c4200a477f908b1eaa0406139844281c3091c87a4035806a004c7d28035022208b4332830308fe)) (q (ReplayFast.packedGroup 6 0x15e13b914700870f242ee879f096645bc332806d028a45ac55f403d8056091201ac02b004e017a015c01f0cc62eaa00fc01f001e00aa00fc043021a3e9c00f83c9165e0fc40348081007a069c0a287c3157e1ee401a907a807b0b5483d401f945e00ac089801f15be177408680610372010c00d803d07ee03ec039805721663dac86190c1040a42fa039c1b72135015e086804301f600ac2ee8061037201cc08990630036015c1cd83a107063db4864847f15cd007e08680430036418c83881b5003e0f3407d4073822604340308043005608b46a780fb02de01bc039803d0bfe460400f907080e7043456f8a21014e048a037c16d02de07144e34043821a01a4831806f0086044c83c404380c200ac021839b074201cc839404380de1b7402180dd0252208444d87b1094e018482a83ed04da069c11680b90d4e0bd46a78567019a014c404406f965e0fc4034808100de129c094826d034e208444d82f320f50206030802b07360e840678073833a00ea037c3c9028a1f0c55f84a10e4620848a3828b00da43fc122406980363d42030c0230055010e0868043145e00ac00d83c9165e0fc43e189e1004605140b0806d019e08147a84043821a006c0218b2f157e0a8400190f7108a23547a84043821a41c40158113021a008c00d85dd008611fc56f83830736007c0dc80571ece426c85b906d20ce09b425181f280af044c00d81b50c49010e089810d0036418c0da8574807b0e041c2839b08fe00f4089906320e2006c0da8c72807b006c5978abf11323d42015c10d205a009e0158043004209140138043004200ac721803d0395009e015801b1d9e010c010802b1e0e015c0138ef7098220d476b80f11109009e021818b0056177429d80271dad015e01580571df2010c0108f0703163bf403081971dee049478240578086008401583010395010e0e4802b800200ac07c804301160c5407490148087000401580430102013e0f885f51fe5010e00c803d884e2d7a015c02b0036013c0108463007a062c7a98f5d00863d6459a84b31eb618547a6404f809e00f4015802100ae2b1c18084b320ca42043b2806e80af032c0c5877b108200840ea80cb03161dec1bb804f007a12cc0929094809f2104065802b0316177482b83770ef6417c3ce905c8087122408d403d804200ac55f818b003617740d08377019605143bd879d00d900ae01e812d005500f60c580210036177443188470c4e09a43e991171eba3d6c0d084b501b63cb2015c02107aa004c829818b0042006c3e1802b007a178c7b290b11b8e040410d403d80363d7c8538dc702024282015c013004217745ef813e804f00ac063401f80d200f200dc05707e60fbc039804f001a006c00f80271dae3be477e802f0122044c7824027803e015c1f983ef00e6013c00683f7021a006c7d38f131e3218fc08980ab1e41007e005804300ae0fcc1f78073009e00341fb801b004e0844050832915be02cc00f8f9e816709dc8a3902f01ca40d2050c5e100ae0fcc1f78073009e006c8268f9d0f8212240bb402780ae0fcc1f78073009e00341fb810d00363e9c8208e17207e009c05590490652026a027c9d7095e06aa021c073001a043400d800100420624021900d01be084c02740438142000401081fd008600bc1ff8c39154a2884422900901ca401a050c021039101ce086824500e6000402b83f7021a006c07d808103161314118823f07e204d4036405780ae0e1202fc023043d015e02f805700e70434005821e80bf015c23f810d003628bc039805f004606243e0902e80bf01cc517805708fe002c01c821100363e5402f902e80e7015c086800b205901a6055906280bf14043404057800204342ee85b700ae198432b86650cba07840c5806d07e225740a240578bba16dc02b80210cc6013e000810d009d015e000810d0036062423f85dd00d230a402f8001021a006c2ee808107922afc036818b0c86185c34082a10af6033c3ef8871006a43dc11f824900ae3c5a02fc005021a017a034c5dd0002043400d818908fe28e430481b300d215fc6dc802f0faa210c0908abe80d304340404055875a04c200fcf971f423e6c3e38ed4803700142d0801b003e0782027c0d900d1007e0278073036636e43e890ed0f121f5401080ed03ae073c0c5817500aa039c00f404f8036008c02785f5043d013e00d8023043e006c011902d009e006c011809b0036008c00685dd144240ac81780ad230e40da027c01b009d01ce05980730036028406cc08103e204f2050c0b300e6006c05081f101b2008c04d40d980e602840f880b30036008c194902d00fa40dc81580ad017b288481740a1816601cc00d83c90046087c050818b048a41ec1188627112213140028145021e1bb435987c30efe05ea059c5dd16be0f9c0d6832f0c0e144c22a867b011101be037907c80e701cc00285a080e7006c2ee80730792048c59391d90d0a09f410e409b81b240b2039c01b00d217d4006801b00d20014039821f0bba080455f80b30b6e0e442ee85f90aa2190c32f865901362ed407b40b3965e033c3cf865f0cb205141c7806c80e70014008406987e23fcc010804f804640a200dc00b021a03fc000821f003601a40e38d4f17a2068c062804f022a06c40598adf04a9013e099804e80d3006c000821f01fe01a40e081c5018a) (q (ReplayFast.packedGroup 6 0x1c34052404380160e141f983ef0706022c08981610282066c0cc80c500860ebc0838089123a1cfc2fd87148087022c0a08199033603141c2879f0dfe17a42c991eb000e05f40b98703008505061c283ef099a0e0c08981610f3e1bfc003800f062205ac2ff83af2302164c3f4814123f61c140a9408b8b96001c37f808a828b2d0c00f413f829a271c0b5413b8dfe00e405341378942036209ac1231ce904ce4b785d48263004c829412f882a4152085d0f70121015e54a8056815700240554107a372146a081c2c902060414083811f0aba08541e340a3820e0b3c67780a28037006c085412d8036052a095c01b099104a600d82b0824b006c133412380361082090c01b0c09046e00d8424822f006c1d3411580360c6a087c01b0845040600d835a81ff006c0a340fd803615e207bc01b0a6103c600d845c81d3006c23540e780361d52072c01b08cd037e00d845e81bb006c09540d980360cea06ac01b040d033e00d81ec818f006c1e240c180360d4a02dc01b02b1015e06080558bd6080c02b82030bd60f9c15d8137065e016c044805503fd03061018013027d02f6009902a8177006c08b40b78c3202ce3d5806c816312243d48784815f006c2e940ad80360882035c06b21fd02ae73a80a9804a007a053c01b011e02ba052c103037603f2050c07b1fcd027600d836c8137006c0f4409991f239fa021c2af020900f600d852a8057091c125865f00fe24ec021822a804f006c06a40118132004416f8e8a802300ac04c803d0022006c01386690106021c057402b8132074c008819d001601a401d816d073608b40158e5507da3a3204cc1d30b423a0c742800b007a3a242a38e548117006c11240878186033203fc2ab051a197c13a82e9045500f60078e81007a3a2c043801100fe06740c285e701321f0c005808b1c963ac472d8065046a45bc74a408b8036022a04cc01b010e004403f819d030a179c04c8ebb01170e840454099803600f4745807f030a04bc008807f033a3a1a01ec9e1002201fc0ce8185001e002c7438e551d0a3a0401e8e42811711ac1fc8c3f0135021e0be807f810e004403f800b01422f44045816b0382053435a82ab06860bac0b6822d058202640a9806704ee445c74780bb1cfd0266157878d0d79021e188801080ff006c050801117a2022c2f380a50306002c0ed831102d605b43cf8087013209341758667013a02bc0a980cd00fe2f1a052c01101420c440b583490382021a050c01117a20d540ee8183067a0ccc0a9809d803608a204dc01b0275022e013808b1d09024600d819e8117003c013808b0122004408985e903723a34743809780360faa048c01b0022022c2f481b9154a183474f8e911d4230e40608e8b0562391a045ce8102263a14746808b0022127c048819d0bea2f4401d816d00160e6c11685a1019a025c1f688b91cb1025e45c8e928123022c34e801b0022127c15b80c3070a0e0c1f3839b012237f475480290891024600d82830d86081c0cf8823113621641c585890c26170a045ceb31d7e020600d83d880e3006c0fa406d80360762035c01b0ba100ae73f801b00d601c4015806d1ce900ae008819d005501c604080711ce90206035866500220aac16f8073833a16dc62d837280e3006c036c665000213ac00c406b803601ac73a800100320b7c7438e4302e23a2a035c0270022249416f8111048e01ac015893b051a0a3c3a289c680d70044088822d0cca0c0c23f82df1d16004c036801b00d501b600d801102221994181847f045a004c16f8e8b004e07d4038806d07360e0443a879f082e0f5c0668ea9013a0b1a038c01b00220444332830308fe08b400982df1d1607d40cf90f700da1e7c1c9809d177101b642b87a3190a393c30c800b1cbd01a60ce802b069d018613687ae80af01741f38b5f00b611540c0404382ce0ce44e386a8807b0e8418440358036219a013c0a914423a24013801b080207642228823105a126c5dc91c907360e041eb844119d100ae155828d0dfa1aa400b825302ce0ba449d4027952a3a0a00fc0af003700ac00f85e10762006c0098b2f144241a200dc01b004e00ac04b401b806a009c015801b050900d6013802b003e0ec401e80430056007c2f0803520d230e4835403d804e00ac00f83b1007a010e0078b2e807b009c015801f0bc22e7c0138113005600f425185cc807b007c021803d107a11b41de82a080871774013802303722a940899059211609b46248efe807b225c5528113005600d48368c3720a500d60078027804e007c00d8f3f076200ac8158013205e0f9404d8c39206a044c3878aa5206e40c481484a3016e3bba015c02b004600ac01e8035145e17740dc8aa5003e006c61c832900863d347a980ad1eb5010e00f80430162149482f4043a0ae41f48408205210500f601a801f0bc2006c2ee8b15230e42440588a2f15dd00d600f8035094a00ac01e801f07622afc3cf89e10f861994392814507e2008c1028161019d00f600f801b160d00d600f801b160e007c0588525006a129400f4035803e0ec41f8801f076201c2015c01f0762009c1f2809b017a009c00f801b1e7e0f941d8809b065202c481b401f821a007c0158035007a0f240348057008620ec3d1806100da080455f406d8912005c03640618196009c10f80a5045a353c02fc0070199) (ReplayFast.packedGroup 6 0x3a0c251806911f2144404a4075822a3d32039c65f00df056c0118537005d01a60ad8023108200ba033c101212901860ad8023005e04b47434057855a088c7ab404d82b6008c01780211eba012484c40439df6122483b803d82b6008c080802e806b0234700402f806a40b401e801f042200bc7ca84cd008611fc0264035806a00f4012805581aa02448a390f70ced00d601a80ab0efa385201ac03d205a00d402a80ab007a09dc8a38e151bbe1332026c48d207100d6816815b0a0213fc01a8188807b004c8174035808640e2012c035004600948154035806a00048159063000e00f47404035806a386c000902b000e02a47404035806a00048158007029e002c77c83591e9e032c1f48c0f19460e5c02680b3014500d600990650116002c01a906b1e9e3be406580b101a900d68298035011600ac8364035811600d4005890501b100d623f847d000e454c02b402580023fd40c58035004a414a01ac0011fea062c080803480af300400f4045804606740228bf880ab0024555404780460674005891705020a4462e824f05362fe2015c023051a00ac2c1403380263bf200ace15031a01c47004013802600543328a2f05be01a4019879f00f6015420b8061008e425c8479077037a3eba023c0150cca0b7c019804700d2004c3cf807b055601cc181847f022208b4517805500ae03fc848863120f1015e51780690026005433280330f3e01ec20b805500c203ec83980e3210d00ce03480150cca0b7c0338057206a3bbc7f180390222023c70a8303045a11fc248848f0ad603ac79f8f95012600cc81b808901fe2764818406984120b7c00a866500ce004c517903900ae40d4777902d00e2065481882012066038c22281bd0422126c7ca82c3062e137a033c0150cca004c00082010a6e01ea01ad06b00e23be2009c015002600d400085391fe900d601a8a2f082e008c05e40358026051401a4061802a199407082ab000e002c093811d01ae04fa023c28d0dfa00ac0114035806a011c0a44035802602fc00f402596e2031200ac025002a004c01a902b05be004c77c802720d500d60308035004a005416f8a2f00d202bc442812300de17ac3be83e706ba019c05c82dd0d0610a4050406f822a3bea034c05700dd0186012801505be018201ac025002a0b7c01a8061a0523bdc82e8027831601c2012c209002b009c003802700c2008c012865d0606124424782df00d203d404483ef07020e6c3e18a2f0c1607140e086b5002a126c05b80870c49009651782df004e0184011809f00ea020c01280070246004203ac0a7004e008c16f819d17f201d440e804583820112053c2df013e009c011816902fe05b204fc00b004d018601380610261020e04f8082804f004c02b80272056000409d4027814a04ec5178417014d00960098025004d02e60c5862712ba0322057c18b05be3a2c0388e42806b001401a4061801600d60308023006a012e00380c2804b05040308025004600d4025826d094e048411681c302da05fc0be80ad023603043da8731059202e408f83468097018401a800700963a3400f8095805a41e202fc26d004606740b6822d21ce1fd487b889700bd005600a86ba80bf09b41ce4035806a0184106804700bd01d60348160806b00d4012c013004a386c0688075015d012e02383e905760e0404a846108a6012c6d140d180c2007c0099063000e00b474040af815e0e7a012c025003e004c01480d0804b00940188013028a418a012c01300c2034c0128bda81a7004c0a080ed0ff2034c28f80db20da46dc0818ef881b70ec40098b4701b5034e00980ed0ff205041098411236e41b405bc65d072502be10480608143135484c406180ae0184009902b002600047fa8bdd0281018616f8141015e028400090351dde08d40658061206e1974181847f016d018625380608143084c09d80df206a007c0508211005e40dc7ca8eef0eca034c81840df84d2050a057c141022640b413482df015e405c06f8eea815f084c0578495102d050e109810f014905060a08f5102862a547ae804703f63cb416a82df1eb209ec7674143800e3cfc00081431e6d05060a3814100023cfc09180071ca9051e10980231e7e0ec409d8143822a3b3a0a0c0131e9d00ce25c80328277004c7f180a51fe9006e056868f003504d61cd810b1771009e7af90a1214e009c84d4133833604ca094c5ed0371044e000902c8213014c00c4015802a1b4a083c0191b1e0daa064c2df1e050076056801d000501c60a18070818b165c03840a580023fdc0648ff281170004815407d83c6007a035c49f00d50116188804480ef01dc00f406580023fca027c1eb003d0116003816d03ce0d5c12a40438dfe010c011811300ca013c8168045011601f4815408b8bea010c011804f205101160278065022628bc2fa804300463f940228fe71fe23b9c0c88c390e1e40d40948fea80cb0194027c0430042013a032c0430046064c03285f50086008c37f902d022628bc045903d209e035488b90f91e86001409a408b8086008c08986ff0115028613680ae811740dc24f801f079a023a032c5f50086008c51783871fca006402280a1187240d40848ee700ca001479a406f826a40b2021ca2f0086000409d4043801e022c0218c39053a001c06185e90dfe0554218874100de34dc3cf800b0e9e)))) (q (q (ReplayFast.packedGroup 5 0x84012802700521db4024802d1c5238747118b2b1c1100b60ad8023005e008400e80290eda00540248027004a00b40188043026e3d42018c01d001a13bc02b402d82b6008c017801d00521db434b8027004a0054010804d20f6424c250820a8053009c0ad8023005e0084014802d025641ea016c02702b6008c0178025002a0074006802d20f2010c24f8b3b023215d441e9075019a225c0028165055900b60958029804e00940ad8023005e007400680211c0238a470e8e2709fe2ca406e8e2309663892013c02500aa007200dcf5b1eb24444767401582b6008c01780151dfe01bc32c80272111005600a865f003500560ad8023005e0634016801d001a0084067806d018a22c411680151e0e00d47808f050e66025c0128051022e3bec78184ff00b61bba00ac15b004600bc0c680c5047e019c0ad8023005e008400e8097004a005401e805c802b056c011802f031a031411f801b003e196400a802920ed00b60ad8023005e00c4012802d003616d4092402d803a00c43b68025001a388477f908b005a01ac844402d8cb216dc2f7802c806302b4180800d03d6000a00ac00d02b6008c0178e21002a0404712402d803a056c011802f025a007c0149072803b004c006801d0026056c011802d005d006e0ad8023003600ba006c01302b6008c017800d0066062c087811500e2031412e9057113e4202016c033000a3d4c0c5890f00e2415c0809080801b056c011802f0316056c011802f001a0094079802d01360184091803103a23bec2938f0080c3003401280bb00c2018c72180fd1cfd018e0ad8023005e001403a8ece80c300340128081017601cc3498e8c805b056c011802f001a0094016808100423c1c84c80fd20c21db405d804c806303f40ad8023005e033c048809b013a007c06280e5116243dc19381cd00c608ec11b80f123c209e440087ff100a203416b80e6805b056c011802f031600b407e815b004600bc07b8071018a448c42a823b046e057c018908902024162018c15b004600bc04d81ef013a0c9c01880f30eae01e2016c00d004a056c011802f006200840798f0719ce3bfc0c6802d1c8600140fc8ece805b024487b80ad22c603dc42a85a509b63bec78085ef049100360ad8023005e00841c38009001a00b47838eff1c86063403684db04ae1e6477d402d8012056c011802f005a03540c5914701fa007c05a8098805b0034004815b004600bc0168e87031a01c4745865900c100b600f815b004600bc016818b02b6008c017807101aa0274062914704ba08b405a8d5520ed0036004815b004600bc0108085027220fc006847f003e03642468efb1ea2) (ReplayFast.packedGroup 4 0x1405d8f3e802300540038011002e008c0ce800f004a001c5e8810d007603341cd801d0d5a100c40f882b018e13fc010905b02524182010c023005617d40b09092803b008c086907520aa00ac0b040178046003c012800b002e1a5c02f81611ead005e0078025000e002c00b8f5b1eae39541948f5d0b4a3d44293807c802f003c05d8024802b005c00a401b801e009200bc023033a003c0b5800b000e00940d9801700be47442c683d7067e00fc7a883e91c11005e011800f004a001c0058697003a16347a683bb002e20848a3801a803b008c0ce800f004a001c0b58697003a0aac0088017097a0dcc23f85ff0709007600780251cfe0cfc0b14015801e002c0038025002a007425080211cfe042c0ab40218046003c01280070056004400b80371e0a077c0779094803b008c7ad807f1e9900560078025000e002c3068213002a16347ad840d008e007409a8380803b008c0ce816b062205b42ff813304a900561098023033a05b4116800f004a001c0b584a118e617fc643813307361ee439184f51042445c873821904ba0b2440e80410682041402280471e0a3a342be8fb0801b007c0ad8023001a005400e812f005e045420c401d804e056c011802f0042054200ac015003a0ea443a801d001a013a00ec01502b6008c017801d001a)) (q (ReplayFast.packedGroup 3 0x16e4006813d06d60014552818720061db40df9000801f00340f28011001e000457a4011801e000402c801c801300340048ffb000240c400d801101763d52008c00d1ff6000410740098022002400f8021000a39d4002801500490016012800d0002019405280191dd2041c27a800503523cda010c00d03ee2bd200fc00d0212000400bc03900ed0026004800d0212000400b801d831e007a00bc00900a61682004c009002e003407c4009801a005c09e80191ffa00245528ee9004a400c3b69001093e00747fb8179107a4664002829f1e6d00760068ee9020e17bc50c84f501ba3ffa00bc0011cea00240128001002b) (q (ReplayFast.packedGroup 2 0x1b400780250026000c0068ff9000240bc11380071d0900160098003001a3fe4000804b205d000e0048011000a000c00080171ce9000e00a800f004a02ec0568003001639547a880e9081a149c7ab40038006002c0f14015801e0094005812301763952008c009000a00040078025000e0052002c00f004a) (ReplayFast.packedGroup 0 0x4c00180051c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34290 : (runProg 6 (evenMask 217) (s34290,get4 s34290 0) p34290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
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
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u98 Z2554 98) 113) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s34290 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R (R Z7510 u21 21) u85 85),(R u1 Z13 1)⟩,⟨(R u96 Z1229 96),Z4778,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1989,Z5686,Z1989,Z1989⟩,⟨(R u118 Z2780 118),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3827,(R (R Z7670 u21 21) u85 85),(R Z350 u69 69)⟩,⟨Z1395,Z5023,Z1395,Z1395⟩,⟨Z2139,(R Z6036 u74 74),Z2139,Z2139⟩,⟨Z2979,(R (R Z7109 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨(R Z668 u69 69),Z4077,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z5203,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,(R (R Z6245 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3141,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u67 Z979 67),Z4485,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5393,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3337,(R (R Z7399 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3647,Z7551,(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1287,Z4848,Z1287,Z1287⟩,⟨Z2015,Z5728,Z2015,Z2015⟩,⟨Z2811,(R (R Z6976 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3858,Z7706,(R (R Z480 u2 2) u9 9)⟩,⟨Z1412,Z5067,Z1412,Z1412⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨(R (R Z3020 u51 51) u57 57),Z7139,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4113,Z735,Z735⟩,⟨(R u32 Z1574 32),Z5250,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,(R (R Z6304 u21 21) u85 85),Z2340,Z2340⟩,⟨(R Z3180 u54 54),(R Z7270 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1024,Z4611,Z1024,Z1024⟩,⟨(R u4 Z1828 4),Z5526,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2480 112),Z6504,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3399,Z7421,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z287,Z3703,Z7605,Z287⟩,⟨Z1333,Z4907,Z1333,Z1333⟩,⟨(R u48 Z2038 48),Z5780,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u54 54),(R Z7040 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u67 Z556 67),Z3880,Z7800,(R u67 Z556 67)⟩,⟨(R u96 Z1452 96),Z5122,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,Z6134,Z2233,Z2233⟩,⟨Z3052,Z7169,Z3052,Z3052⟩⟩,⟨⟨Z775,Z4203,Z775,Z775⟩,⟨(R u96 Z1606 96),Z5279,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6400,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3252,Z7324,Z3252,Z3252⟩⟩,⟨⟨(R u118 Z1134 118),Z4711,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1894,Z5563,Z1894,Z1894⟩,⟨Z2648,Z6606,Z2648,Z2648⟩,⟨Z3451,Z7453,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z315,Z3765,(R (R Z7642 u21 21) u85 85),Z315⟩,⟨Z1368,Z4936,Z1368,Z1368⟩,⟨(R u112 Z2074 112),Z5836,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),Z7067,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z621,Z4037,Z7850,Z621⟩,⟨Z1504,Z5157,Z1504,Z1504⟩,⟨(R u112 Z2269 112),(R Z6184 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,(R Z7199 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4375,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5330,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R (R Z6451 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7349,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1195 u85 85),Z4746,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u118 Z1953 118),Z5601,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u49 Z2693 49),Z6664,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3506,Z7488,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3595,Z7519,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1241 96),Z4794,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1994,Z5701,Z1994,Z1994⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6920 u21 21) u85 85),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R u4 Z365 4),Z3831,(R (R Z7675 u21 21) u85 85),(R u4 Z365 4)⟩,⟨Z1399,Z5053,Z1399,Z1399⟩,⟨Z2146,Z6050,Z2146,Z2146⟩,⟨Z2991,(R (R Z7114 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z676,Z4087,Z676,Z676⟩,⟨(R u96 Z1546 96),Z5213,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2317,Z6258,Z2317,Z2317⟩,⟨Z3146,(R Z7239 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z991,Z4503,Z991,Z991⟩,⟨Z1770,Z5412,Z1770,Z1770⟩,⟨(R u48 Z2465 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3352,Z7404,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,(R (R Z7567 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4863,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2020,Z5745,Z2020,Z2020⟩,⟨Z2822,(R (R Z6981 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z512,Z3863,Z7711,Z512⟩,⟨(R u32 Z1424 32),Z5071,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2212,(R Z6102 u74 74),Z2212,Z2212⟩,⟨Z3026,Z7146,Z3026,Z3026⟩⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5258,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6327,Z2344,Z2344⟩,⟨(R u118 Z3189 118),(R Z7292 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1037,Z4645,Z1037,Z1037⟩,⟨(R u98 Z1847 98),Z5531,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2484 112),Z6526,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3417,(R (R Z7427 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3719,Z7610,(R (R Z294 u66 66) u69 69)⟩,⟨Z1340,Z4912,Z1340,Z1340⟩,⟨(R u48 Z2045 48),Z5788,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2872,(R Z7045 u74 74),Z2872,Z2872⟩⟩,⟨⟨Z565,Z3973,Z7806,Z565⟩,⟨Z1466,Z5137,Z1466,Z1466⟩,⟨Z2238,Z6142,Z2238,Z2238⟩,⟨Z3077,(R Z7173 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4225,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),Z5289,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6408,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3259,Z7329,Z3259,Z3259⟩⟩,⟨⟨(R Z1142 u85 85),Z4727,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1905,Z5576,Z1905,Z1905⟩,⟨(R (R Z2652 u50 50) u51 51),Z6618,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3456,Z7462,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3773,(R (R Z7656 u21 21) u85 85),(R Z322 u3 3)⟩,⟨Z1374,Z4946,Z1374,Z1374⟩,⟨(R (R Z2107 u9 9) u57 57),Z5862,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2946,(R (R Z7083 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z632,Z4051,Z632,Z632⟩,⟨(R Z1513 u85 85),Z5173,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2279 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3120,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4405,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5339,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩,⟨⟨Z1199,Z4757,Z1199,Z1199⟩,⟨(R u98 Z1957 98),Z5644,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6704,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3533,Z7494,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3616,Z7539,(R (R u67 Z139 67) u68 68)⟩,⟨(R u96 Z1247 96),Z4814,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1999,Z5707,Z1999,Z1999⟩,⟨Z2791,Z6952,Z2791,Z2791⟩⟩,⟨⟨(R Z400 u68 68),Z3847,(R (R Z7683 u21 21) u85 85),(R Z400 u68 68)⟩,⟨Z1404,Z5059,Z1404,Z1404⟩,⟨(R u98 Z2167 98),(R (R Z6056 u21 21) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z2996 u114 114),Z7119,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z695,Z4095,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5225,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,Z6268,Z2329,Z2329⟩,⟨Z3152,(R Z7247 u74 74),Z3152,Z3152⟩⟩,⟨⟨(R u4 Z999 4),Z4525,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5459,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z247,Z3671,(R (R Z7572 u21 21) u85 85),Z247⟩,⟨Z1315,Z4877,Z1315,Z1315⟩,⟨Z2025,Z5750,Z2025,Z2025⟩,⟨(R Z2834 u115 115),Z7006,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z531,Z3869,Z7732,Z531⟩,⟨(R u32 Z1431 32),Z5091,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨Z3035,Z7152,Z3035,Z3035⟩⟩,⟨⟨Z749,Z4171,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5262,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,Z7301,Z3211,Z3211⟩⟩,⟨⟨(R Z1041 u68 68),Z4661,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u49 Z2501 49),Z6570,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3427,(R (R Z7432 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3756,Z7627,(R Z299 u66 66)⟩,⟨(R Z1354 u74 74),Z4921,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2058 112),Z5815,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2891,Z7054,Z2891,Z2891⟩⟩,⟨⟨Z588,Z3985,Z7814,Z588⟩,⟨Z1479,Z5141,Z1479,Z1479⟩,⟨(R u48 Z2247 48),Z6156,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3087,(R Z7187 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4251,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5298,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),Z6424,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3264,(R (R Z7335 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z1167,Z4734,Z1167,Z1167⟩,⟨(R (R Z1920 u69 69) u97 97),Z5581,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2674,Z6628,Z2674,Z2674⟩,⟨Z3489,Z7471,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3799,(R (R Z7660 u21 21) u85 85),(R u67 Z331 67)⟩,⟨Z1378,Z4971,Z1378,Z1378⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨Z2965,Z7091,Z2965,Z2965⟩⟩,⟨⟨(R Z639 u9 9),Z4059,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1517 u85 85),Z5186,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2286 112),(R Z6202 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3127 u57 57),(R Z7221 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z936,Z4419,Z936,Z936⟩,⟨(R u96 Z1657 96),Z5368,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3324,Z7374,Z3324,Z3324⟩⟩,⟨⟨(R u32 Z1206 32),Z4763,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u98 Z1963 98),Z5652,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2724 113),(R Z6884 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3542,Z7499,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3620,Z7544,(R u4 Z161 4)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4820,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2007,Z5716,Z2007,Z2007⟩,⟨Z2801,(R (R Z6971 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z471,Z3854,(R (R Z7687 u21 21) u85 85),Z471⟩,⟨Z1408,Z5063,Z1408,Z1408⟩,⟨(R Z2185 u74 74),Z6076,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3005,Z7126,Z3005,Z3005⟩⟩,⟨⟨(R Z719 u74 74),Z4103,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1560 96),Z5235,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,Z6288,Z2334,Z2334⟩,⟨Z3156,(R Z7265 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z1016,Z4565,Z1016,Z1016⟩,⟨(R (R Z1812 u97 97) u115 115),Z5520,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),Z6498,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3385,Z7415,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z263,Z3680,(R (R Z7577 u21 21) u85 85),Z263⟩,⟨Z1322,Z4903,Z1322,Z1322⟩,⟨Z2029,Z5767,Z2029,Z2029⟩,⟨(R Z2839 u115 115),Z7013,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3875,Z7774,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5104,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R (R Z6122 u21 21) u85 85),Z2228,Z2228⟩,⟨(R Z3047 u115 115),Z7160,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z771,Z4187,Z771,Z771⟩,⟨(R u96 Z1602 96),Z5266,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6378,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3235,Z7312,Z3235,Z3235⟩⟩,⟨⟨(R Z1116 u21 21),Z4689,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1886,Z5558,Z1886,Z1886⟩,⟨Z2628,Z6580,Z2628,Z2628⟩,⟨Z3434,Z7438,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z308,Z3761,(R (R Z7637 u21 21) u85 85),Z308⟩,⟨(R Z1358 u74 74),Z4928,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2067 112),Z5827,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),Z7060,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u68 68),Z4023,Z7831,(R Z616 u68 68)⟩,⟨(R Z1490 u21 21),Z5146,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),Z6164,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R Z7191 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4289,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1645 96),Z5306,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6444,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7340 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1180,Z4739,Z1180,Z1180⟩,⟨(R (R Z1945 u34 34) u54 54),Z5585,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6648,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3498,Z7478,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3821,(R (R Z7665 u21 21) u85 85),(R u67 Z343 67)⟩,⟨Z1383,Z4993,Z1383,Z1383⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z5907 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7101,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z4069,Z654,Z654⟩,⟨(R u32 Z1522 32),Z5194,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,(R Z6226 u74 74),Z2304,Z2304⟩,⟨Z3135,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4451,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5372,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2436 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3328,Z7387,Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1215 32),Z4773,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨(R u118 Z2769 118),Z6892,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3560,(R (R Z7505 u21 21) u85 85),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3589,(R (R Z7511 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1232 96),Z4779,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,Z5689,Z1990,Z1990⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6906 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z353,Z3828,(R (R Z7671 u21 21) u85 85),Z353⟩,⟨Z1396,Z5028,Z1396,Z1396⟩,⟨Z2140,Z6038,Z2140,Z2140⟩,⟨Z2984,(R (R Z7110 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4079,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5204,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,(R (R Z6246 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3143,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4489,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5394,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3339,Z7400,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3649,Z7556,(R u4 (R Z166 u3 3) 4)⟩,⟨Z1293,Z4854,Z1293,Z1293⟩,⟨Z2016,Z5733,Z2016,Z2016⟩,⟨(R Z2813 u51 51),(R (R Z6978 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3859,Z7708,(R (R Z481 u2 2) u9 9)⟩,⟨Z1413,Z5068,Z1413,Z1413⟩,⟨Z2205,Z6096,Z2205,Z2205⟩,⟨(R (R Z3021 u51 51) u57 57),Z7141,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4115,Z736,Z736⟩,⟨(R u32 Z1575 32),Z5252,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z6314,Z2341,Z2341⟩,⟨Z3181,(R Z7277 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z1028,Z4627,Z1028,Z1028⟩,⟨(R Z1839 u34 34),Z5528,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2481 112),Z6508,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3412,(R (R Z7423 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z288,Z3704,Z7606,Z288⟩,⟨Z1335,Z4909,Z1335,Z1335⟩,⟨(R u48 Z2039 48),Z5785,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2867 118),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z557,Z3881,Z7801,Z557⟩,⟨(R u96 Z1456 96),Z5127,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,⟨Z3054,Z7170,Z3054,Z3054⟩⟩,⟨⟨Z777,Z4207,Z777,Z777⟩,⟨(R u96 Z1607 96),Z5280,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3254,Z7325,Z3254,Z3254⟩⟩,⟨⟨Z1138,Z4717,Z1138,Z1138⟩,⟨Z1896,Z5564,Z1896,Z1896⟩,⟨(R (R Z2649 u50 50) u51 51),Z6608,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3452,Z7455,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z316,Z3767,(R (R Z7652 u21 21) u85 85),Z316⟩,⟨Z1369,Z4937,Z1369,Z1369⟩,⟨(R u112 Z2076 112),Z5837,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2937 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z622,Z4039,Z7851,Z622⟩,⟨Z1505,Z5160,Z1505,Z1505⟩,⟨(R u112 Z2273 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3113,(R Z7200 u74 74),Z3113,Z3113⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4389,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5332,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3317,Z7351,Z3317,Z3317⟩⟩,⟨⟨(R Z1196 u85 85),Z4751,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨(R u49 Z2698 49),Z6668,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3508,(R (R Z7489 u21 21) u85 85),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3613,Z7521,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1242 96),Z4799,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1995,Z5702,Z1995,Z1995⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6934 u21 21) u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u4 Z366 4),Z3832,(R (R Z7676 u21 21) u85 85),(R u4 Z366 4)⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R Z2993 u114 114),(R (R Z7115 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z678,Z4089,Z678,Z678⟩,⟨(R u96 Z1547 96),Z5217,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6260,Z2326,Z2326⟩,⟨Z3147,(R Z7240 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u4 Z992 4),Z4509,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R Z1787 u3 3),Z5414,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2466 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3353,Z7405,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3665,(R (R Z7569 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4868,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2021,Z5746,Z2021,Z2021⟩,⟨Z2823,Z6984,Z2823,Z2823⟩⟩,⟨⟨Z518,Z3864,Z7722,Z518⟩,⟨(R u32 Z1425 32),Z5072,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6104 u74 74),Z2217,Z2217⟩,⟨Z3029,Z7149,Z3029,Z3029⟩⟩,⟨⟨Z740,Z4147,Z740,Z740⟩,⟨(R u32 Z1579 32),Z5259,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨(R u118 Z3192 118),Z7293,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z1038 u68 68),Z4649,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u98 Z1856 98),Z5537,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2485 112),Z6528,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3418,(R (R Z7428 u21 21) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3726,Z7611,(R (R Z295 u66 66) u69 69)⟩,⟨Z1342,Z4913,Z1342,Z1342⟩,⟨(R u48 Z2047 48),Z5795,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2873,(R Z7047 u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u4 Z567 4),Z3975,Z7807,(R u4 Z567 4)⟩,⟨Z1472,Z5138,Z1472,Z1472⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨Z3078,(R Z7174 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4229,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5290,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6414,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3260,Z7331,Z3260,Z3260⟩⟩,⟨⟨Z1148,Z4729,Z1148,Z1148⟩,⟨Z1911,Z5577,Z1911,Z1911⟩,⟨Z2671,Z6620,Z2671,Z2671⟩,⟨Z3460,Z7465,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3774,(R (R Z7657 u21 21) u85 85),(R Z323 u3 3)⟩,⟨Z1375,Z4957,Z1375,Z1375⟩,⟨(R (R Z2108 u9 9) u57 57),Z5864,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2958,Z7084,Z2958,Z2958⟩⟩,⟨⟨Z633,Z4053,Z633,Z633⟩,⟨(R Z1514 u85 85),Z5183,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2280 112),(R Z6190 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,(R Z7207 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4407,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5357,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3321,Z7370,Z3321,Z3321⟩⟩,⟨⟨(R Z1200 u85 85),Z4758,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u118 Z1958 118),Z5645,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6708,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3534,Z7495,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3617,Z7540,(R u4 Z158 4)⟩,⟨Z1254,Z4816,Z1254,Z1254⟩,⟨Z2002,Z5712,Z2002,Z2002⟩,⟨Z2795,Z6958,Z2795,Z2795⟩⟩,⟨⟨(R Z401 u68 68),Z3848,(R (R Z7684 u21 21) u85 85),(R Z401 u68 68)⟩,⟨Z1405,Z5060,Z1405,Z1405⟩,⟨(R u98 Z2170 98),Z6066,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2997 u114 114),Z7120,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z697,Z4097,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5227,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3153,(R Z7257 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R u4 Z1001 4),Z4535,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1796,Z5473,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3372,Z7410,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z249,Z3672,(R (R Z7574 u21 21) u85 85),Z249⟩,⟨Z1316,Z4878,Z1316,Z1316⟩,⟨Z2026,Z5751,Z2026,Z2026⟩,⟨(R Z2835 u115 115),Z7009,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3870,Z7769,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5094,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨Z3037,Z7154,Z3037,Z3037⟩⟩,⟨⟨Z761,Z4177,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5263,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,Z7304,Z3222,Z3222⟩⟩,⟨⟨Z1095,Z4681,Z1095,Z1095⟩,⟨Z1879,Z5548,Z1879,Z1879⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6571,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3428,(R (R Z7433 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z300,Z3758,(R (R Z7634 u21 21) u85 85),Z300⟩,⟨Z1355,Z4923,Z1355,Z1355⟩,⟨(R u112 Z2061 112),Z5816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z7055,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3993,Z7815,(R (R Z612 u68 68) u74 74)⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨(R u48 Z2249 48),Z6158,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3099,(R Z7188 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4259,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5303,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6426,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7336 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1169 u21 21),Z4735,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5582,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6632,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3493,Z7472,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3800,(R (R Z7661 u21 21) u85 85),(R u67 Z332 67)⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨Z2115,Z5871,Z2115,Z2115⟩,⟨(R (R Z2967 u50 50) u57 57),Z7094,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4061,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1518 u85 85),Z5189,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2287 112),(R Z6206 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3130 u57 57),(R Z7224 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z941,Z4423,Z941,Z941⟩,⟨(R u96 Z1658 96),Z5369,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3325,Z7375,Z3325,Z3325⟩⟩,⟨⟨(R u32 Z1209 32),Z4768,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5653,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2763 118),Z6887,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3553,(R (R Z7501 u21 21) u85 85),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3642,Z7545,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4821,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2009,Z5720,Z2009,Z2009⟩,⟨Z2802,(R (R Z6973 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z472,Z3855,Z7697,Z472⟩,⟨Z1409,Z5064,Z1409,Z1409⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3006,Z7127,Z3006,Z3006⟩⟩,⟨⟨(R Z720 u74 74),Z4105,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z5241,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2337,Z6292,Z2337,Z2337⟩,⟨Z3157,(R Z7266 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z1017,Z4567,Z1017,Z1017⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u112 Z2477 112),Z6501,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3394,Z7416,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z267,Z3697,Z7580,Z267⟩,⟨Z1324,Z4904,Z1324,Z1324⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨Z2840,Z7014,Z2840,Z2840⟩⟩,⟨⟨Z545,Z3877,Z7783,Z545⟩,⟨(R u96 Z1446 96),Z5107,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z6123 u21 21) u85 85),Z2229,Z2229⟩,⟨(R Z3049 u115 115),Z7161,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z772,Z4189,Z772,Z772⟩,⟨(R u96 Z1603 96),Z5267,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6390,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3248,Z7313,Z3248,Z3248⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4691,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1887,Z5560,Z1887,Z1887⟩,⟨Z2645,Z6586,Z2645,Z2645⟩,⟨Z3437,Z7441,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z309,Z3762,(R (R Z7639 u21 21) u85 85),Z309⟩,⟨(R Z1359 u74 74),Z4929,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2070 112),Z5832,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z7062,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4025,Z7840,(R (R Z617 u68 68) u74 74)⟩,⟨Z1498,Z5147,Z1498,Z1498⟩,⟨(R u48 Z2260 48),(R Z6173 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,(R Z7193 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z883,Z4297,Z883,Z883⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6448,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7341 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1181,Z4742,Z1181,Z1181⟩,⟨(R Z1948 u54 54),Z5586,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2680 u114 114),Z6650,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3500,Z7485,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3823,(R (R Z7666 u21 21) u85 85),(R u67 Z344 67)⟩,⟨Z1388,Z5001,Z1388,Z1388⟩,⟨(R (R Z2134 u73 73) u97 97),Z5943,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2973,Z7105,Z2973,Z2973⟩⟩,⟨⟨Z660,Z4071,Z660,Z660⟩,⟨(R u32 Z1523 32),Z5196,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,(R Z6230 u74 74),Z2310,Z2310⟩,⟨Z3137,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z967,Z4457,Z967,Z967⟩,⟨(R u98 Z1749 98),Z5374,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2437 112),(R (R Z6470 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3331,Z7394,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1218 32),Z4774,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1978,Z5679,Z1978,Z1978⟩,⟨(R u118 Z2774 118),Z6893,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3561,(R (R Z7506 u21 21) u85 85),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3591,Z7514,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1236 96),Z4784,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,Z5692,Z1992,Z1992⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6908 u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u4 Z354 4),Z3829,(R (R Z7672 u21 21) u85 85),(R u4 Z354 4)⟩,⟨Z1397,Z5030,Z1397,Z1397⟩,⟨Z2142,Z6040,Z2142,Z2142⟩,⟨Z2985,(R (R Z7111 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4081,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5207,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,(R (R Z6248 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3144,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3144,Z3144⟩⟩,⟨⟨Z989,Z4491,Z989,Z989⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5410,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3341,Z7402,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,Z7565,(R u1 Z195 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4860,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2018,Z5743,Z2018,Z2018⟩,⟨Z2815,(R (R Z6979 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3860,Z7709,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5069,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,Z6098,Z2208,Z2208⟩,⟨(R (R Z3023 u51 51) u57 57),Z7143,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4117,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5253,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6318,Z2342,Z2342⟩,⟨(R Z3182 u54 54),(R Z7290 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1030,Z4633,Z1030,Z1030⟩,⟨(R u98 Z1845 98),Z5529,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2482 112),Z6512,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3413,(R (R Z7425 u21 21) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z289,Z3706,Z7608,Z289⟩,⟨Z1337,Z4910,Z1337,Z1337⟩,⟨(R u48 Z2041 48),Z5786,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2869 118),(R Z7042 u74 74),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u67 Z558 67),Z3885,Z7804,(R u67 Z558 67)⟩,⟨(R u96 Z1457 96),Z5132,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,⟨Z3055,Z7171,Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4211,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5286,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3255,Z7326,Z3255,Z3255⟩⟩,⟨⟨(R u118 Z1139 118),Z4721,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1897,Z5565,Z1897,Z1897⟩,⟨(R (R Z2650 u50 50) u51 51),Z6614,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3454,Z7458,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z320,Z3769,(R (R Z7653 u21 21) u85 85),Z320⟩,⟨Z1371,Z4938,Z1371,Z1371⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7074,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z627,Z4043,Z627,Z627⟩,⟨Z1508,Z5164,Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,(R Z7201 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z920,Z4397,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5336,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,Z7352,Z3318,Z3318⟩⟩,⟨⟨(R Z1197 u85 85),Z4752,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u98 Z1955 98),Z5624,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2705 u21 21) u54 54),Z6672,(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩,⟨Z3528,Z7490,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3614,Z7531,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1244 96),Z4805,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1996,Z5704,Z1996,Z1996⟩,⟨Z2787,Z6943,Z2787,Z2787⟩⟩,⟨⟨(R u4 Z372 4),Z3842,(R (R Z7677 u21 21) u85 85),(R u4 Z372 4)⟩,⟨Z1401,Z5057,Z1401,Z1401⟩,⟨(R Z2162 u34 34),(R (R Z6053 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2994 u114 114),(R (R Z7116 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z680,Z4091,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5223,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6262,Z2327,Z2327⟩,⟨Z3150,(R Z7242 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z993,Z4511,Z993,Z993⟩,⟨(R (R Z1788 u3 3) u51 51),Z5416,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2468 48),(R (R Z6486 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3355,Z7407,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3668,(R (R Z7570 u21 21) u85 85),(R u1 Z207 1)⟩,⟨Z1307,Z4870,Z1307,Z1307⟩,⟨Z2022,Z5748,Z2022,Z2022⟩,⟨Z2827,Z6989,Z2827,Z2827⟩⟩,⟨⟨Z519,Z3866,Z7729,Z519⟩,⟨(R u32 Z1426 32),Z5077,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z6106,Z2218,Z2218⟩,⟨Z3031,Z7150,Z3031,Z3031⟩⟩,⟨⟨Z747,Z4161,Z747,Z747⟩,⟨(R u32 Z1580 32),Z5260,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2346,Z6342,Z2346,Z2346⟩,⟨(R u118 Z3193 118),(R (R Z7295 u21 21) u85 85),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z1039 u68 68),Z4653,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u98 Z1858 98),Z5541,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2487 112),Z6532,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3422,(R (R Z7430 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3733,Z7614,(R (R Z296 u66 66) u69 69)⟩,⟨Z1348,Z4915,Z1348,Z1348⟩,⟨(R u48 Z2048 48),Z5810,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2878 118),(R Z7050 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u4 Z579 4),Z3981,Z7812,(R u4 Z579 4)⟩,⟨Z1473,Z5139,Z1473,Z1473⟩,⟨Z2240,Z6148,Z2240,Z2240⟩,⟨Z3080,(R Z7175 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4231,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5291,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6418,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3261,(R (R Z7332 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z1154,Z4731,Z1154,Z1154⟩,⟨(R Z1918 u97 97),Z5578,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2672,Z6622,Z2672,Z2672⟩,⟨Z3465,Z7466,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3793,(R (R Z7658 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1376,Z4961,Z1376,Z1376⟩,⟨(R (R Z2109 u9 9) u57 57),Z5866,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2959,Z7087,Z2959,Z2959⟩⟩,⟨⟨Z634,Z4055,Z634,Z634⟩,⟨Z1515,Z5184,Z1515,Z1515⟩,⟨(R u112 Z2281 112),(R Z6198 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3125,(R Z7214 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4411,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5362,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3322,Z7371,Z3322,Z3322⟩⟩,⟨⟨Z1201,Z4760,Z1201,Z1201⟩,⟨(R u118 Z1960 118),Z5646,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2718 113),Z6710,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3536,Z7497,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3618,Z7542,(R u4 Z159 4)⟩,⟨Z1255,Z4818,Z1255,Z1255⟩,⟨Z2004,Z5713,Z2004,Z2004⟩,⟨Z2796,(R (R Z6959 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z404 u68 68),Z3849,(R (R Z7685 u21 21) u85 85),(R Z404 u68 68)⟩,⟨Z1406,Z5061,Z1406,Z1406⟩,⟨(R u98 Z2176 98),Z6070,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2998 u114 114),Z7122,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5230,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z6284,Z2332,Z2332⟩,⟨Z3154,(R Z7259 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R u4 Z1005 4),Z4541,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u67 Z1798 67),Z5505,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2474 112),(R (R Z6491 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3375,(R (R Z7411 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3675,(R (R Z7575 u21 21) u85 85),Z261⟩,⟨Z1317,Z4880,Z1317,Z1317⟩,⟨Z2027,Z5764,Z2027,Z2027⟩,⟨(R Z2836 u115 115),Z7010,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3873,Z7770,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5097,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z6118,Z2226,Z2226⟩,⟨Z3044,Z7157,Z3044,Z3044⟩⟩,⟨⟨Z762,Z4179,Z762,Z762⟩,⟨(R u96 Z1600 96),Z5264,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,Z7307,Z3228,Z3228⟩⟩,⟨⟨Z1107,Z4683,Z1107,Z1107⟩,⟨Z1881,Z5549,Z1881,Z1881⟩,⟨(R u113 Z2515 113),Z6572,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z303,Z3759,(R (R Z7635 u21 21) u85 85),Z303⟩,⟨(R Z1356 u74 74),Z4924,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2064 112),Z5824,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),(R (R Z7056 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4009,Z7816,(R (R Z613 u68 68) u74 74)⟩,⟨Z1485,Z5144,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z6160,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,(R Z7189 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4263,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1643 96),Z5304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6428,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7337 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1172 u21 21),Z4736,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5583,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6644,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3495,Z7473,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3806,(R (R Z7663 u21 21) u85 85),(R u67 Z333 67)⟩,⟨Z1381,Z4983,Z1381,Z1381⟩,⟨(R Z2130 u97 97),Z5872,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4065,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1520 32),Z5192,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6212 u74 74),Z2295,Z2295⟩,⟨(R Z3131 u57 57),(R Z7226 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4435,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5370,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2434 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,Z7376,Z3326,Z3326⟩⟩,⟨⟨(R u32 Z1210 32),Z4769,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z1968 98),Z5658,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2764 118),(R (R Z6889 u21 21) u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3555,(R (R Z7503 u21 21) u85 85),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3644,Z7546,(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨Z1281,Z4822,Z1281,Z1281⟩,⟨Z2010,Z5724,Z2010,Z2010⟩,⟨Z2807,(R (R Z6974 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z475,Z3856,Z7702,Z475⟩,⟨Z1410,Z5065,Z1410,Z1410⟩,⟨Z2193,Z6086,Z2193,Z2193⟩,⟨Z3009,Z7137,Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z4109,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨Z2338,(R (R Z6301 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3158,(R Z7268 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z1019,Z4577,Z1019,Z1019⟩,⟨(R u4 Z1825 4),Z5524,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u112 Z2478 112),Z6502,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3395,Z7419,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3699,Z7581,(R Z269 u2 2)⟩,⟨Z1325,Z4905,Z1325,Z1325⟩,⟨(R u48 Z2032 48),Z5777,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2864 u54 54),Z7025,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z548,Z3878,Z7794,Z548⟩,⟨(R u96 Z1450 96),Z5110,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R (R Z6124 u21 21) u85 85),Z2230,Z2230⟩,⟨(R Z3050 u115 115),Z7162,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z773,Z4197,Z773,Z773⟩,⟨(R u96 Z1604 96),Z5269,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6392,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3249,Z7319,Z3249,Z3249⟩⟩,⟨⟨(R Z1121 u54 54),Z4697,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1891,Z5561,Z1891,Z1891⟩,⟨Z2646,Z6594,Z2646,Z2646⟩,⟨Z3445,Z7442,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z310,Z3763,(R (R Z7640 u21 21) u85 85),Z310⟩,⟨Z1360,Z4931,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z5833,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z7065,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,Z4027,Z7841,Z618⟩,⟨Z1499,Z5149,Z1499,Z1499⟩,⟨(R u48 Z2261 48),(R Z6175 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,(R Z7195 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z905 u50 50),Z4301,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1647 96),Z5312,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7342 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1192,Z4743,Z1192,Z1192⟩,⟨(R (R Z1950 u34 34) u54 54),Z5592,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2681,Z6652,Z2681,Z2681⟩,⟨Z3503,Z7486,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3825,(R (R Z7667 u21 21) u85 85),(R u67 Z345 67)⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨(R (R Z2135 u73 73) u97 97),Z6030,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2976,Z7106,Z2976,Z2976⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4073,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5197,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,Z6242,Z2311,Z2311⟩,⟨Z3138,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3138,Z3138⟩⟩,⟨⟨(R u67 Z968 67),Z4459,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5376,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2453,(R (R Z6471 u21 21) u85 85),Z2453,Z2453⟩,⟨Z3333,Z7396,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1219 32),Z4775,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1984,Z5681,Z1984,Z1984⟩,⟨(R u118 Z2775 118),Z6895,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3564,(R (R Z7508 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3594,Z7515,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1238 96),Z4785,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z5700,Z1993,Z1993⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6909 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u4 Z359 4),Z3830,(R (R Z7674 u21 21) u85 85),(R u4 Z359 4)⟩,⟨Z1398,Z5046,Z1398,Z1398⟩,⟨Z2143,Z6042,Z2143,Z2143⟩,⟨Z2988,(R (R Z7112 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,⟨(R u32 Z1535 32),Z5211,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2316,Z6252,Z2316,Z2316⟩,⟨Z3145,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z990,Z4501,Z990,Z990⟩,⟨Z1765,Z5411,Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3351,Z7403,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3656,Z7566,(R u1 Z199 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4862,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2019,Z5744,Z2019,Z2019⟩,⟨Z2821,(R (R Z6980 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3861,Z7710,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5070,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z6100,Z2209,Z2209⟩,⟨(R (R Z3025 u51 51) u57 57),Z7145,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4119,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5257,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,Z6325,Z2343,Z2343⟩,⟨(R Z3184 u54 54),(R Z7291 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z1036 u68 68),Z4639,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u98 Z1846 98),Z5530,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2483 112),Z6524,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3415,(R (R Z7426 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z293,Z3708,Z7609,Z293⟩,⟨Z1338,Z4911,Z1338,Z1338⟩,⟨(R u48 Z2044 48),Z5787,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2870 118),(R Z7044 u74 74),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z561 u73 73),Z3886,Z7805,(R Z561 u73 73)⟩,⟨(R u96 Z1458 96),Z5133,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,Z6140,Z2237,Z2237⟩,⟨Z3075,Z7172,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4221,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,Z5287,Z1624,Z1624⟩,⟨(R u112 Z2377 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3258,Z7328,Z3258,Z3258⟩⟩,⟨⟨(R u118 Z1140 118),Z4725,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1899,Z5574,Z1899,Z1899⟩,⟨(R (R Z2651 u50 50) u51 51),Z6616,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3455,Z7460,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3771,(R (R Z7654 u21 21) u85 85),(R Z321 u3 3)⟩,⟨Z1373,Z4940,Z1373,Z1373⟩,⟨(R Z2105 u9 9),Z5859,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2942,Z7075,Z2942,Z2942⟩⟩,⟨⟨Z628,Z4049,Z628,Z628⟩,⟨Z1511,Z5167,Z1511,Z1511⟩,⟨(R u112 Z2275 112),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3119,(R Z7202 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4399,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1652 96),Z5337,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩,⟨⟨(R Z1198 u85 85),Z4754,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5628,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6702,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3615,Z7535,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1245 96),Z4807,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1997,Z5706,Z1997,Z1997⟩,⟨Z2789,(R (R Z6947 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z377,Z3843,(R (R Z7682 u21 21) u85 85),Z377⟩,⟨Z1402,Z5058,Z1402,Z1402⟩,⟨(R u98 Z2164 98),(R (R Z6054 u21 21) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2995,(R (R Z7117 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨Z694,Z4093,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5224,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,Z6266,Z2328,Z2328⟩,⟨Z3151,(R Z7246 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R u4 Z995 4),Z4513,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5417,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3357,Z7408,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3670,(R (R Z7571 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z1312,Z4875,Z1312,Z1312⟩,⟨Z2024,Z5749,Z2024,Z2024⟩,⟨Z2833,Z7001,Z2833,Z2833⟩⟩,⟨⟨Z522,Z3868,Z7731,Z522⟩,⟨(R u32 Z1430 32),Z5083,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z6108,Z2219,Z2219⟩,⟨Z3032,Z7151,Z3032,Z3032⟩⟩,⟨⟨Z748,Z4167,Z748,Z748⟩,⟨(R u32 Z1581 32),Z5261,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2347,Z6350,Z2347,Z2347⟩,⟨Z3207,Z7296,Z3207,Z3207⟩⟩,⟨⟨(R Z1040 u68 68),Z4657,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1869 u68 68),Z5543,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2500 49),Z6569,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3424,(R (R Z7431 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3739,Z7616,(R (R Z298 u66 66) u69 69)⟩,⟨Z1351,Z4916,Z1351,Z1351⟩,⟨(R u48 Z2050 48),Z5813,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2885,(R Z7051 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R u4 Z580 4),Z3983,Z7813,(R u4 Z580 4)⟩,⟨Z1476,Z5140,Z1476,Z1476⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,⟨Z3086,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4243,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z6420,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3262,(R (R Z7334 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z1165,Z4733,Z1165,Z1165⟩,⟨(R (R Z1919 u69 69) u97 97),Z5580,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2673,Z6624,Z2673,Z2673⟩,⟨Z3488,Z7467,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3794,(R (R Z7659 u21 21) u85 85),(R Z326 u3 3)⟩,⟨Z1377,Z4969,Z1377,Z1377⟩,⟨Z2110,Z5867,Z2110,Z2110⟩,⟨Z2962,Z7089,Z2962,Z2962⟩⟩,⟨⟨Z638,Z4057,Z638,Z638⟩,⟨(R Z1516 u85 85),Z5185,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),(R Z6200 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3126 u57 57),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4417,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5363,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3323,Z7373,Z3323,Z3323⟩⟩,⟨⟨(R u32 Z1203 32),Z4762,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5649,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2719 113),Z6712,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3540,Z7498,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3619,Z7543,(R u4 Z160 4)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4819,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2006,Z5714,Z2006,Z2006⟩,⟨Z2797,Z6963,Z2797,Z2797⟩⟩,⟨⟨(R Z405 u68 68),Z3852,(R (R Z7686 u21 21) u85 85),(R Z405 u68 68)⟩,⟨Z1407,Z5062,Z1407,Z1407⟩,⟨(R u98 Z2179 98),Z6074,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2999,Z7125,Z2999,Z2999⟩⟩,⟨⟨Z706,Z4101,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5231,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6286,Z2333,Z2333⟩,⟨Z3155,(R Z7264 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z1011,Z4557,Z1011,Z1011⟩,⟨(R u67 Z1800 67),Z5508,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2475 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3384,Z7414,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z262,Z3677,(R (R Z7576 u21 21) u85 85),Z262⟩,⟨Z1321,Z4900,Z1321,Z1321⟩,⟨Z2028,Z5765,Z2028,Z2028⟩,⟨(R Z2838 u115 115),Z7012,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3874,Z7773,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R (R Z6121 u21 21) u85 85),Z2227,Z2227⟩,⟨(R Z3046 u115 115),Z7159,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z763,Z4183,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5265,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3234,(R (R Z7308 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z1112,Z4685,Z1112,Z1112⟩,⟨Z1885,Z5550,Z1885,Z1885⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6574,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3433,Z7437,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z304,Z3760,(R (R Z7636 u21 21) u85 85),Z304⟩,⟨(R Z1357 u74 74),Z4926,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2065 112),Z5825,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z7057,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4017,Z7817,(R Z614 u74 74)⟩,⟨(R Z1487 u21 21),Z5145,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2255 48),Z6162,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4285,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1644 96),Z5305,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7339 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1173,Z4737,Z1173,Z1173⟩,⟨Z1924,Z5584,Z1924,Z1924⟩,⟨(R (R Z2677 u114 114) u115 115),Z6646,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3496,Z7476,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z335,Z3820,(R (R Z7664 u21 21) u85 85),Z335⟩,⟨Z1382,Z4985,Z1382,Z1382⟩,⟨(R (R Z2131 u73 73) u97 97),Z5879,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7099,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z647,Z4067,Z647,Z647⟩,⟨(R u32 Z1521 32),Z5193,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2301,(R Z6224 u74 74),Z2301,Z2301⟩,⟨Z3132,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4445,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5371,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2435 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3327,Z7382,Z3327,Z3327⟩⟩,⟨⟨(R u32 Z1212 32),Z4772,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5661,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2768 118),Z6890,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3559,(R (R Z7504 u21 21) u85 85),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3645,Z7550,(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨Z1284,Z4843,Z1284,Z1284⟩,⟨Z2014,Z5727,Z2014,Z2014⟩,⟨(R Z2810 u51 51),(R (R Z6975 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z478,Z3857,Z7705,Z478⟩,⟨Z1411,Z5066,Z1411,Z1411⟩,⟨Z2203,Z6090,Z2203,Z2203⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5247,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R (R Z6302 u21 21) u85 85),Z2339,Z2339⟩,⟨(R Z3179 u54 54),(R Z7269 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1022,Z4579,Z1022,Z1022⟩,⟨(R u4 Z1827 4),Z5525,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u112 Z2479 112),Z6503,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3397,Z7420,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3701,Z7597,(R Z270 u2 2)⟩,⟨Z1327,Z4906,Z1327,Z1327⟩,⟨(R u48 Z2035 48),Z5778,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2865,Z7035,Z2865,Z2865⟩⟩,⟨⟨(R u67 Z555 67),Z3879,Z7797,(R u67 Z555 67)⟩,⟨(R u96 Z1451 96),Z5116,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z6126,Z2231,Z2231⟩,⟨(R Z3051 u115 115),Z7168,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z774,Z4199,Z774,Z774⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6394,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3251,(R (R Z7320 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z1133,Z4699,Z1133,Z1133⟩,⟨Z1893,Z5562,Z1893,Z1893⟩,⟨Z2647,Z6602,Z2647,Z2647⟩,⟨Z3446,Z7443,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z314,Z3764,(R (R Z7641 u21 21) u85 85),Z314⟩,⟨Z1362,Z4932,Z1362,Z1362⟩,⟨(R u112 Z2073 112),Z5834,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2934 113),Z7066,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z620,Z4033,Z7842,Z620⟩,⟨Z1502,Z5152,Z1502,Z1502⟩,⟨Z2266,(R Z6178 u74 74),Z2266,Z2266⟩,⟨Z3108,(R Z7196 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4303,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5328,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7345,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1193,Z4745,Z1193,Z1193⟩,⟨(R u98 Z1951 98),Z5597,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2692 49),Z6660,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3505,Z7487,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z346,Z3826,(R (R Z7669 u21 21) u85 85),Z346⟩,⟨Z1390,Z5015,Z1390,Z1390⟩,⟨Z2136,(R Z6034 u74 74),Z2136,Z2136⟩,⟨Z2978,(R (R Z7107 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4075,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z5202,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z6244,Z2312,Z2312⟩,⟨Z3139,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R u67 Z970 67),Z4481,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5389,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2456 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3335,Z7397,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1221 32),Z4776,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1988,Z5684,Z1988,Z1988⟩,⟨(R u118 Z2776 118),Z6899,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3572,(R (R Z7509 u21 21) u85 85),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34290 ok34290)
