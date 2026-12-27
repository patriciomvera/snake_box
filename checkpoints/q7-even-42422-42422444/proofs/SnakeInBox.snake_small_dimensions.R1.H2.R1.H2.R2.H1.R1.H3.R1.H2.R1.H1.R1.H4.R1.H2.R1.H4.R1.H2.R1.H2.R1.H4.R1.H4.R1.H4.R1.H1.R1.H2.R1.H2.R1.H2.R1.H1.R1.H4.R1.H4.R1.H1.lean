import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s34753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83572212203544) (lf 891802892481642532) (lf 90117)) (node (lf 15100813471) (lf 981868287690637336) (lf 15100813471) (lf 15100813471)) (node (lf 129207314800843) (lf 136347495743532) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 6494001586253917896712) (lf 16175194321) (lf 16175194321))) (node (node (lf 106507) (lf 1008898684568207400) (lf 8781623064364780814404) (lf 106507)) (node (lf 11342749833) (lf 92363808899100) (lf 11342749833) (lf 11342749833)) (node (lf 1080987069898670284) (lf 6845694010) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 123154362794042) (lf 1543675923) (lf 1543675923)) (node (lf 450611) (lf 1117021358502264860) (lf 450611) (lf 450611)) (node (lf 136354476007636) (lf 8634058123372137234508) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227961) (lf 7305631310497920057364) (lf 3227961) (lf 3227961))) (node (node (lf 119307817394327) (lf 1080987064931844192) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033730115) (lf 9150566937645734903848) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 666609718919331852) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473761) (lf 7453367393773962166294) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1204363) (lf 1008889885857349643) (lf 8781505954281794551846) (lf 1204363)) (node (lf 15235080355) (lf 9150404799263056248856) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531337228) (lf 954863182198407222) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023635) (lf 7674701293364533772296) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 3892674571) (lf 1071975465952723032) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 131948911886364) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 1144034160575987770) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 7305658327697637818380) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 123154362794056) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1144006672784916520) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338139) (lf 981901273845153876) (lf 6510338139) (lf 6510338139)) (node (lf 3195205) (lf 8781415872393642328084) (lf 3195205) (lf 3195205))) (node (node (lf 50031738707987) (lf 139647037456486) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734143692867) (lf 9372062974519473537064) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411962059) (lf 5682227753418909384712) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 6125039693076896153626) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 100064618266652) (lf 7674728333653995716650) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1080947480969412632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 8043735279319965663286) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 8781587002582412951560) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 100059450884107) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 128649974464540) (lf 3154468903) (lf 3154468903)) (node (lf 5973270551) (lf 1080976068271767624) (lf 5973270551) (lf 5973270551)) (node (lf 3490077) (lf 891789698342109196) (lf 3490077) (lf 3490077))) (node (node (lf 116558232961156) (lf 1053954472319729740) (lf 116558232961156) (lf 116558232961156)) (node (lf 991257) (lf 92365822312488) (lf 991257) (lf 991257)) (node (lf 53332287299617) (lf 1008926170144309338) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375437) (lf 7674755343157132083220) (lf 3375437) (lf 3375437))) (node (node (lf 1279039888305586188) (lf 756688302966538264) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6912794691) (lf 136347495383084) (lf 6912794691) (lf 6912794691)) (node (lf 69826572574827) (lf 6493920521460625080328) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424633) (lf 1071941381092261914) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 136347495137287) (lf 1071953475720167472) (lf 1237127)) (node (lf 22542605918217) (lf 8855446045267516456984) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 9150593966940080570422) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 7969660049559096819724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957257) (lf 1053942377691824182) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 1117009263874179100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120967257) (lf 128649974825032) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 7969669061156398088212) (lf 3309867) (lf 3309867))) (node (node (lf 1677910037) (lf 1144030862041055243) (lf 1677910037) (lf 1677910037)) (node (lf 11732696719070564040734) (lf 8265060171711282511912) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1925347) (lf 9150639026026098540640) (lf 1925347) (lf 1925347)) (node (lf 3408215) (lf 738672808569372694) (lf 3408215) (lf 3408215))) (node (node (lf 12819095707) (lf 756688304174596120) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 1144026463994478636) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735727) (lf 675614717204676616) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408255) (lf 7305658340891777351716) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 83566776221703) (lf 6494019617145101828134) (lf 155659)) (node (lf 15100813457) (lf 1080947480969183256) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478226456714) (lf 1117024657037197356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507124760752) (lf 7674593206973476683784) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1155211) (lf 92365822165003) (lf 909835982688829510) (lf 1155211)) (node (lf 32438747504683) (lf 1008898681950502940) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898653840) (lf 139646433034298) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 128652189450298) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1144050653250650140) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554264) (lf 8634085144969901506636) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391803) (lf 6493992585651732906004) (lf 3391803) (lf 3391803))) (node (node (lf 119307280490633) (lf 1117015860944044043) (lf 119307280490633) (lf 119307280490633)) (node (lf 13356277955) (lf 8855446054063609479208) (lf 13356277955) (lf 13356277955)) (node (lf 2039977) (lf 972858891627593748) (lf 2039977) (lf 2039977)) (node (lf 3359079) (lf 7674737329858134196246) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 1080947482513244184) (lf 882796792738512934) (lf 1597587)) (node (lf 1351717) (lf 954846689523875864) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 1053942375476953142) (lf 114362968260804) (lf 114362968260804)) (node (lf 1728691) (lf 7674728314962298044424) (lf 1728691) (lf 1728691))) (node (node (lf 112159649513604) (lf 119856096297004) (lf 112159649513604) (lf 112159649513604)) (node (lf 26941055082509) (lf 100060390408220) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 131948912361530) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162391) (lf 7305676342096147333132) (lf 3162391) (lf 3162391))) (node (node (lf 46731190542357) (lf 128652189450312) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 7822239234749645635624) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 9150593983432754987092) (lf 8523620447) (lf 8523620447)) (node (lf 3293511) (lf 792714904586289172) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897410068490) (lf 1117021359777448042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953832472922519257092) (lf 954863182198259756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130857656139946) (lf 6493884492663606050824) (lf 130857656139946) (lf 130857656139946)) (node (lf 3441009) (lf 7969714100451206758426) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 9328607260) (lf 8781541985277836836906) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 9150503878454858579992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 8855392018564662329398) (lf 14027448523) (lf 14027448523)) (node (lf 139654621749430) (lf 5534689831825006821388) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1695879) (lf 954863185621057590) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 119852807815196) (lf 7449468967) (lf 7449468967)) (node (lf 6375923735) (lf 1053958868151468104) (lf 6375923735) (lf 6375923735)) (node (lf 3244321) (lf 936825694615896076) (lf 3244321) (lf 3244321))) (node (node (lf 3691192343) (lf 1144026463994478603) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 1144006672785031208) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401054597152) (lf 1117012562409209946) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490125) (lf 8781623037976501747732) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 83567715778584) (lf 4228128799) (lf 4228128799)) (node (lf 13356253318) (lf 6845693996) (lf 13356253318) (lf 13356253318)) (node (lf 69826572574799) (lf 7453151213295266594824) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539321) (lf 7305676353091263610912) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40133852209157) (lf 139647037456412) (lf 7674737351848366751806) (lf 40133852209157)) (node (lf 3288670245) (lf 1080947480969658392) (lf 3288670245) (lf 3288670245)) (node (lf 62127843385361) (lf 1116992771199909942) (lf 62127843385361) (lf 62127843385361)) (node (lf 14093884496544365527102) (lf 5903633720499123699724) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731940489) (lf 1116992771199516679) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1053962166686400540) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901657) (lf 1080992560946430024) (lf 8120901657) (lf 8120901657)) (node (lf 3522861) (lf 6125012668180596998164) (lf 3522861) (lf 3522861))) (node (node (lf 48929945346057) (lf 1053962168901124186) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325175) (lf 9371864816135868874792) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 9372063005305799114848) (lf 15772442787) (lf 15772442787)) (node (lf 3359067) (lf 8781397859094644441110) (lf 3359067) (lf 3359067))) (node (node (lf 53328528793629) (lf 8043537104443686584344) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663051) (lf 1117009263874179116) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374702) (lf 693629115714191368) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3539327) (lf 7674611236765148987428) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817891967762443) (lf 7305703377987562766374) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 819738699897421848) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 954863182198292534) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 7305676339897124077576) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 1080956278874701864) (lf 8781587036667273412678) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1116985074618007580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745555) (lf 1117004865827602490) (lf 745555) (lf 745555)) (node (lf 3293449) (lf 7969714092754625363980) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 136347495383051) (lf 12013707411) (lf 12013707411)) (node (lf 169328146415636) (lf 918826688060948520) (lf 169328146415636) (lf 169328146415636)) (node (lf 12765696389844703002650) (lf 1080976068271980620) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522875) (lf 6494001592850987663380) (lf 3522875) (lf 3522875))) (node (node (lf 972861642219094152) (lf 1144037459983581280) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624729795) (lf 1080956277062680616) (lf 13624729795) (lf 13624729795)) (node (lf 59930564976683) (lf 936839990213214246) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 7674755344256643710998) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 1116976278524854283) (lf 891803991993270310) (lf 872488965)) (node (lf 11342749859) (lf 1080947480969297944) (lf 11342749859) (lf 11342749859)) (node (lf 114362968211596) (lf 7822338321638029361206) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 9328967724) (lf 385055) (lf 385055)) (node (lf 11068532859376786292748) (lf 1008906378532012060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307415701) (lf 1117021358502264890) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 7674638245168773726220) (lf 3293463) (lf 3293463))) (node (node (lf 5704425477) (lf 136347495497735) (lf 5704425477) (lf 5704425477)) (node (lf 1107986125593821334) (lf 8633895973994342301736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087583) (lf 1117009263874326612) (lf 6376087583) (lf 6376087583)) (node (lf 3424585) (lf 7453367392674450538516) (lf 3424585) (lf 3424585))) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295867589) (lf 1053942375476805676) (lf 14295867589) (lf 14295867589)) (node (lf 7584194667) (lf 7674476113383164837896) (lf 7584194667) (lf 7584194667)) (node (lf 3359091) (lf 7305658335394219212826) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 116557292929052) (lf 7674728336952530599984) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 8855392002071987912728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714443) (lf 981884781170737206) (lf 16040714443) (lf 16040714443)) (node (lf 16712122584) (lf 6124985642184786214924) (lf 16712122584) (lf 16712122584))) (node (node (lf 7600842271574581133446) (lf 981884783653765174) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 981896874993221660) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419557378146326) (lf 1008926169741606984) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3211559) (lf 5903633724897170210836) (lf 3211559) (lf 3211559))) (node (node (lf 100615985504407) (lf 1008922874092453972) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104749883086422042) (lf 1008898681950765096) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101198496) (lf 9371999951612480929882) (lf 15101198496) (lf 15101198496)) (node (lf 3342673) (lf 6272613643467817746454) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 1008889885857382424) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 139646433034284) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 5903633718300100444168) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391869) (lf 855771896439357472) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605869320014209030) (lf 819747494782369803) (lf 7453376426261984362564) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 9150638986443679940632) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901350691461298454544) (lf 9371999931821271629878) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114775742) (lf 7231799293808627335180) (lf 17114775742) (lf 17114775742))) (node (node (lf 10805715081) (lf 1144014369970962486) (lf 10805715081) (lf 10805715081)) (node (lf 11879702697) (lf 1080987063388209180) (lf 11879702697) (lf 11879702697)) (node (lf 66526426865689) (lf 1144046255204073544) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 7305604288900155785236) (lf 3309873) (lf 3309873))) (node (node (lf 1677893641) (lf 1117012562409111563) (lf 1677893641) (lf 1677893641)) (node (lf 1144019320927797406) (lf 8634031081983163662376) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1613989) (lf 1144046255204073574) (lf 1613989) (lf 1613989)) (node (lf 3490139) (lf 765694406333644822) (lf 3490139) (lf 3490139))) (node (node (lf 10625473221738958618640) (lf 8855193843688383250456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99739700883462732043010058) (lf 1117012562409111596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 7969714090555602108424) (lf 1974385) (lf 1974385)) (node (lf 83564762955783) (lf 7969786163542802956324) (lf 83564762955783) (lf 83564762955783))))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 792724800190939174) (lf 1335429)) (node (lf 12013838499) (lf 8264961083723387158552) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 1053942375476838454) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 7969786148149640167432) (lf 811059) (lf 811059))) (node (node (lf 24740957888517) (lf 1116985075893731368) (lf 936859779476357194) (lf 24740957888517)) (node (lf 1053937981793255562) (lf 112155286667292) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569923) (lf 1144030862041055290) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 139647305891898) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 92365822197800) (lf 3691307031) (lf 3691307031)) (node (lf 14698561690) (lf 9150666036628746534988) (lf 14698561690) (lf 14698561690)) (node (lf 3309887) (lf 8781397857995132813332) (lf 3309887) (lf 3309887))) (node (node (lf 32437673631771) (lf 136347495743495) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 9150638995239772962856) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 972891876976427088) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506539) (lf 972859989193064470) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409392645) (lf 92361661317131) (lf 972868785286086694) (lf 1409392645)) (node (lf 56627600613411) (lf 954846689523990552) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376005711) (lf 8633995060882726027318) (lf 6376005711) (lf 6376005711)) (node (lf 1040503) (lf 8781541966586139164680) (lf 1040503) (lf 1040503))) (node (node (lf 1302673) (lf 136347495268363) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1144014369366392860) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 1144050653250650170) (lf 117112082825364) (lf 117112082825364)) (node (lf 3375389) (lf 8781532961585907662860) (lf 3375389) (lf 3375389))) (node (node (lf 83572884127876) (lf 139647037456456) (lf 83572884127876) (lf 83572884127876)) (node (lf 991287) (lf 92363809046568) (lf 991287) (lf 991287)) (node (lf 1843297) (lf 9371999948313946046548) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 1144050653250650119) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 4832313388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584194605) (lf 5903624711100845686792) (lf 7584194605) (lf 7584194605)) (node (lf 3506547) (lf 891797394923503642) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 123151744991243) (lf 7969885249331675054128) (lf 188423)) (node (lf 819750800901554310) (lf 981868288496320536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 9371927874227233570870) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 100064618659894) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1008922871206674460) (lf 16040452267) (lf 16040452267)) (node (lf 5973385289) (lf 123152148201544) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 6493929535256949604372) (lf 3326247) (lf 3326247))) (node (node (lf 819742003801809030) (lf 1117009264881107028) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 69823216705583) (lf 1116985074618269736) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181492323) (lf 1080987063388258400) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 720658410059857942) (lf 3473749) (lf 3473749))) (node (node (lf 10805829787) (lf 1116976278524887064) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 112157031759916) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735787) (lf 7231799291609604079624) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506557) (lf 7674737335355692335136) (lf 3506557) (lf 3506557)))) (node (node (node (lf 756683911430455428) (lf 954855489039663144) (lf 8781541999571487998020) (lf 756683911430455428)) (node (lf 11879653543) (lf 9372062965723380514840) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353741) (lf 112155286896698) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075))) (node (node (lf 14027071633) (lf 116553870163979) (lf 14027071633) (lf 14027071633)) (node (lf 132503030800529) (lf 131948912361500) (lf 132503030800529) (lf 132503030800529)) (node (lf 136904298930389) (lf 8855392030659290234956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473717) (lf 6051252713483388846100) (lf 3473717) (lf 3473717))) (node (node (lf 5972959257) (lf 1144034161448697946) (lf 5972959257) (lf 5972959257)) (node (lf 1450145) (lf 8265123222106065813544) (lf 1450145) (lf 1450145)) (node (lf 61029808136231) (lf 9372063010803357253738) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884619280) (lf 83566776385560) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129206509478091) (lf 1117015860944044076) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171696) (lf 7305649318299359805448) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 756688309341978648) (lf 7674728330355460833316) (lf 756688309341978648) (lf 756688309341978648)))))) (node (node (node (node (node (lf 155653) (lf 819738704125280280) (lf 8781541981979301953572) (lf 155653)) (node (lf 10805780625) (lf 1008889885857513496) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768067) (lf 1080992560946429996) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 7010510420318724866056) (lf 16175194289) (lf 16175194289))) (node (node (lf 221195) (lf 1008898681950502923) (lf 1071964470836445252) (lf 221195)) (node (lf 11879653513) (lf 918826688060915740) (lf 11879653513) (lf 11879653513)) (node (lf 1008921229322190992) (lf 128649974579258) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 123154631229498) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 1144042956669141020) (lf 483379) (lf 483379)) (node (lf 123159866671256) (lf 8855419052257054507084) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277113) (lf 7969714097152671875092) (lf 3277113) (lf 3277113))) (node (node (lf 119307280507017) (lf 1080987063388209163) (lf 119307280507017) (lf 119307280507017)) (node (lf 6644342851) (lf 9371927866530652176424) (lf 6644342851) (lf 6644342851)) (node (lf 13208400242012120989734) (lf 936825696562053132) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490145) (lf 7674728322658879438870) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 1008889888743620632) (lf 7305793449980110340134) (lf 1335435)) (node (lf 12013887651) (lf 9371765728147973521432) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 981884780365283382) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 7969849198544423469064) (lf 2023603) (lf 2023603))) (node (node (lf 79174300680324) (lf 9328607276) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926672416811) (lf 136347495268380) (lf 59926672416811) (lf 59926672416811)) (node (lf 1531272257522515988) (lf 1080987063388209210) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326223) (lf 7674593209172499939340) (lf 3326223) (lf 3326223))) (node (node (lf 1946329107) (lf 123154631229512) (lf 1946329107) (lf 1946329107)) (node (lf 105015642742935) (lf 819747495050919976) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 8855419056655101018196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227973) (lf 7231916391796985692180) (lf 3227973) (lf 3227973))) (node (node (lf 85231410240267290920763402) (lf 139646433280011) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 100059450884140) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962027) (lf 5903588682303826657288) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 7010483408616565243930) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 100059182235659) (lf 7969876238833885413418) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1116976278525247512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 8265096208204882935862) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 972852292611670024) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 100064886734902) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 136347495383068) (lf 4228243499) (lf 4228243499)) (node (lf 6376022087) (lf 1117004865827602504) (lf 6376022087) (lf 6376022087)) (node (lf 3522845) (lf 8781541968785162420236) (lf 3522845) (lf 3522845))) (node (node (lf 116558434312324) (lf 1117004865827602439) (lf 116558434312324) (lf 116558434312324)) (node (lf 1405189058061467672) (lf 1053934678895444008) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1585320401457315920) (lf 8855446081551400173658) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391821) (lf 909808494898135060) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 83565836730392) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 112155286896684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929871) (lf 7010429355525432049672) (lf 62129856929871) (lf 62129856929871)) (node (lf 3449251) (lf 7305649331493499338784) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 136348502523932) (lf 7305793463174249873470) (lf 1368199)) (node (lf 3288670247) (lf 9150593950447406153752) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 9371954895824997842998) (lf 62128917192781) (lf 62128917192781)) (node (lf 14093884496544902529118) (lf 666609716973174796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288604689) (lf 1080963973643681799) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1144030862041055260) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 131948912361544) (lf 6510288921) (lf 6510288921)) (node (lf 3375405) (lf 675621314274443284) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768329) (lf 1008926169741606923) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 8633995053186144632872) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859779) (lf 9371999954911015813216) (lf 1859779) (lf 1859779)) (node (lf 3424599) (lf 7305658333195195957270) (lf 3424599) (lf 3424599))) (node (node (lf 12819095703) (lf 756688305114120216) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 1008922871206674476) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485263) (lf 8781325793804024987656) (lf 140203773485263) (lf 140203773485263)) (node (lf 3441023) (lf 7674593222366639472676) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286731) (lf 83566776221707) (lf 7010528451209908797478) (lf 286731)) (node (lf 1008894837821472912) (lf 1116976278525018136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058123378647646346) (lf 1144046255204073516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007735) (lf 7969741112153366380552) (lf 1007735) (lf 1007735))) (node (node (lf 1269899) (lf 92368305700904) (lf 8781560015069509140550) (lf 1269899)) (node (lf 58827026571307) (lf 92365822165020) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 981896874993221690) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7010483400919983849484) (lf 3178761) (lf 3178761))) (node (node (lf 3422773267) (lf 131948912001035) (lf 3422773267) (lf 3422773267)) (node (lf 100067571941522) (lf 819747494782402600) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 8855446073854818779212) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 7305649324896429572116) (lf 3440955) (lf 3440955))) (node (node (lf 119307817394313) (lf 1117015862219309152) (lf 119307817394313) (lf 119307817394313)) (node (lf 13624713411) (lf 9150593959243499175976) (lf 13624713411) (lf 13624713411)) (node (lf 16712081577) (lf 720658412006014998) (lf 16712081577) (lf 16712081577)) (node (lf 3408231) (lf 7969885235038023893014) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 1080947482781679640) (lf 7453376409769309945894) (lf 1597603)) (node (lf 3020202019) (lf 981868287690752024) (lf 3020202019) (lf 3020202019)) (node (lf 936861435992506508) (lf 1080963973643829302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 7969876220142187741192) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253969) (lf 123151745122315) (lf 253969) (lf 253969)) (node (lf 59926672416805) (lf 918834384642424860) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530437) (lf 136347495743546) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 5704458261) (lf 131948912115719) (lf 5704458261) (lf 5704458261)) (node (lf 855784546461073558) (lf 8043600163634562908200) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338079) (lf 9371954912317672259668) (lf 6510338079) (lf 6510338079)) (node (lf 3342663) (lf 8781442893991406600212) (lf 3342663) (lf 3342663))) (node (node (lf 86871821664394) (lf 1144042956669141003) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289283) (lf 981884780365135916) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857655943338) (lf 7231754255613330292744) (lf 130857655943338) (lf 130857655943338)) (node (lf 3457393) (lf 720660609083113498) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 9060286492) (lf 8781587021274110623786) (lf 11074117765)) (node (lf 96218610196643) (lf 8043735262827291246616) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027448519) (lf 9150539923744552026166) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 954863182198259723) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 123151745351708) (lf 7449600047) (lf 7449600047)) (node (lf 7986733079) (lf 1080980466318344264) (lf 7986733079) (lf 7986733079)) (node (lf 3277089) (lf 972854491634925580) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 981901273039798283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 918826688061177896) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622460577) (lf 1144034160576086106) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178833) (lf 5903651740395191353366) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 918817891967795224) (lf 6375612447) (lf 6375612447)) (node (lf 13826056326) (lf 128649974579244) (lf 13826056326) (lf 13826056326)) (node (lf 69826572574767) (lf 7969660047360073564168) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 765699903891783712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 139647305891868) (lf 7969885257028256448574) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 1116976278525493272) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553310987325458780586000) (lf 1144014369366786102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204310388927) (lf 6051207673089068548108) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1117012562409111580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332425) (lf 1117021358502264904) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178801) (lf 6272586620770541846548) (lf 3178801) (lf 3178801))) (node (node (lf 5972893719) (lf 1080983766665396314) (lf 5972893719) (lf 5972893719)) (node (lf 17114325167) (lf 8043735271623384268840) (lf 17114325167) (lf 17114325167)) (node (lf 1859781) (lf 1080992560946430054) (lf 1859781) (lf 1859781)) (node (lf 3391835) (lf 6494019608349008805910) (lf 3391835) (lf 3391835))) (node (node (lf 18143888220177) (lf 8264898033328603856920) (lf 18143888220177) (lf 18143888220177)) (node (lf 50033081294923) (lf 1144030862041055276) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317913600174) (lf 7231844327605877866504) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 9060286475) (lf 7969759141945038684196) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 1106053) (lf 918817896196046872) (lf 7453277330577507614758) (lf 1106053)) (node (lf 2886000675) (lf 7527091320773662916632) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 981884780365168694) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 7231916385199915925512) (lf 1007699) (lf 1007699))) (node (node (lf 24740957921293) (lf 1116985074618007559) (lf 972886377472131142) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 1144006672784883740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1144026463994478650) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 6272631652368769122316) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 136348770959418) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 954855485616783400) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 1117004865827815500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162431) (lf 7231871355800711905300) (lf 3162431) (lf 3162431))) (node (node (lf 972865490711134344) (lf 128649974824971) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161600707) (lf 1116985074618515496) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801067) (lf 972885279906660420) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 7969930271034297679894) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 1116976279800709144) (lf 8781541983078813581350) (lf 1409359877)) (node (lf 11342749829) (lf 1116976278525132824) (lf 11342749829) (lf 11342749829)) (node (lf 1695823) (lf 8043699250522946633782) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 7674737322161552801800) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 128652189450284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 100062403674140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708356) (lf 1144042956669141050) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195163) (lf 7969786150348663422988) (lf 3195163) (lf 3195163))) (node (node (lf 83418980732527781374738436) (lf 136348502523976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220062870) (lf 8855256902879259574312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604047) (lf 1144030862041202772) (lf 8523604047) (lf 8523604047)) (node (lf 3457353) (lf 7674728321559367811092) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 1117024657037197323) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 1080963973643681836) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742797) (lf 7969624018563054534664) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 747682206847385626) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 116557561364508) (lf 7969876242132420296752) (lf 13221798021)) (node (lf 783718705347707014) (lf 9150539907251877609496) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16040714439) (lf 8634058111277509328950) (lf 16040714439) (lf 16040714439)) (node (lf 1040507) (lf 6272559594774731063308) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 1008906378532012039) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 1008918473160097820) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422855913029654) (lf 1080983764853276744) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3227943) (lf 6051207677487115059220) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 116555078336523) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124557991190806554) (lf 92365822427176) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709555343520) (lf 9150666044325327929434) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375445) (lf 7305631311597431685142) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 83569729044504) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 954875276826345516) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 6124994647185017716744) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 7305793446681575456800) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001391241) (lf 92368305340456) (lf 7674737355146901635140) (lf 92919001391241)) (node (lf 92919941079177) (lf 9371999915328597213208) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573325) (lf 9150666024534118629430) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114710206) (lf 7453160222693544607756) (lf 17114710206) (lf 17114710206))) (node (node (lf 11879456905) (lf 1144014370239397942) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 1117015860944044060) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 1144050653250650184) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375413) (lf 7969687075554907602964) (lf 3375413) (lf 3375413))) (node (node (lf 5972893717) (lf 1117012563684425818) (lf 5972893717) (lf 5972893717)) (node (lf 1564849) (lf 8855392010868080934952) (lf 1564849) (lf 1564849)) (node (lf 15168209060) (lf 1144050653250650214) (lf 15168209060) (lf 15168209060)) (node (lf 3539291) (lf 7305703369191469744150) (lf 3539291) (lf 3539291))) (node (node (lf 87046200935750735069642768) (lf 9150341748868272947224) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291179273090748661770) (lf 1144034160575987756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 6125057697579801018376) (lf 62129856716849) (lf 62129856716849)) (node (lf 83571943637016) (lf 792723700679311396) (lf 83571943637016) (lf 83571943637016))))) (node (node (node (node (lf 1597573) (lf 981868287690473483) (lf 8781442903887011250214) (lf 1597573)) (node (lf 15235063971) (lf 819738701910687768) (lf 15235063971) (lf 15235063971)) (node (lf 12248998395249496195084) (lf 1080963973643714614) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 792708307516522504) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 1144006673658003496) (lf 972891875030270032) (lf 42334217805837)) (node (lf 128654538793098) (lf 116553870049308) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569875) (lf 1053962166686400570) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 8781388846397831544844) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 112159514787912) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1053934678895329320) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698496154) (lf 9372026965513663807564) (lf 14698496154) (lf 14698496154)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 136348502524006) (lf 32437539397651) (lf 32437539397651)) (node (lf 8338874188302428700867) (lf 9371999924124690235432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609002) (lf 114357464449104) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539307) (lf 8781623039076013375510) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483134469) (lf 92368305192988) (lf 7305703380186586021930) (lf 2483134469)) (node (lf 56628003282983) (lf 1008889885857742872) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449747535) (lf 8855355989767643299894) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7674755336560062316552) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 136348770959404) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 4832313372) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 981896874993221704) (lf 118761551593620) (lf 118761551593620)) (node (lf 3391773) (lf 7453376395475658784780) (lf 3391773) (lf 3391773))) (node (node (lf 954846693886673028) (lf 954875276826345483) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120623129) (lf 918826688061063208) (lf 8120623129) (lf 8120623129)) (node (lf 53332690018385) (lf 9150666041026793046100) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 7969885233938512265236) (lf 3244363) (lf 3244363))) (node (node (lf 1279039888305635348) (lf 1144050653854679160) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 112155286781996) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 6051198663690790535176) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 8781541976481743814682) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 123154631229468) (lf 891809489551409200) (lf 319495)) (node (lf 1384489) (lf 8855419023669752184856) (lf 1384489) (lf 1384489)) (node (lf 62127843434569) (lf 1008906378935009334) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007725) (lf 7305577262904345001996) (lf 1007725) (lf 1007725))) (node (node (lf 5435957261) (lf 100062403674123) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 116555078336540) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 1080987063388209224) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 7010438369321756573716) (lf 3162411) (lf 3162411))) (node (node (lf 819742003734659206) (lf 1117009263874179083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705567) (lf 1144006672785145896) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913024067) (lf 1117015860944093280) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 6272631657866327261206) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 1143997876691763224) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 1053954470104891436) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090831) (lf 7305586267904576503816) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539325) (lf 891800693458386976) (lf 3539325) (lf 3539325)))) (node (node (node (lf 756688309476966532) (lf 954855485616750603) (lf 7969930296323065118788) (lf 756688309476966532)) (node (lf 11342766217) (lf 92361929850908) (lf 11342766217) (lf 11342766217)) (node (lf 123709085556881) (lf 116553870278714) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 116557561364538) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 136347495743516) (lf 16174686353) (lf 16174686353)) (node (lf 123709622493337) (lf 9150539935839179931724) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522869) (lf 6125039689778361270292) (lf 3522869) (lf 3522869))) (node (node (lf 5972893705) (lf 123154362843232) (lf 5972893705) (lf 5972893705)) (node (lf 12752126112) (lf 981877084589342760) (lf 12752126112) (lf 12752126112)) (node (lf 65427854647335) (lf 9372063014101892137072) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375457) (lf 855766398881218582) (lf 3375457) (lf 3375457))) (node (node (lf 10625756950164750401552) (lf 83567715909656) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 120410282221763) (lf 1144037459110920236) (lf 120410282221763) (lf 120410282221763)) (node (lf 13577312605488510795824) (lf 7674584199774221926408) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 756688302966505483) (lf 7969876235535350530084) (lf 756688302966505483) (lf 756688302966505483)))))) (node (node (node (node (node (lf 286725) (lf 819738698689216523) (lf 972867685774458916) (lf 286725)) (node (lf 123705863905425) (lf 83569729175576) (lf 123705863905425) (lf 123705863905425)) (node (lf 8043708269824413548682) (lf 1117021358502264876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 7231871349203642138632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352267) (lf 1008898684836642856) (lf 7674755370644922777670) (lf 352267)) (node (lf 792726454291169416) (lf 954855485616750620) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080978823360118928) (lf 131948912115770) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 6845579275) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1117024657037197340) (lf 3959873587) (lf 3959873587)) (node (lf 136354006204568) (lf 9150566957436944203852) (lf 136354006204568) (lf 136354006204568)) (node (lf 3309881) (lf 8781370836397368541204) (lf 3309881) (lf 3309881))) (node (node (lf 88520954912905) (lf 1117015860944044039) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 1008898682353614888) (lf 5033746499) (lf 5033746499)) (node (lf 2040049) (lf 891794098334777364) (lf 2040049) (lf 2040049)) (node (lf 3514795) (lf 7969876227838769135638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 83571944243224) (lf 7674728331454972461094) (lf 1597579)) (node (lf 15235113123) (lf 83567716024344) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1008906378532159542) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 9328721964) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 24741897609229) (lf 139646432804892) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544182333624451366932) (lf 1117015860944044090) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 747674510265991180) (lf 3195157) (lf 3195157))) (node (node (lf 5704425491) (lf 9060532296) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322663) (lf 819747495990444072) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034719) (lf 9150566961834990714964) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162439) (lf 7305703368091958116372) (lf 3162439) (lf 3162439))) (node (node (lf 85232590831888008332066826) (lf 1080992562758418538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181701) (lf 100060390408236) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407411765419) (lf 6051162634893771505672) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 7231844337501482516506) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074084997) (lf 100064886702108) (lf 7453376411968333201450) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1143997876692123672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 954863183406465078) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 8781623031379431981064) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 100064618414134) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 139646432919580) (lf 7449468971) (lf 7449468971)) (node (lf 5570617367) (lf 1144026463994478664) (lf 5570617367) (lf 5570617367)) (node (lf 3178785) (lf 909804096851623948) (lf 3178785) (lf 3178785))) (node (node (lf 1237015) (lf 1117004865827602443) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 1080956277062320168) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315872) (lf 9150593986731289870426) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440973) (lf 7969930269934786052116) (lf 3440973) (lf 3440973))) (node (node (lf 2214846491) (lf 819738698689249304) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 116553870278700) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826572574823) (lf 7231790284410349322248) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473785) (lf 7305658338692754096160) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 136347495137291) (lf 7674728344649111994430) (lf 1630343)) (node (lf 26940786663433) (lf 9371954879332323426328) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 1053942375477198902) (lf 62128917192777) (lf 62128917192777)) (node (lf 14093884496544902529086) (lf 8781316788803793485836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 1008926169741606940) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120901705) (lf 136347495743560) (lf 8120901705) (lf 8120901705)) (node (lf 3440941) (lf 8781325800401094754324) (lf 3440941) (lf 3440941))) (node (node (lf 2214797335) (lf 1008926172627337306) (lf 2214797335) (lf 2214797335)) (node (lf 12819292335) (lf 8855355982071061905448) (lf 12819292335) (lf 12819292335)) (node (lf 1859747) (lf 9150666047623862812768) (lf 1859747) (lf 1859747)) (node (lf 3473751) (lf 7969741119849947774998) (lf 3473751) (lf 3473751))) (node (node (lf 855771900802187414) (lf 7527028270378879615000) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12101460469257547055112) (lf 1053958868151468076) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 140203773485231) (lf 5903651732698609958920) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473791) (lf 7969741127546529169444) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 83572212318232) (lf 7674611237864660615206) (lf 286739)) (node (lf 1335331) (lf 1143997876691894296) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1144050653250650156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 747672311242735624) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1053934681110429736) (lf 7969930297422576746566) (lf 1400971)) (node (lf 32438613270563) (lf 1053934678895296540) (lf 32438613270563) (lf 32438613270563)) (node (lf 696403) (lf 1053954470104891450) (lf 696403) (lf 696403)) (node (lf 3227913) (lf 7231844329804901122060) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 131950724382778) (lf 10134659219) (lf 10134659219)) (node (lf 417813) (lf 92362869407784) (lf 417813) (lf 417813)) (node (lf 52232909840411) (lf 9150593979034708475980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 7969732111551181389844) (lf 3473723) (lf 3473723))) (node (node (lf 720660063086346376) (lf 1144037459715145824) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 9371954888128416448552) (lf 14161584323) (lf 14161584323)) (node (lf 16644964520) (lf 936831194120192022) (lf 16644964520) (lf 16644964520)) (node (lf 3424615) (lf 891795195900248086) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 1116976278524854279) (lf 7674737338654227218470) (lf 7158066364012550996100)) (node (lf 3020234789) (lf 83569729290264) (lf 3020234789) (lf 3020234789)) (node (lf 114362968260748) (lf 1116992771199664182) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 882780300064096264) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 123154631229484) (lf 385041) (lf 385041)) (node (lf 59926403915789) (lf 954863182198259740) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530389) (lf 139646433280058) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 7969759128750899150860) (lf 3227927) (lf 3227927))) (node (node (lf 1946329093) (lf 131950455947336) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087631) (lf 1053958868151615572) (lf 6376087631) (lf 6376087631)) (node (lf 3375433) (lf 7969849205141493235732) (lf 3375433) (lf 3375433))) (node (node (lf 119857371897994) (lf 1144042957541720170) (lf 119857371897994) (lf 119857371897994)) (node (lf 13758931139) (lf 1008906378532012076) (lf 13758931139) (lf 13758931139)) (node (lf 129207784521898) (lf 7305541231908302716936) (lf 129207784521898) (lf 129207784521898)) (node (lf 3482023) (lf 738675007592628250) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 4832067595) (lf 972870984309342250) (lf 13221601413)) (node (lf 100616656707747) (lf 954846690732048408) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040730831) (lf 9371900852629469298742) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 5903624713299868942348) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 954863185889493046) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 136347495497756) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856315781190) (lf 1117009263874179144) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3293473) (lf 1071933684510867468) (lf 3293473) (lf 3293473))) (node (node (lf 87421443301523) (lf 981901276328181844) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104751532957909018) (lf 954855485617012776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101264080) (lf 8855491117547673960538) (lf 15101264080) (lf 15101264080)) (node (lf 3211601) (lf 6272586621870053474326) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 954846689523630104) (lf 2080595991) (lf 2080595991)) (node (lf 113263053914246) (lf 131948912115756) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438324327) (lf 666607517949919240) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 7305703374689027883040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 92368305225768) (lf 891817186132803646) (lf 79791760533807327459983364)) (node (lf 2751766537) (lf 1143997876692369432) (lf 2751766537) (lf 2751766537)) (node (lf 101553901283135817486237712) (lf 8855491097756464660534) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114775790) (lf 6272568601973985820684) (lf 17114775790) (lf 17114775790))) (node (node (lf 11879456909) (lf 1116992771199516683) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 123152148201500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 1144042956669141064) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211569) (lf 7010456383720266088468) (lf 3211569) (lf 3211569))) (node (node (lf 18143619751945) (lf 1117012562409111559) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 1859749) (lf 1117021358502264934) (lf 1859749) (lf 1859749)) (node (lf 3440987) (lf 7010528442413815775254) (lf 3440987) (lf 3440987))) (node (node (lf 53328528777241) (lf 756688307127386136) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829174317131) (lf 119853613269036) (lf 58829174317131) (lf 58829174317131)) (node (lf 1144046262788145326) (lf 7305631303900850290696) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 119856096296967) (lf 7305703376888051138596) (lf 119856096296967) (lf 119856096296967))))) (node (node (node (node (lf 1138821) (lf 954846692946640920) (lf 7674638259462424887334) (lf 1138821)) (node (lf 11208532131) (lf 7822239225953552613400) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1008906378532044854) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 7305703361494888349704) (lf 1007667) (lf 1007667))) (node (node (lf 42333143965709) (lf 1116985075625295912) (lf 8781623065464292442182) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 100059182366748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 1053958868151468090) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 7305649320498383061004) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 139647037456442) (lf 10403111059) (lf 10403111059)) (node (lf 4228309031) (lf 981877083783659560) (lf 4228309031) (lf 4228309031)) (node (lf 120410684874907) (lf 8855491109851092566092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 7305658332095684329492) (lf 3244351) (lf 3244351))) (node (node (lf 972865490711117960) (lf 131950455947366) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235342531) (lf 1144006672785391656) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 936857582399258694) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 936831192174034966) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 1143997877296545816) (lf 7969930279830390702118) (lf 2483101701)) (node (lf 92370051022980) (lf 1143997876692008984) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436465227) (lf 8265060179407863906358) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7969885227341442498568) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 131950724382764) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786243596) (lf 1080963973643681820) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118761551708308) (lf 1117024657037197370) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083))) (node (node (lf 117108257235091) (lf 136347495497739) (lf 117108257235091) (lf 117108257235091)) (node (lf 450601) (lf 9150404808059149271080) (lf 450601) (lf 450601)) (node (lf 8523603999) (lf 8855491114249139077204) (lf 8523603999) (lf 8523603999)) (node (lf 3490121) (lf 7969876226739257507860) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236557) (lf 1117024658312331376) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931077) (lf 1116992771199516716) (lf 13758931077) (lf 13758931077)) (node (lf 7315742765) (lf 5534689829625983565832) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 7010528444612839030810) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 119852807454731) (lf 7453376415266868084784) (lf 1105927)) (node (lf 819747502366670982) (lf 9371900836136794882072) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1071971074416656582) (lf 8855419040162426601526) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1007723) (lf 6493920523659648335884) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 1117004865827602460) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1117012562409111624) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 6124994653782087483412) (lf 3260711) (lf 3260711))) (node (node (lf 711652314142883974) (lf 1053958868151468043) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 1053934678895558696) (lf 1564735) (lf 1564735)) (node (lf 123709555343520) (lf 9372026973210245202010) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391829) (lf 7453205264187376533526) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 1053925882802176024) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 981896874993221676) (lf 48933703852103) (lf 48933703852103)) (node (lf 110621361578709332567638062) (lf 6272568599774962565128) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3441021) (lf 7674728328156437577760) (lf 3441021) (lf 3441021)))) (node (node (node (lf 6198790635083801870468) (lf 92368037019688) (lf 7969885260326791331908) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 9150666008041444212760) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595533) (lf 9372026953419035902006) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204243271870) (lf 7674521151578461880332) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14026940553) (lf 4832313355) (lf 14026940553) (lf 14026940553)) (node (lf 11879653521) (lf 1144037459110920220) (lf 11879653521) (lf 11879653521)) (node (lf 53332287234073) (lf 8265096220299510841420) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391797) (lf 693635712783958036) (lf 3391797) (lf 3391797))) (node (node (lf 2214797321) (lf 1144034160575987719) (lf 2214797321) (lf 2214797321)) (node (lf 1564833) (lf 9150539916047970631720) (lf 1564833) (lf 1564833)) (node (lf 61029808365607) (lf 9150666053121420951658) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162463) (lf 792716004097916950) (lf 3162463) (lf 3162463))) (node (node (lf 10625756950164884652056) (lf 9371702677753190219800) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99740291233317385788735498) (lf 1053965465221333036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722499121) (lf 6272631650169745866760) (lf 62129722499121) (lf 62129722499121)) (node (lf 83564762955787) (lf 7969849213937586257956) (lf 83564762955787) (lf 83564762955787))))) (node (node (node (node (lf 1204359) (lf 981868290979348504) (lf 7969849215037097885734) (lf 1204359)) (node (lf 11476983971) (lf 8633895965198249279512) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 1116992771199549494) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13651140118577370775602) (lf 7231979435594699227144) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 80999653353768227677749252) (lf 100059182366731) (lf 8781623070961850581072) (lf 80999653353768227677749252)) (node (lf 128654337392778) (lf 119852807585820) (lf 128654337392778) (lf 128654337392778)) (node (lf 981901281160872082) (lf 1080983764853276730) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 6272640659568023879692) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 116557292929096) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1080956277062205480) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 9372062994310682837068) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 7674611227969055965204) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 136347495743499) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 9150666016837537234984) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261412394) (lf 1071971068778758224) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260783) (lf 1071939182069006358) (lf 3260783) (lf 3260783)))) (node (node (node (lf 4630618117) (lf 2953019403) (lf 7969786166841337839658) (lf 4630618117)) (node (lf 56628540153895) (lf 83569729404952) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 9150503894947532996662) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 7969930263337716285448) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 139647305891884) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 116553870163996) (lf 4228259887) (lf 4228259887)) (node (lf 6376071239) (lf 112157031759944) (lf 6376071239) (lf 6376071239)) (node (lf 3440925) (lf 7674737324360576057356) (lf 3440925) (lf 3440925))) (node (node (lf 116558434312338) (lf 1008918476045942860) (lf 116558434312338) (lf 116558434312338)) (node (lf 335897) (lf 954855485616898088) (lf 335897) (lf 335897)) (node (lf 53332690018337) (lf 9372026969911710318676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260747) (lf 891794096388620308) (lf 3260747) (lf 3260747))) (node (node (lf 1279039888305635340) (lf 1144050653250650123) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5302198343) (lf 128649974464556) (lf 5302198343) (lf 5302198343)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 936833391197290522) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 6845333515) (lf 8781541988576371720240) (lf 581639)) (node (lf 26940786663461) (lf 9150566928849641881624) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 8634085132875273601078) (lf 62128917192783) (lf 62128917192783)) (node (lf 25502367852) (lf 7453151215494289850380) (lf 25502367852) (lf 25502367852))) (node (node (lf 2214731785) (lf 1053942377423388726) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1053958868151468060) (lf 16040452263) (lf 16040452263)) (node (lf 5973385241) (lf 1117015860944044104) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 7305586274501646270484) (lf 3195179) (lf 3195179))) (node (node (lf 1253401) (lf 1117009265149542484) (lf 1253401) (lf 1253401)) (node (lf 11732412989545260630046) (lf 7822338313941447966760) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024035) (lf 1144037459110969440) (lf 6913024035) (lf 6913024035)) (node (lf 3539285) (lf 6493992586751244533782) (lf 3539285) (lf 3539285))) (node (node (lf 12819112095) (lf 756688303235072024) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 1080976068271767596) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 7674521149379438624776) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359103) (lf 8781541979780278698016) (lf 3359103) (lf 3359103)))) (node (node (node (lf 756688309946753158) (lf 954855489308098600) (lf 8781587035567761784900) (lf 756688309946753158)) (node (lf 97318121808009) (lf 819747494782369820) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178579089) (lf 119852807815226) (lf 132505178579089) (lf 132505178579089)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 7674638256168252833928) (lf 119852807700491) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080961229026295952) (lf 139646433280028) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762026649) (lf 9371900864724097204300) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178809) (lf 7010483405318030360596) (lf 3178809) (lf 3178809))) (node (node (lf 88520954929301) (lf 123152148201483) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 8634058103580927934504) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 936823497538797576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408225) (lf 8781505945485701529622) (lf 3408225) (lf 3408225))) (node (node (lf 10805829785) (lf 918817891967926296) (lf 10805829785) (lf 10805829785)) (node (lf 129206375243971) (lf 128649974825004) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792661942320) (lf 7969732104954111623176) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 756688309610414104) (lf 7453376408669798318116) (lf 756688309610414104) (lf 756688309610414104)))))) (node (node (node (node (node (lf 548869) (lf 819738704393715736) (lf 8781623046772594769956) (lf 548869)) (node (lf 15100813465) (lf 1053925882802307096) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 1144042956669141036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16174948529) (lf 7305658325498614562824) (lf 16174948529) (lf 16174948529))) (node (node (lf 614411) (lf 92368037265448) (lf 7969903275824812474438) (lf 614411)) (node (lf 1400875) (lf 981877083783626780) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 136347495497786) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3482023) (lf 6051252709085342334988) (lf 3482023) (lf 3482023))) (node (node (lf 3422740499) (lf 9328967738) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 1144046255204073500) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007576) (lf 1008918473562914892) (lf 136354476007576) (lf 136354476007576)) (node (lf 3359035) (lf 6272631656766815633428) (lf 3359035) (lf 3359035))) (node (node (lf 119307817394325) (lf 1117015861950873696) (lf 119307817394325) (lf 119307817394325)) (node (lf 6644392003) (lf 8634085125178692206632) (lf 6644392003) (lf 6644392003)) (node (lf 1974441) (lf 936830094608564244) (lf 1974441) (lf 1974441)) (node (lf 3309923) (lf 8781532967083465801750) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335443) (lf 83572212678680) (lf 7969876236634862157862) (lf 1335443)) (node (lf 8338730055520019054755) (lf 918817891968040984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 100062403821622) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7453367386077380771848) (lf 1859763) (lf 1859763))) (node (node (lf 112159850864778) (lf 116557561364524) (lf 112159850864778) (lf 112159850864778)) (node (lf 59926403964965) (lf 100059450884124) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531270608053633044) (lf 1144037459110920250) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 7010528436916257636364) (lf 3227925) (lf 3227925))) (node (node (lf 1946361877) (lf 6845693963) (lf 1946361877) (lf 1946361877)) (node (lf 135802505322647) (lf 7527091329569755938856) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338127) (lf 8855446078252865290324) (lf 6510338127) (lf 6510338127)) (node (lf 3227975) (lf 7969786154746709934100) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897477251082) (lf 1117021358502264843) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734143692805) (lf 918834384642424876) (lf 46734143692805) (lf 46734143692805)) (node (lf 130857656139978) (lf 6272523563778688778248) (lf 130857656139978) (lf 130857656139978)) (node (lf 3408241) (lf 7305631313796454940698) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221568645) (lf 3892543499) (lf 7969885246033140170794) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 8855355973274968883224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 8634031089679745056822) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 1071931485487611912) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433735) (lf 100064886849590) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 112155286896668) (lf 4228243495) (lf 4228243495)) (node (lf 7986733127) (lf 1008922871206674504) (lf 7986733127) (lf 7986733127)) (node (lf 3211553) (lf 7969930265536739541004) (lf 3211553) (lf 3211553))) (node (node (lf 2080579607) (lf 1117004867103031372) (lf 2080579607) (lf 2080579607)) (node (lf 34638576050203) (lf 1116985074618155048) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 9371954915616207143002) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457357) (lf 972858889681436692) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 83566776254488) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 123151745351724) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856897071) (lf 7305577260705321746440) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506553) (lf 747685505382268960) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 136348770959388) (lf 7969876249829001691198) (lf 1122313)) (node (lf 2751782921) (lf 1053925882802782232) (lf 2751782921) (lf 2751782921)) (node (lf 53331750363153) (lf 1080963973644075062) (lf 53331750363153) (lf 53331750363153)) (node (lf 14093884496544902398014) (lf 5682272791614206427148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436219409) (lf 1080963973643681803) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 119853613269020) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973286937) (lf 139646433280072) (lf 5973286937) (lf 5973286937)) (node (lf 3457325) (lf 6051225691885624573972) (lf 3457325) (lf 3457325))) (node (node (lf 1677910025) (lf 119853613269003) (lf 1677910025) (lf 1677910025)) (node (lf 12819292319) (lf 9150503887250951602216) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 9372026976508780085344) (lf 15772442819) (lf 15772442819)) (node (lf 3490135) (lf 747680007824130070) (lf 3490135) (lf 3490135))) (node (node (lf 1318945) (lf 7822176175558769311768) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095304) (lf 1080980466318344236) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1144046262788374734) (lf 7305604282303086018568) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3506559) (lf 747687704405524516) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 83571943997464) (lf 765703202426667046) (lf 548899)) (node (lf 2617548835) (lf 819738698957897752) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 100060390441014) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 6494019600652427411464) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 1080956278606266408) (lf 936857580453101638) (lf 1663115)) (node (lf 58827831877675) (lf 1080956277062172700) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1080976068271767610) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7305631306099873546252) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 136348502523962) (lf 10403094675) (lf 10403094675)) (node (lf 303125) (lf 92363808931880) (lf 303125) (lf 303125)) (node (lf 12765696389844703002698) (lf 9371954907919625748556) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3506491) (lf 738671709057744916) (lf 3506491) (lf 3506491))) (node (node (lf 972865490711134356) (lf 1144037459110920203) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 1053934678895804456) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 936836691678330912) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 8781541974282720559126) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 1116976279532273688) (lf 7969885243834116915238) (lf 1089541)) (node (lf 3020201989) (lf 1053925882802421784) (lf 3020201989) (lf 3020201989)) (node (lf 112713499443340) (lf 1144014369366540342) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523817079) (lf 8781532959386884407304) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 6845464587) (lf 647185) (lf 647185)) (node (lf 11068532859376786292772) (lf 981884780365135900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 1080992560946430010) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 7305703363693911605260) (lf 3277079) (lf 3277079))) (node (node (lf 5704491029) (lf 131948912115723) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974220161174) (lf 819747498003709992) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523604059) (lf 1080980466318491732) (lf 8523604059) (lf 8523604059)) (node (lf 3408201) (lf 7305793440084505690132) (lf 3408201) (lf 3408201))) (node (node (lf 119857170497674) (lf 1117024657037197319) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295802051) (lf 100062403674156) (lf 14295802051) (lf 14295802051)) (node (lf 1071985919098699946) (lf 7453115184498247565320) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506545) (lf 6272640667264605274138) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074183301) (lf 9328721948) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 100617059377319) (lf 8634031073187070640152) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 8265123229802647207990) (lf 13893198023) (lf 13893198023)) (node (lf 16712130777) (lf 6051198665889813790732) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695919) (lf 981884783385329718) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 139646433034268) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856315781142) (lf 1144030862041055304) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3162407) (lf 5682272796012252938260) (lf 3162407) (lf 3162407))) (node (node (lf 100615582834835) (lf 1008922873824018516) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957843482) (lf 981877083783888936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101264032) (lf 9150639022727563657306) (lf 15101264032) (lf 15101264032)) (node (lf 3244369) (lf 693636812295585814) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 981868287690506264) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 136347495497772) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324303) (lf 5682272789415183171592) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375485) (lf 7305766425083811184672) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605864921497911300) (lf 819747500218302504) (lf 7969930293024530235454) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 8855491081263790243864) (lf 3288670217) (lf 3288670217)) (node (lf 101553901350691461298487312) (lf 9150639002936354357302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204243271870) (lf 6493929530858903093260) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14026940557) (lf 1116992772475125814) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 1053965465221333020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865737) (lf 1117024657037197384) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244337) (lf 7231817312605183361044) (lf 3244337) (lf 3244337))) (node (node (lf 2214797333) (lf 1117012563415990362) (lf 2214797333) (lf 2214797333)) (node (lf 140200551833759) (lf 954855486825070632) (lf 140200551833759) (lf 140200551833759)) (node (lf 15235326117) (lf 1117024657037197414) (lf 15235326117) (lf 15235326117)) (node (lf 3473755) (lf 7305676347593705472022) (lf 3473755) (lf 3473755))) (node (node (lf 53328528777233) (lf 8633832914803465977880) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979623499) (lf 1080983764853276716) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712696787118) (lf 7674566185375712411656) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 123154362793995) (lf 7674638258362913259556) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1204357) (lf 954846689523597323) (lf 7969786164642314584102) (lf 1204357)) (node (lf 11476967587) (lf 8043600154838469885976) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 100062403706934) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7674638242969750470664) (lf 811091) (lf 811091))) (node (node (lf 42334217707533) (lf 1116985074618007563) (lf 1071965570348073030) (lf 42334217707533)) (node (lf 95668988559498) (lf 4832198684) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7674584201973245181964) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 139646432919563) (lf 12013723795) (lf 12013723795)) (node (lf 4228309015) (lf 1008898681950535720) (lf 4228309015) (lf 4228309015)) (node (lf 14698561738) (lf 9150639015030982262860) (lf 14698561738) (lf 14698561738)) (node (lf 3277119) (lf 7969741118750436147220) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 131948912361483) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8855491090059883266088) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 972886379418288198) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 8781587010278994346006) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 1143997877564981272) (lf 936839988267057190) (lf 4630585349)) (node (lf 1368103) (lf 918817891968155672) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 918834386387435574) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 891787499318853640) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 136347495268359) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1116992771199516700) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 1144046255204073530) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293467) (lf 7674728317161321299980) (lf 3293467) (lf 3293467))) (node (node (lf 117108257235077) (lf 136348770959432) (lf 117108257235077) (lf 117108257235077)) (node (lf 450585) (lf 9371765736944066543656) (lf 450585) (lf 450585)) (node (lf 105785658228184424664121374) (lf 9150639019429028773972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162443) (lf 7453376399873705295892) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 1144046255204073483) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 1144014369366392876) (lf 14295801989) (lf 14295801989)) (node (lf 7584194637) (lf 5682263782215928414216) (lf 7584194637) (lf 7584194637)) (node (lf 3473779) (lf 765696605356900378) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 119856096296988) (lf 7674737344151785357360) (lf 73735)) (node (lf 819750800968704134) (lf 8265123213309972791320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1712209) (lf 9150566945342316298294) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 7010429357724455305228) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 981901273039798300) (lf 12819226795) (lf 12819226795)) (node (lf 6510288981) (lf 1144034160575987784) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 6272568606372032331796) (lf 3309863) (lf 3309863))) (node (node (lf 819738705199775878) (lf 1080980467862077524) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823216705591) (lf 1080956277062434856) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 9372063002007264231514) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 7969714098252183502870) (lf 3424597) (lf 3424597))) (node (node (lf 6375858207) (lf 1080947480969052184) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1008918473160097836) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 7010438362724686807048) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473789) (lf 7453376406470775062560) (lf 3473789) (lf 3473789)))) (node (node (node (lf 684626317392527492) (lf 92368305455144) (lf 891820484667686980) (lf 684626317392527492)) (node (lf 97318121824393) (lf 9372026936926361485336) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353743) (lf 9372062982216054931510) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162371) (lf 675616916227932172) (lf 3162371) (lf 3162371))) (node (node (lf 11879587985) (lf 9328721978) (lf 11879587985) (lf 11879587985)) (node (lf 16174686377) (lf 128649974824988) (lf 16174686377) (lf 16174686377)) (node (lf 66526426767385) (lf 8634031101774372962380) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424565) (lf 8781343814799604269076) (lf 3424565) (lf 3424565))) (node (node (lf 48930482233353) (lf 1144034161180262490) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819243169) (lf 9371900844932887904296) (lf 12819243169) (lf 12819243169)) (node (lf 56631493189671) (lf 9372026982006338224234) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 8781442895090918227990) (lf 3277151) (lf 3277151))) (node (node (lf 10625756950164884652048) (lf 819738698689380376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 120410416455883) (lf 1080987063388209196) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171728) (lf 6493992579054663139336) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 83572212072472) (lf 7305793448880598712356) (lf 83572212072472) (lf 83572212072472))))) (node (node (node (node (lf 1335431) (lf 1008889888475185176) (lf 855775194974240806) (lf 1335431)) (node (lf 12013854883) (lf 8855256894083166552088) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 918834384642572342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 7305766411889671651336) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 100064886702124) (lf 1071971067906211920) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 123151745122332) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1117012562409111610) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7231871351402665394188) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 119856096297032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1116985074618040360) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 8265123246295321624660) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178821) (lf 7969759133148945661972) (lf 3178821) (lf 3178821))) (node (node (lf 50031738740763) (lf 136348770959462) (lf 50031738740763) (lf 50031738740763)) (node (lf 42336097181763) (lf 9372026945722454507560) (lf 42336097181763) (lf 42336097181763)) (node (lf 109412288167125515646877738) (lf 5460866824533992112136) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 6051252716781923729434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 9328492572) (lf 7305793452179133595690) (lf 4630683653)) (node (lf 56628540203047) (lf 1053925882802536472) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 9371864823832450269238) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 936823495592640520) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 100064618299446) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 119852807700508) (lf 7449485359) (lf 7449485359)) (node (lf 6376071191) (lf 1053954470104891464) (lf 6376071191) (lf 6376071191)) (node (lf 3473693) (lf 7969885229540465754124) (lf 3473693) (lf 3473693))) (node (node (lf 954846693886673028) (lf 112157031759883) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991273) (lf 1008898681950650408) (lf 991273) (lf 991273)) (node (lf 53332689952801) (lf 9372062998708729348180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342667) (lf 8781541973183208931348) (lf 3342667) (lf 3342667))) (node (node (lf 1279038238836817932) (lf 1144050654123114616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912811079) (lf 131948912001068) (lf 6912811079) (lf 6912811079)) (node (lf 62129856929895) (lf 6272559592575707807752) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408249) (lf 972862188216320026) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 128652189450268) (lf 972874282844225584) (lf 1122439)) (node (lf 2751782949) (lf 9371927857734559154200) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395977) (lf 8855446061760190873654) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 7674512144379207122956) (lf 2089087) (lf 2089087))) (node (node (lf 3288473609) (lf 1053942375476805643) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1080980466318344220) (lf 16040583343) (lf 16040583343)) (node (lf 6510288969) (lf 1144037459110920264) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 7453160227091591118868) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768341) (lf 1144030862645379156) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070832476190) (lf 8043699242826365239336) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13060772241828601151522) (lf 8855491120846208843872) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3359063) (lf 7305649325995941199894) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 6715371531134182948888) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 1117004865827602476) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735759) (lf 7969669054559328321544) (lf 140203907735759) (lf 140203907735759)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 981877087072370728) (lf 972885277960503364) (lf 1138699)) (node (lf 11879653541) (lf 92362869375004) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353681) (lf 123151745351738) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260675) (lf 7010456379322219577356) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 119856096297018) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1080992560946429980) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 8265123241897275113548) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211577) (lf 7231844334202947633172) (lf 3211577) (lf 3211577))) (node (node (lf 88520954929289) (lf 1053965465221333003) (lf 88520954929289) (lf 88520954929289)) (node (lf 4765294659) (lf 8855419032465845207080) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 972852294557827080) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440993) (lf 7305793441184017317910) (lf 3440993) (lf 3440993))) (node (node (lf 123705863954585) (lf 954846689523761176) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314784459) (lf 131948912361516) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792527724592) (lf 738665111987978248) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 83571943768088) (lf 7969885242734605287460) (lf 83571943768088) (lf 83571943768088)))))))
set_option maxRecDepth 524288 in
private def p34753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461606f9184a3ef03ac051c089014547d603081db02fe054a8f9c2bd01c60baa36dc6db052547c618a9144878f007401483c6a37b09948de51c18bb219ca38cc7790e3146f606f91c0a28b0b1c02d81cf237a1b4c8a246d786321b5a369c6d30f761c5239fc71b0e7d47be226842ca3db04040af814a80f3017c03c427d808a09f236ec6dd0529430e04690c28d3f0aa406c914281671a7c05951eb81f6112c06851e9850601e28f3c4c709864312392c7250d151a1602b80870d0a47228e6c0572399479603183caa35346a40fc51e3870a47128b4d169016547861609144a3bf03ec8ed51dd9a960efc66b47398f9a1ce28edc08d059a0342204c08f081147660ce87f6a3af03b48e9440d811e10328eacb91172e17345cf51d380c60b3c06851d186361b5a8e7c5bf19d9473613282ef21da45128e4c43500ae0e148e451cb80ae47261eb83c28d3b1a7405951c78e9611b28a7d14f01651a7634e868d00dd1a8e35180b2a38b16541fa50d98a7e436233ec0570cf9470e14f82ea8d331a640595149a292090a8e0c1670dad1ece3e987b30c3946fe02b8261006a01aa8dec34706b946ee34686eea373058c06e826505761b5a8aac53f08e11b5e02b91730ef21b5c120800d000a45528b9c0570d221ac48b95169a2d2091a8dbc66106c11c5e3cf8716a36b181c17e5159816645640fc469b802202cc34d867a8dc31de437046b7839e020c35b47238f761c8a395c71b0e551ade1ae81a30e321de435b51b3809646c610b8234a1b302cc23890d90d3146be027821504690a461a38290a35b12442908510a357021414847098fa61c228d4d16f0d91469e26a854ea34b017c02180f300f145e604480ed22f1468e10385548d071a0c3a84adda346049c0958adca347293c09789d4a34319743df87d30fa11a26344875aa33f1f843b5c7d30ed51f063e187c08d431a8405950eb8ece1e143f347558fa61d5236dc6db21d60baa333c6390a52199a8cec1e106e1466e1a08a1ca3330c141ab834ca32f03ac89e47dd8fbe1f74892519582fe01ea8c9c52f17e1464622680d0a31f010c03d46dd81661a6c36e518d8f961b6a878c04521e1462e1098579049146263dd86d28d1b1eec346518580b609948c247078fbe1c1a8c3c0cd06e14616019806a8d2f1f3434b50c58c3a197486287b0a30745fc3335181a24a45fe32e90c50fb945e602580a2a2db1f3436e5169a2da1b4a367c05b22f11a16395868381661a1435146798d9e1b5c33c86830d161ca48b447278d3a02ca33ec0b30d321a7433c867d0d161c9c8b4d16900dd45f63dd8726a2f71b5c3bc8728a2f3084c121517782ce458a873c04321cd45d6082916a8d5b016406f826f02ce02cc34c869d0cf219f434586ad22e701ac001814aa1b7011486d46ed85d61a5c3e686eca2e3023c22480d0a2d745ac059516f8f761ab28b6c7bb0d3945ae34f90e502951bc634186f0a2d3001c1e1513d811244f28b3c6fd0d531f2c354516580b200d406e816322c701ac89fc0b3227e1a2a35ac79f0d6945468a886cea2c307340a5407780be01da8afc7cb0d9d01d602f80748d671f3435947258f961c9234dc7cd0d35457636281f2a29f453c35041f183e2456e0599159a27e1b120d6c08b0359455e08681528d5f1abc3cf86d4a2ab052c03591538d5245463e5868a8d4b1b1c3e686a4a28f02348a3514f8482453634186d6a2971f843c9c7d30f25452636b80b30d061a828a3c2d7053545161098240a2870bac8a0c0b30dd644fe3e58698a27b0124051513b817202ec1b8407b80be01ea89cc06305b6085412947ab8bf21a1e34387aaa26f18bc33290b9a172193289ac01b005608d2899c04721a144c622b84288363022c0d8512f89e6119487e421f843e088431546898d121f1a896c073032544ae0f68544a25318c43265127833a06ea892c62f22311bd63e986f4a23718f41df84cc8a8f19742a3911b0fa1448e3228650a243086c016511f8a8a12343bf8757094544762a1875522371f4c3be51198ca6199a3dac7b50c39445e23e8608a22b1af43abc7c30ead444e321866ea2231dc43c2870ea21f1d4c3b4c7df0ed14436266910b8ea61d7e3ef875e8def1f0c37b510985f60bcc068510785ae0a5a882c2d50531440e1d88428a2030ffc21450ff8ca6198c2fb87dd0fbe1e9287ec64d21f7150c244c7c10f861dfa240c481017a122287cc4d921ef123425050f5802e00a41dc50f3842e0a5a878c05f050201ea877c111027143b636790eb8f961baa389c7cb0e2543a605e80cd0415439e02f80f1030a01da872c79f0d5d086e10c821b0c550f16032844f07890f3603283cca1c73d1c77184c11e79438621a846ea1bf03c402f818b00ed1dd63e58774a1bb190c328427d80be03cc13e8078a1b7017c1408078a1b31f2c3a550d785a617b2865c08f0716432a86ac44b21a701941c483c6a1a3017c07a8078a19f017c86450cd80be03d403b50cb8846112420250c988960f12863c50f0cba1da4862c7df0f9d430e16c829aa183087414b50bf855e42f632e86e70f5a1f5a85dc65707de144a85cc7bd216f1f7c3ee50b589fe1942859c4e109b6349a858c495092e00b2857c21d05aa0962856c6570a42124428750ab89be117c85150a98b6e1062853c4e109ca3092852c46108ca3432851c3bf07c5) (ReplayFast.packedGroup 6 0x185c20d893f25464a4a20dd2b10f7e1cdc043808124ee106a948c08701024a4425c839d0762249c49f845f08354ae624992b7876212e295ac5290cc54ace17b837aa563236c4d1862f124e139432652afa17a0aca956c7b70f22167a955c62f0c994aa61d88572a54f128c94dc75b0fa149e62e0859c920b04840418085120a4a6c93c86b8a54b15842d352a387fe145a950c6c10fa14a7e3be8542a537020c040929aa523020c043848b09264a42949c9932526167a94ec6c3037d4a6e0df885ca533118c94bc5b70839494e2b29252a52b124c28b52938b6a22ba948c51312cd4a3e0f081aaa51b1784068528b86ea1542944c5bb115d4a1e09781bea50b146c31086712507078492652818f221eda93ec11b0355236e457927d11b616d42dc8993132e1764336527f85ae432293ec083010a241493dc6590f7249e6181870706a146868d0864ca4ef117c493527586060d42938c087010249c2939c7c10f2949c6231841c91b7190c4ce86470672236a937c48f0a25467616b919c8d7f1d1c35f526d810e110434c526b802e08d2934c57f24cf1e3c3c35265809a02921b1c34706c5498e204840d071610c2930d24d1e9d3ac607080d501be3ac2392c3c30e4a01ba82cc03707a60f0c392806ca0a7414c82c83df209d414e1e983d920a5497e02080a4a4bb0b4c302844d0bd5496e08a91f4a4b3077c08a81aaa4af09fc8da5255862e052a923c0f3008e491a929c56300594946087924f83b206aa926c1ab035a047428b51f985fa033c242514f8106016c16381cf229d15a62b491f8a133426421c84432109426684c84372111492e1ca83930c551b7604282c3068e1b72924c26723c1491e1418078a48b46241205243841e46fc8a88240a483114c1e6523f8042056a91ec0ed227948ee03081e301a111c6349875108e148e62f1866ca46f0c640a5515d8d52457291ac01500f148ce2ec85aaa4630b4c30182fca45f0c548f0522d819e120a915c0f300ed48a62ed80d0a44f04340ad51fd83c601848fe5225804a0f32911c3c702a907ce0f9809f0d2e1b1a910c04500f1487e0f18154a43b005c03b521ba4260d2a90cc327063e18aa90bc31922c14856181834a8cff439433f52138e0e1ee2907d20f0d21471e34c91c6a4230b7c2f6520f8de20bba906c5610b59482e189815aa4131a34037520788a6434a902c7670c3947b60748078a3d71a34038438f810a0a7c1c746db82e201aa1c7c2110db50e361c7838d0c5547a6035915322c1478e8bf8662a39b1f448e5c7830a85471607c8482a37304340aa51998e921f428c5c04500ed460e1318240a30346248f0517b82c645828b4c0ef01450cce02591f686570cac3118332a2cb45ec1e146db85721b6a34fc0810d3d452602d9148a2ab016c8b451378ca6460a854c04300ed1a1621e86848fbf0aec8e6467980ba19e23edc1c722c90a4604282908fb310e48aa47d7857a0bba3eac08723891f4e04391e28f9f01748c547cd8ca646023e5c1c723d91f0e03291e88f7701948f547b5838e46e23d6c43723951e8e32c91988f43194c89b406f80ae01ba035c05700d501b602b806c80e3015c038459d8caa16722cfc6550b3d166e32a859a8b3319542cc450f8cae143a0d1c0830345090602d8240814302040504293810a0a4a0d2c083034906a604181a8878701741e1409d810202721f9c08707e5069e04181a6848b016c122424980b60922121c05b0485091e02d8246829701640a543f1810e0fc204fc081013d1e5e23190a8852b021414a43f5810e0fd2331c6530cc50d2e32c834a8a27195c28945118cae14421a9c65906a50d4632c8350869f19641a7434d8cb20d32332c6530cc919a632986688f1b1f0c3da47858f861e323b1c7c30ec51cc63e187308e871f4c3e747378fa61d0a35dc7d30d751c063dd87008d4f1eec35346998f961a6233bc7cb0ced1c763e587368e231c7438846fb8e3a1bea374c71d0dd11b0e38e86c28f071e143c147718f0a1dc23b3c7850ecd1d6e3c2875a8e931e143a447358f0a1cd2360c7850d811e463d687968f1f1eb43c747478f5a1d1a399c7ad0e651a063ef86808f131f7c3c847798fbe1e2238dc71b0f451d4638d87508abf1de42af479f8ef21e82382c7790e091dde3cf87768e071e7c38146cb8f3e1b2a33dc7cd0cf51c863e687208cbb1f6c32e47d18fb219723e7c7d10cb91ee63e7865c8f6f1f5c32e47b18faa197230ec7b90c391e1e3db861c8d031ec430e455f8f0e157a008c681002119fe33f80108cf719ec00846778cee00428f2c347039e0b0c1ae51e180b647828b0c10500b245828d6c44b23c9441e32b91ac8ccf194c3335105811a4412879c08d220d43be02790eea193023487950c180ca4322202c08f080902a604480a884a3018c1284407811e101a205c08f08150966031825884ab018c12a425380c6094a12bc06304ad0a5e04682968533023414c429b811a0a6a1e5c08d21810a76046829c82a701840a9415980c205620adc06102b501f602f807c814b022405240a78112029a0abc06102ad055603081548357022c0d541af811606ba1e4c06507910f1603283ca87230e441e2520381ea436a900c04721bd42be03190aea3ff01040748076a3fb0b7c8c851fb8ac60e6a8abc1db00c205f48ab51f98ace00b2373c7ad0dcd)) (q (ReplayFast.packedGroup 6 0x25ac42b88cd137e0a3c18286590eb21d4c3c887070d0225e41a5862d266139a690689a892f316f414785b510ae166a4b5c08f011212841ce842e9247023c045848b091e14744b948cd860a0d5c7454271a60e024c45d8807247e09c242bc559133d09c64a3895d1316030c06080b50112009400a808d004624dc1dc848308be0e8c42b90411d6e094415082a520a209c47fc485788be0e8c81283191f05214e045808926764c5418c932b1d9d1fb623085f68133026473a84111ce1026620984151f05024e403923f018202fc011808b264a024c321825906e2026445687ed06ae4a040ce886a8fdb3dec18c901e813302644b2852912f10266290852f1321024e06180bf264a201c91f80b5004a0054045865111e6214c27e83cd00ee082c46688230292248c049885b0a42215a049c1d1011e022403f808d033a066c45487ed12ca149c0f68f511cd23d547a98289051a024c04c83850d35248e7a581751b9d208e40e85211045233604588ad113e476440e489f82923d640ba8de090a723cc9928807247e022c44f885312a22534290819d115b3d3c18c8fb2913f48fc4039325115a23cc32884d5091a248c4b588cd113d25ae32c85210a52247c4bc866d0b7a16144b585b9134b1194989493d8c02121a491c641060a48fc06080bf016a0224046808b124624f418c8fb3201e0c5c14782a1054a407c77e90191fce0dc44d2827f05f924f62468659016a023c046808b099e3d3c7b88761051e0a8415287b31dfa3dd47b085570b5e09fc91849239cee0c6475248f38182008c12c48ad860a022c456883f114e22a40ce848f0a4214447a7831726161dca468c4632399233606180b5011e02242c29304913f248c32c8fa3127a21161d192f8900f227c40388d711e6234498b88cd0cb24c243e8875b09ae1234251812f10891c16382801091e723cc4224fb7a5961512479c19d11ae227c9848659266d201e98388ef247e030c05f808f004a022c422932f033a201c27c86510c860f34479852f24c23efc2608fb8900f2334422819d113e02d4010801501163edc321865109fe201c09d8077025236dc0b38ece9f6f23cc0ce808d011614bc7db828f267a2382997c08f0116146c46853078cb24cbc19c9309108a4c1c466863309b646829a0c7bf0c994c1e98b88d1033a4c24047808d0606484c1479306a67f42dc332533d811e0234906533b9cce0c6473d461d8c3a1d6c2504fa38b763e8a99cc19d220d4cde3dc8769220d4cd630f85aca66716f4998c3550cdd4cbe19c889ea63f4c7c0d981b71cd14cb677c81b51c9d4a7694e865ca65706e47a55329851e484a993c08f011211e42165325811e022c28d4efd9dfa217a7d1c08f011a16d47d1532387de143a990c48f09454c5e047808b262d4c7e7678e49036a3b4298ec48d09ba128a98dc6410292137409484cf2216128a98cc6fb0eb94c5e249851ca62b02240458fa11dd206e473d53138f6e1a1c2fb52138cb2484c1a853118b6a0a3c1a8859b261f1e4438647ab8f561eda97ac7910b354a064bc835711a148ce940859aa43745fc3324fa3a41a250277ec19d12d12696047808d246522d645a89a50b7222ca45ac5b10b6a22d2745c659243539fe73f92f51dfa06dc7454e7f9cfe3e8a986c5b70fa14c2e388834ca613023c04685b5260f48344705305890e10b2981c5230a214c0634484a2a5ff0b8c2fd52fd811e022421652fb8d0e1eda97cd29b09414bde2ec8608a47f02fc91f4e7f9dda06e473f52f5836606d472b4e91836e3a42979c2d5043a094a978d15302954bbe167821504e2094a30bc60d0c2e1332976c6530b6a17343a187e125c1486e2da828f24354bae11182250c554ba604282b90d414b9e10a827504a54b96043843f0d314b8e16381d70e4d4b8631b8664a5bf077406852dd8a32432a96dc45307894b66303844b09094b5e16690c8a5ab171467747dd8fba1ef2969c41308223962968c6870f8905a673081691c91467e8cf8510a59f114c33652cd81f203ac72f4f1985760afc78c4f858a1a0fc20d1c3e107ba3e12082c1cd020a068a965c7830fa14b262ca85d4a58f023416b80d0a58b04040828e4aa5870ae4108829f05254b0606780bd257f094c00c8078a57b17cc17752bb83be04540ad46bf8136108435f81be814b03b405252b1890a1542949c1e70a893d9618b8f64a523123426b84a2a4ef123493b52898a8a49e63c187e6a4ef135c33384a30eae1f8a4d1c4ff0a9d050e08781aa827b050c00b813c933b170433249978d761df24c9c493096525f616c90c892cf12cc457c6210ca106f60de88ae927f1edc34385fe91b703bc0524889809a109c1c583b8837b236c4d181bd133a194c0408085127e1edc37382b10b0a16244cb82e7111124fe0de899d0b7216144cb49058a46151242ec4930969106e2d89278837b4ac43df841b12fa241449f86bb11b6268c329808301021d0c457885d0b7206f44cb81e712a711e42a84927892612e2482d2b10f7e236c4d1865325121d0a20dd2b10f7e1dac39b89052522254c20d8967127e0e8c493496788360e7404392b10f7e1dac04189050e6e4a444a9926f12ce236c4d186530e8622bc2dc85b5132e264c2b0910107fe18042d3441b810e4ac43df876b0106241439b929112a649bc4b384ed0f261d5404284a10916) (q (ReplayFast.packedGroup 6 0x447a425c92d1d6e221c6e9884b1d6e019403183d707ba408c2b8830f1fc1374e01980e10c96099c035868f0e060d0c1898f54910f221c425c91d025e212a443c92d1d6e221c492c5851249221e030805f031a402c75b806300c2017c4438ea31c063d546e948878192031c032806300be38dc7068e2d0b1216142b885ed1bfe391c12f8579110d380e751806300be404c18c831706ea380a809c841025e2322805ceb700ca017c1e78e36925b0074009815d125a04fc7b8cf711ef7018402f8f7a925b01844478063125a0cac1aa8ea309aa3adc80589211272199c3f387832256212a805cf9d00c2017c1eb83cf1bc238b40b084b11b9924b64478eb700ca01848059013125a0f5c1ee817102ce3b742588f7ea027404c80a88c4a027057475b901308ca4054472858b1db540560a4806100be3782809c06500c2017c46a81491bb6403e1df897aa01b1194472500b911e05742814f558b123d5443a88809f5f162476d4f9d80ca018402f8e3702ce3e32496c3371189249640f84651051223e4928eb700ca018c030805f1c863e6481c909306320f5c89188c490eb161443a8465111d24967d789251102137c43a49259d6e194406480c70c86162c2f68fa31f3a0f8449689250b8a24e27d7c06500c601847d7903109823d9a7d7c2671f453d562c28f551f5e1194472823d132940261bf90589ff33f8413590109f6b09741308e189f5f235411e897a9f470194030805f1c8637842608e369f3b019403090a1212e13047ce4dd182d637427bdced11ef605bc7bec1651b693dee0308ed100be3dd66e881611b713b460ba817102ce3b427b8c0c5016e082a7b6c37106f53ade75b8f6d0b0a032406380b700ca018c24385ed206e423c2bc909e9edb032405b806300be16142438e3f206e099c77e4f6180ca018c0308f8d063240c27acd11910a3472c3f347f390a21fca7aac8c5047a249276dcedb066e0cd43fc4edb90060cf44374eb78c8619b43388eb7127a3b6a7a8c0631ea209bc1368fde9ea3018c02f8e0104d237ca76dc3691db53d3e31e920522353d36246911b0a861d7c3bd4f4b866a21d277ec589110d3b6e4628efd1db6019402f8e3304ce16244374efd918a0194031902d1db70efc46c4eb780c60184336893d206e0c647ca493d819202dc49e4ea380c601841b4832a9cef0a0c03e4e7180320942734c2bb22911b5e0b386d69bab19e412149b5830605524d6c20f12f30b241214973896604fa3a7d2090e9d1cee023807a8e471c8c39d4969871610120f8c1c903e12536323866e928314340d4491980b20754350490d83a604040b09254920f0e64315417d82fa0552124c2c1049123ee1db804f0ae522ce10488b291e711442d08399080d23360cb83e90a351dbe3c8876e9187498c21648bd833a4c42459c47b0aa11fce3f9812f10292146093812b10a122c6030815500420342456c06304a6008c06848a98c8e0da433848a78926152c28c925110b9228e0ee92c6913f1584906897d0b4d21ae1ff842e90bf16ec04d88538f6e1d1c2104849a3321e5a41fc5bf0ab21662409c17502f61522403c04d0151200617185f884e313f43284093812609c44898339118509c604988c311e620041388585120e228c06180c1016a023c046890d100e21cc17e82e7047a404c9069009121217ac2ca901a900f243448180c3016a022404688f7090e119418c900d1d460a84152901504fe3f8a138c8f30126230c91f80c3018202fc40386510c8625e44838371123224242f785cd04e1201e04988011206230c91f80bf016a0054403931709fa23fc406820b00ee148444f48078126212446188f3114648fc010801511f60504044808d100e04bc76a8e491dae0c541508edb06ee3b62403c08901164c7c4294801918648fc0478021002a022c424880109f213fc47d813b101a1234094814926363b3c76f850d0a3623fa400c8f3118648fc06180c1017e008400a86510c42190c4bc89070bde0dc448c89090b9a09c40a4880d040e063c1bd8193248e12cc0a042719efa0c547b44093a47e201c049827111e6204c400865112f2217c4594801907e023c0108015011613e427f813b114e2004246812902924c6c7678edf0a1a146c454485f8b1e48fc06180c1017e190c45885ef06e222f42e683571efa0c64810481391e648fc06080bf011a204c99e885f051e22b4328864306e221ac1ab88cc915b02d40108015011a13e427f813b0fee01dc0a48ed702e23752409c8f3247e030405f808b129a067440986510c8625e41b888ad12820a3c29789ac928302340458faf062a3ed2409c08b01124cec04d8021002a023427c84ff0276214c2a5933d25fa2504409828f02923d324a6c973129a0a3c99e896892f3023c046933492d3023c045851b12d125ce9928355250225ae3218670929b23cc182923f018202fc046834b0e161d5c46683710c864c9432884f909fe253440e892382524c72466d00b06323db2138c093100e4c1c45d8867119a09c445d9327136a16e44338305033a4cf499489a8919b023c0468947013623341478e68919b0224046808b1cfa0674138d32512e5024e9838093100e0c14138808f011a39a445d85b5051e4c5c4b99213033a219a42bc63f0ab24312138d307012609c44c5880712ba248c45d808f011a24dc275920d1352) (ReplayFast.packedGroup 6 0x150a9f7c4d523414fb606681b0a7d71e142be53e9867230d29f3d19708614f9626a84b4a7c7124c029804f0971452e2e693ad22964b829acd35905314f861cc840aa1f743ec95553dfa75a452c9ec5397a72e19329acc56526b14f760908310a7a711249e953db8fa243143ad830d09454f662e686370cc54f5e24792f8a7ab0ce45d553d388f210229e8c33f16414f3e2648e62a79b191419653cb8c4219c29e4c7c50f1e15f29e3c3010c7e1a029b2c5590b9a4d723b3c7830ece1d6c31c848d0a524d929dfd3bf0fa14f1609589c8a7871bdc3ab861b8c360c429e0c6c10f314efe3ad931ca77b0bdc30453bb88f215329dcc6430cd94ede19c8c4ca76b115c2de8608a767012c05453b1840e153a9d7c48d0945241e1cb8906873300ac00d8398a75b15642e68598883f026c20f53ab88a203429d4c6210a310e661cc838b0ae6161c11a53a7877215ca9d2c4490aa14e8e22b854c9e0b4d8c2034ef79dee3c140da8e64a6c711249b153a18892101a94dd29b09514e7e09792a6a73b1234953539b8a523eda9ccc423089212cc24a849308194e5e3df876b21594e562248486a72702f4206539188921532939c83f24e644a29c7c339067e29f29c6c339067e2cca9c5c339067e2cc29c4c52f0a1d4e1e206844908614e160f6901aa65f023c0168139265d12262a284890c9944468888350a53f1dac94f5383804e06c29c0c33f16ed4dfe1cc840ca6fb0ce4624537b867e2e6a9bcc5c50f414dde11485728c37186c251537588624dce07c8486a6e3119480d4d358c6e17143314d2d9a6a1714696536f8b821734671536d858e1b5a9b5c5c10b9a35629b4c5c10b9a34ba9b3c12f0256276a9b2c4a1099a0f3c2a1510f891e49bc88784a0a6c711443045305a60a064a9b0c341067e27ba9afc5bf1a654d761df857c8f2b1e343ca859ea6b714a42a25359842e15ca9abc12f25214d563ad87c7255533866708ce8a6a705142675351825e0efc79d534f89b233aa9a6cb05025e34ea9a5c54d0aa2081c28253498b8a4b8299ac4e126694ab632a92aca68f194c3a187bf25554d1619c8341067e277a9a1c1e706f54cee294912ea66f043c0a0529d825e4a7299ac5c50a5242e236ec1cf0db9457606e915c83e7035c0f948758b1221d275bc6371d6d1b5e13386d6a663039c95e52e380b64b8a35fc5bb0d7d0d8e1618362a37b0aec8de52d981ea42a2342c0e10d091f7e06f87dea017040c80540a1807602824a0c1d1128149c607d92d8a4af03ec92b525583a64952902c5b724e10a4616182908fb303943ec47d781c61f5a3eac4410fa91f4e21e87d28f9f0b143e743f1886a0fc28f6c18b240905f60ed817c907f16c441f47cb80b21f2a3e1c0f30f85010602091ec87970b541e5532f871612e2874c18121d14cae2bc8dd4a653020c0429274a63f19643db50bda17a0ac298ec12b26394c6e31c8662a62b0da44a653118f4e17e2985c2cf04ad4c2610a82548db70cac47540338632059c133810100661b6c0a580b10156091c8a8806a8db700cc13386b121ca45343478247015a1b6a79acf350c994c1e3148330a60b05649138194a5fb03bc05351f3853e47ca974c45105b216942f54dd58e4a3752965c20f04be0902124c21304913ea602781409d232f942dc8d349d0b3a147488fa8a50318f431986391ae5473e0b98db499cf33848e78ce699c317142e08ce0a4c304bc93b525f841e0b1c120524381d2497a91fc05b00ba3ec2909c4930a3142e631790b90cc54826511833914f10fc61c0841107e1441610e91049ff30b1c18a91549fdb3fe41328feca40b03c403e515d839a058c8ae917aa3b305d406e806aa3a3159c1fe85a68bd3023c03083290642087c31583990059179e2f380cf0bd1472e30f862504f2087c8d5c2cf04a5447e02680a2a217372c0b38ee0a143137427184e91a51427e02380768ddb0aec15486ed0141416637882ea9cef03cc73b504180360f324a7c4db09c2253a4bcc57912f140de1e78e3ea043123c25041f3807207ca80fc7bf0eaa43e280dd2cb0a9140668d586e125d1405624e862a9d0b06e40d98e84a02707540a5500d83a636e27f6c2611fd9402e01c81b702653f86062801d035507ce0dc81f29eab188425a4def8c4a12e26f5cdeb1bde0f3c6f64ddd879e37727a5c01d0026050427d813881430aa40504f35a5a217f2341c68308dd3ade2e2857c8e6b1cd41f14e3b9b963cec1e98f349c07084c8a446cf85821b3a6f2c261248536c671d84151b61374e7e983d71fa91cd639a87c69b730b1c8e84da38062458a6d0cda11f4e06dc7474da1837206cc74149958c5e198a496c3ff0b4d24964928db91b3e06d46db4925924a368c0db8de4924b06e40d98da0923b403446a4725801e0014392488f8f064a442a281211097079c0c644a5925a223c75b84a509fa249440744a5909604842528921123a255c03180611d460cac49c835524ed255e2c48f4b118912962c2884b02423adc6e984a5129e11944ab44a5911e135475b899508ca12926e9ceb707ba402a443c48d2235129624684a50ea61d7c88d897a9097212c44784d51d6e221c2c485851ba611944ca89569ba70194031805f110225ec1df8f1504ce371a4cac981132a123488d910b2521221e425892d111e1354030805f101e248448e818d03ce)))) (q (q (ReplayFast.packedGroup 6 0x238446e953f06da0daca93948708fe30e4a528c6caa7f0dec92e8672aa7b466c2a7553b80a20ee2a9cc643216954de8cd8550aa6b44a4632553381f246428cdd19b2a630dd4338552f8412549aa96c4fb0969466e3218c6f040e466a946c5df251954ae1fb8516aa53123c09484a3222a449aa93c36d06d60342a92c4fb2761548e178837a8fbb1f74955552186820cfc4f3551f8112023c217551d8116023c28e550b872243042144d519ac614846a8411f8c42188c08f544782a2064aa1fc48f094d401ea1f94469feb3fd4a859006aa37124c24b81b0aa3314bc2948d44aa2f1594a7755158a524732a89c4570aa154462ee95030c11543e14782aeaa1b013c11a46a58d4a04caa7ac3b1086153b622b90a29967196432a8cb29943195c32c8ca0a7070ebc24a84b8a0ff085ca76503da0fe419a7f5d383052d3ace2dd845f20353ab604794f49d333a6481e8eb3054a3fc274cce99053e0aa47564e999d320a847f5550b8cc2401283fd07f0cc24202a84c2cd0535541e1cc840caa0b0e642035503859a0b4c2d45501859a0a5aa7fc28f069551b605c946ca9fb077c0aa54fb842e0a72885d10b02e205846ef54f983be04540a954f783c206c2935c02724d553d61c5802ca9e70e2c9b18404a9e3102c2b1838b0ae553be00c802b274d53b60678296a9d710fc84c54e98922313aa73c33f068227d2a72c3970809538e0f194e18232056aa69c4b9097618843148497216213ec10a921f8662487c196543fa87e13cca6954df8b762d82081c2c30205537616d825282070d1c08154db85be17baa62d4c5181953662b092a50b5a085ca61505788064a92828c3152071385e70b905107a6415aa6bc491091a3492a6ad3630811534e6108c2509da30b2a68c5bb16d1533e5ac8b8b08be2d9aa66d4c3254950b6270942ca9970cc4a64c1190c55531e5bb9021170553166bc828f1971530e2d694c18bba0a5a5e2cbc709da2f12a5dc307297552fe99f8608a97b2f3c5fc84eb17d14cfe05d80bd0bdd2fee99f911a97e72fec2908bf2a9770c2401654b985ba094a68fc5291a3d52de0c088a3065552d64c6852112ed52ce248852f223552c6314832ca88f511c62554afa86a193268fc52f1a3d295e294852f14ad297e2908a5ea95b0c2c31554ab8c9218aaa54c6452951044608881130c5552a6184832ca94f0c0c1808c148dbb084c36e54a58b6e4682a51c46519a632eaa50d4a309b25282a51ca5509ce333aa50c4dd1489526e24c84069f0748c48894cc989d22942527d49b09ba3e0a51fca4f09de13c451f4a4f999213dc52749fb89ca13a44fd549f89b613945e2549d89b61394664549b94a6139c6664f8389b2290a6eccf831bb20f5c7bf5499866a525e19b89f2a92b0ce460f54938c5e18d463a541d8a5e5072457c8af096952461c483c8a91f18cc8d0548d8ca6195469c535d8b7e4d72a32d4650f71522e282854ea91318e4a418662a33f18e42978491233e198aa43c47b08e6034235bc1210969040e08186b6a177195485d5485875612e2a41d0eb099d520619c8b36a8ff1c7434a50198572406299fc75f0f791e9699f87a4a8bf0cdc532536ba6d6517c6b34a5b866e296a944d289223151f6231901aa8f7441c6aa547989221e326a6c6570caa35323b7c23d0afd16663b78598a8ef00ac24e547587de1062a39d24b079951c62308418a8df1904267546d819a120aa35c2d90ce551a608c8156a2630fa4898546785ce17e2a32c7690a21340632b86551a01518e2948d348f5f1e0c3d7546187de20fa3bcc7790f49517e2df8d5ca8bb194c32a8d78a8b70e8c87c5459a8264b4489454278b7a19b238fc217284d19de33b871f075133de3a3875897cb33dc2dd85b317c933de67b85b517a5515e2e085f6a8ab006401583b8a8a7183c97c54078caa501a981c48f2605342668485b30b6a2f5a684cd090b762fd2748ce910b6216d45f354518b724682a27c565046215caa26c63b0cc9512e23282e7127d512619f8b50a88f31842758c2ca88b312c19a8b74a8870ce4594544186722cb2a1fcc4309de3092a1ec48d25f150e6a1e84d709c250e2850d43d09ae13848508a52a87b50fc26d943ca87f34a42728cc6a87b136466e543b86722352a1cc4df199950de19c89f6a86b18bc31a863118d550ce0aa832aa53f441c290929ea86315642df859aa85f0b8c1bd542d89d2139451d542b88c2214aa14c6570caa353a9c3d387085d509e1668298a1771ee43b490baa84b23ac19b882ea8470ec4a10c38b080d507e19b8c60a83b17044ca540986725022603cc070b6a16c46054a0d86822832904c521253e42b25eec34124112f6e5ed85b30b6a16c45ee517580b245d2669c46308be334a389c7130d89500ea0185b50b623022a0dd41b0b6616d45ef541b980a16ec68b54198b6a16c45d954178672315298dc52f263550562d885b517ed504e2e285f6a8230ce4620540f86723162a06c52909c242e2a05c21b046950261a08a18a71312449c454078ca6195c6a853d78cae4f5aa02c46301361072a01cd750b723012603cd770b72301a68acd8310bd300e1df8eb697b72f6c68a85bb180550060f68fb6a7ff0e2c2054bdb8b6e16e45ed53fd899a4fee3b1876ca7f307b40dd53f78922143a9fac33714094fce0768608a30f033c8c353f188be) (ReplayFast.packedGroup 6 0x17c420832b10c620d41ba818c90c70d5402a864b09aa14a433387e70f06141c030805f25260632420c33900c2017c4909125031a079c2a2877f0f8222023bdc4c50066210419c805509aa0194031806100be1dec4788331122a18a47f0893910d214647b48977033a3ee46f483d7253d1dee19c833f0c6614a43bd912510de061c43188e5225e2312431c0c7018a0bdc7b6477b8a52135498e44c58ef613140ae8f708ef713140ae8f728db70cdc47544c58066210402a806300c21b6c26284a513761dec475832b06620d543148667121e1f847f087090a32403c431819d12dd1dee4dd86390242135402f8f610ef62564258893311aa3d641eb83cf1c591dee4dd88d524ed131626280330db6015400e8013131a13f40a046db898a00cc26a805500c6018402f818d03ce253c4dd898d0a8a1dec85b866706aa235436d494f80c2017c0c6803300aa129427e85291ec6257c29481e700ca018402f8869025e4a443ae86c3037607044a78db50992371a4a7c06500c20354018894f1dba0efc4d0494f80ca018c2648f1504ce0c648f444c59ece0152019c05500c2017c26281910066253c7b3c82f1ece12924a7c4e3221500ce030805f0322019403184e1221620d47b38fa3212640e47cc90e3130200ca424c5b71091131648084c5108201544a784e109c626ec1388834929f2404262884100aa018c03091851f4640e47cc894f063220d447883311fc221a43148f9d122a3efc0ce8976a30b261c7b444c5803a004c26281409ebf035401891e8898b261c7b484a5018a015400e84c512de218c0d88f5f230a13047df819d121d461603091851f31253e27181671f31131631c805509c2018c81c80611f32019484984c5129e260406380c5003a004c00f8139036205747df91610d62453412482972099461626f89329ee700740098138930f124c4c34f6f8b520a1c93a4bfb888a083c46e488f87d2169a420d1851ede21047b9888f287625dc49c849113422fec894543b8c96192498ec8bf06aa1f728c2c05509c2223a45fc06300c20caa420c88f00aa461431089870c8e22043df876b0672233c45f93391081461627080549ee701544478f730c8e148419c8f6f119d042608481010945449619c83411005403e181834c910344a44404f9d80c2017c0c8819324a214627c6d291025e21024c0c5792171253e46a91250632520a447d00f13023e34447864711d6253c4ac862d00aa46142468f9d25221d4c3af831909a1461680789811f1a253c03280630a0240ba807cf8d13360efc499488f80aa26047c689bb131a25644a7806500c6403c81c9093230a1f844478755263a20ba8c2c62d0cc615e44cd500f93023e342804f9d825e218a447c06100be1f843f38755111d3e3625286431ee73da47b7c621130d3da602a852929693d9e29488349ec714a449c498d8a5226ea4c0c98d00aa26044dd89331ebe0efc4cd4f5f8a523e74294806500c6018402f8f611f1a38dc81888eb04ce0cac1a183550dfa199c48786a922be1f848b091e10e1249d24c6c0550c86191c499899b11d60efc7b086430c4214844b789879fc214624c0c05500ca018c03084a50c8a248419b8529134224e441a83bf09be13f4817897b86323e2a490c52911e123560318061062e0c547b348818672236240fc12f095120060a081908f931a1c400405592f61f2446a806300c20cac1aa80552a7e261c7b488811d46263440f85871301207e06480c700ca17c42e293790bda12fc26090968fdf196418186808f9354fc19c898680ab54fc4c3881f2a7e261c031806100aa0ce446a832b06d20d544c687c909aa3d8ca9f89870f4215e44bd4055aa7e261c19c806500c2017c6ed815d1ec61fbc031805511aa0cac490818d1dba0da41bb898d1ee63e3406f82bb230a14cc29a913e9243018c03088d5065605743e48065030e3d4c032806100be376c06e88d51ec63da43f7805506d226347c681cb0a6607e436486c50d1a462434c91bf23c20aec7af8f6f25ae3dca3e4d53f130e019403087c91f16139449047c9aa7e261c3e4881f8682207a480c01d002605023e4c06100be064409081932a7e261ca1d953f130e18cc7b4888100c6018402f832b06d20d541bb898d12020a14181822906221bcc37d90b70f92446425e92aa9ec701840328063201e3d8aa9fcf690b122202807d00f12413da619f89870b0a3da2980d3010c9954f62ec92a4aa731d5487b4f699ed2032406385ed115254e27b4c9811ed20cfc4c35539866a23527b4c4a527722634032806300c225ec2e295391ed213248195539894a0194030805f04ce378c2648e38aa6f37bc2b9494f929e256426b8986aa6b0b64998d2eb053146f615f933086c7073c1b1519b863246f2050c0d9014132863298ca09967194c659417d821a05f28b5c6452169215e32a8856a2cb01648b548e1862a497a46ec57922ca25e2344c3dd006e01b223dc47b2a6d04ee87a813a88f71a248cd8c3908f611cc47088dd2a4e25aa8cdd19b0c0254d28cdd5352336103c24280bb0bd554d69dc868998de0d04344519b88ae1a2422684490cda4ee461486210c5a31bc63284e7077e54d43e287bd0e661d7c1f3851718a612440b384d08d1330a450e953918de54dc31984e52a7a13ec623919b08e630e4326868928b5466e8cd8c190cb2)) (q (ReplayFast.packedGroup 6 0x7ec4ec86c90d8e1a9c34b81332016027c07f840f067e27042a890d5021605540f192b31f39042e06b81fb0d8a1dd43f880811bc2373c6ed81cb08861a640d7850b0a6e271c0d5835903c2375a04ec1e70139041629c80d7006200e40f386a51f1a3b4c0b681fb0d921a34035833f13b2027627c854e80633db43528ed303ce3e34018809d02ea272204ec1e70a9e373425590d51b8e13246da89871b6e484c96e8ee5159100c60f386a51f1a3b4c29c809d130e153c26a84f90956041476b9195020a035c0fb86c90d8a1a34018805d01ae02041de869f1b7d04164c390d508ae0e746e38edd1e7a058c4ec84cb0e69027686a81e70d4a3e347698ecf013a371c9098f3d21963bac79b409d81ae3b4c29c86a503ce3e3476781c503ee1b1c34b87390d6636f41aa81052426373486584431b920e1428683f5034a069c001810b1d160272082cdbd01ae3b4c29c86a503ce3e3476781c503ee1b1c34b86b30062027c04e854f242613e486581051db23b8c7758ede820b16ec1ec810522ba058c32c8641234227626deced30d4a079c7c68dbd1d9d3b962868dc89b87125c0aa4dbd80ba035c7698539038a07dc364868d0d8a1a940409213219636f46e68f43006210f46dfcee50d3136f602e80d7038a07dc362808108861a6415b8eed1b860af416382c31b8236f46df821d1deb09e41294eed81ae07140fb86c90d1a00c47724eeb8a1a05d44e74ee5856e079c1bd80fb0c0e0bf412d91d89d9f435406b80810a7236dc77880571dea072c22181f70d8a1a647678ed91dda0b1c1618ee907963baa769c1e70a9e46a47b6918521aa079c3528f8d1ece06d40dc853909563b4c7788ef51db23b3e2648ece9db3078c49e815506463d82769c1b9130e3b4c76bc1cb038e3b8a769c98721aa06e434f8ed31dc6110c76e4ed3806243540dc80d71da51a7e4c3803121aa035c34f8ed382c607e4364868d00d60dcc2b88ed309923c941358f0a9da73ca41358f0e8d3f078402b81ad0a2e108c7be83730ae23b64769826b0d3e274415f8ed70b4a3b928d4cf6d230a43540f386a51f1a06d40dc8dc71b6e261c8cacdb5099237328c2c1e720f9450e97590f2a28346ec1754f6783ce41f47b35131a2de49527b3cf6d03ce0dec07d81b9036a035c3528091010214e47c68f6721aa44c46db8e7f1de2015c01881c903f2181c36486c51dea1a34221806b0d32096c15b82fca263079c2a78f6d03ce0dec25591310762450492686071f39450607d84491efa12142b086050b5144c607d82cd2a120a5c01381ab035e033428b83ff0c0e1212871c26b00d541f6258854e9f470d549a14f9d817203342424f8d89f606527bec44928413dce1f485169ee3026c5054f6d83ce15421a6c30506993d9e0ba8f67130e36da7b4c16f1ecf079c7688f7c9ec70c8c1bd4f61822e0c9c2b594ca9dfb02140418e7c9bd30afc8a091bc98073954727838f1ca5057e080815e937700ac0148c028d4b079c4dd80f50aa1057e0e3815f037200e435281f898070c2c1c64ad98af24522539c1c72352052a4e8c08505720a7c8a149bb83ce427c4d8c4fb0a9d268607a807c9337005c8ca498d843a0b541284987822a53f24bbc15902ae02e490e496fa3964bbc2b9495f9a7229cc27d8d6292b3111c2eb4957821a055a4a7c2dd04ad24f60f1815892734e4428b49338a421512236c43508d9232624684db26aa128a3e4c37b0f921f1202ac8c9151201542c38af09243499c2be405595122484579833906822ac402a89d091cb194c90d405595da01543f187c111ca44a202ac27510b601549a48d3506aa0cac0a792590a5e2b9428c851b046208cc1cb802c92431624544491d8b7a1e8248ad3630bb6169a487c1fd11b30d9c1bd48cf8f1e1f92464ca890cbe161c57888c90b122bcc57688cf0aae15842b58aef0bce16c446c88e528b223c6898927291cb139456548d995962bc4579862f09022b4c23088d528b241f43d483d127d5233e5768acb15e223242b988cf11b22b4c2db846109ca516246cc62f25522b64277864d0f8a1e3c60148cf873a2bb4565862f0aba139432687c50f1e0efc46748d58b6e1184a0948cf95da2b2c3178583119e1cd639a864c919f2bb4565885908b611a42308ad325522b64277937921720b1c18a924525c523262e28aec918b100c28b488186722cba43cc0531d5921d632c93848d3b015c34e486f843e0952139c273042a094240cc3192491200604682d501a1089614d8297044a169a064c5610b5100ce019881910023a8c4758335112a161c019881910023a8c47589b100aa032405b806500c6018449984871336119443c48018066200402a8339067e18cc751886f118a21d4897858711c921d6062801d0a42233c434c1ab2425200640c84a500c2017c00e80131001206602a8033094a437427e93b9127a21a440c89570b7a019402f8875066a3e343ac86870b0a236448e88e5077e17f41378e3290eb015449e806500c601842c488751dfa21bc43cc3bf1f120c64816486990d23a8c4644869866a162443c486389fa4372400c5011001210611e858290333a8c019477b8eaa1cba252c03300aa3a8c8928841066e20bc25290dd0a421dec40c484180aa23ac25290dd0a42233c3bdc9870a05131606f806e80671314019877b0682015426a806300c2) (q (ReplayFast.packedGroup 6 0x10dc21a955fa842396aaaecf5d1cb500be031816f00d6393c0178215006e00b41c68e58aaab55547348e62aab315c47275555aab2555472a555b86463942aacc45707d2491c21592d301e60a0c86d80791696393c00c825f23563942aaac43501ca017404390f11cc6072c29f84c9097a1a640598e491cc21d2c3bb81830fb255544c385f10be602ec05e8e4b1cca17b4286865f0a6d39a604383cf1cb2491c72a90f120f63934072843700ba072c34c8e68a1e30adc15c82bb1ca6394410e827b04a539a683d8e4d0a7e072c04383cf1cb2491c72a804701ca10dc362955700f643c412d827b1c9e394410783bf1cd1130612e820f057610dc02e80e7017a11447318e5d010e130472681cb0a7e1a64362874b2aaa0f3c72c909f2aaf05740fc5555886e11ac96984c9097a427caa9ce491e87060c73044c1810e10dc02e907b09821ca48be914d0e4e09040ea81d10626392492d8e4a8e9f41ec02e8e5501ce09ac01a806f0d16457c3a78e510576083ca5882411cca0c4c2288e631cba4b940ea81d11c924aec725474fa0f63954073826b006a01bc34886f108664e4473284511cc6397404384c9097a392473081811e86261c1918e4b1cae073c3a753919caa09ac07382bf272217cc97982ed053e394aaa8c15b1c91553e05e93429ebb110c731499ba79e392407881db02fe055400b90cd00ea397c7ae82831ca913061c2843d0786453c73285791ca209ec8f68e61098239240ed817f133605528a7d54f279e39240ed80f102fe05544c381591162005c725831305a60b7c16c82dd219a01d472a8e571ca6394472f825b01ce084c8a7554f819a398c25e84c91cc239240c58155002e437aaa6c0e100dd552e731954989923922aa3c3771cad551625e8e62a0f70f5c1ea83cf1b3e39849008e589ebb3d7483d8d9eaa8716948824e719ce201e2aa0c16522c154fe1c092c91cb1380e0428e02aa47072c731551f810a021c7298e5d08924b1a7d2c24722aa457c0008fa4a9fb09741328e4f1b3e43b49018e5ea1db098c87694b529df1bbc8de54b58af211148be91890786003c4bc50eda962367c1408045059215e41ea807b1cc2060c7248319237a43b412354b181ce0b24132948387ae36da7bec4231ef950ee2118e58a8430e4472e519ba3363922a09d2c327d70f2c72953919caa41ee15f80e704b60f5c6db8e510be609d47278035241e01ba7aec2bf0be6096c073827b050239447278579135a462437782ee9eaf09f4737c25f1c9d38f621d80e104de17cc23880709c57050c25a4df19be238ac1eb907a9be30f3c1e98e3c9937195464d4dd19ba237c40b38f569ba305ec6e84e6b9cd60a9414f8e6e9cd739ac1508f5ca70b4d9c52a5355a6aa049c0958a9aa6ab27fc09789c29937195c32c8c9a9e674b4c7994f41a6aa3d0420a8e5ea6ab105c2088e5c8e9f0af434e446d81c21d3c2364221844253ba9a1c02b07994cb622386988e9b104423685950e9a1ce41f9532b84ce01c2991c3130f9d4c76028814088db104423652dd93ce04bc4e052c9808e01e2959c2c5259149ce0ff854e95b7274c0958ada9eeb194c32c8c889da33b447b48f74a4cf0de47bd524986f2154285dc5b321754916103837a9213196432a890892a3136c27089509f3f026c09781c09df3123426d84a29def04bc77b4e85891e04a42514e7d851e023c044808d0116026c7558e7d07de067448446a59d0a1a92446d33d11193b9e1d8951e91ff195c32c88fe8b330fbc2d985990a1d3a2615282a11e113a1e04d84209c1f17b42d54da9a65a3b9a0cdce871f3e06dc77c41998332066c34d4da7836e3a226d0c015004608d234bcda10d2d36966d38e0f1b4a0a7c6d44e0f85420a946fb4df5816a48d2436c88d10da0a3c4394da79b4e37d41548e0ea37700ac014830a9bdf0ec46f792a8a35319542d98742a32b126428b5185a5e6472c2d4515d8a7e072c0fc510d88a2484287eca15025e2712871c3f90b4d09161078261048941f619f8b28a0170cfc4f1405580aa2bd27d2c68b00d53db607086889ecf2bcc0978d289ec304ac5704f4382a62996013825894bf04bc5444a5794ae297c5324de981ce37a279bc3031e530a3c1a84f0f8c76194c1ab921a8edf18fc3b74efb88c224fa779c32d0662078ca6581549ddb01240544eeb8cb24682774c3b109653b9602b80df057202ca771c16f04d6450276fc52313293b66319852121f93b5e31c948322313b4e24686390cce14a426b94829d9f13ec25d472387020fcc39183a89d1b012c46d4e8180a212ca73dd0f71bc312348864dd786ae0c141a54dcf89224c8a6e6c10f022614626e4c479085136fe0dc81b31cf536f631094b09b6f11149954db58ce2179a564c2d905311fc622583c48eeb549c33847358a9a03e42a746c78d8e06dc0d98e8c8d8f3a040dc8fa48d2f1a5c72d44cb89963942353c0f52182009400d80d100f20d94a9146a59cc23bcc0da8f028d3f3bbc0da8efe8d2f3c040da8ef089973ba40da8efa877b39647288e5b088a083c1bf83d111b907de63b83351741069e2ca892882df00d4871416d82ca05d40bc8dde82bf009c87941338c0e1552085c4b10325041608881388063079c83e8030813b05740aa4039a5d60a5a018c03102de035c3528ed3006200e424f853902be041404e81e71f1a) (ReplayFast.packedGroup 6 0x33405c8486a1bf437c8e1c0e301be44c672680e71b3d437e86f86ef0d1a4b046cf91c32262396a8e1c0e705c64bc41bd5131a2620334065934304b1437e898829121be09d472790af1ca60ae48e152f183c6552a960c29104f209d472a8e4f01be05ba95fd0d31cb544c614882750522393c89891f584f239520ecc1db03b239248b08e4aa26344c46cf80350626437c06f806b0d161aa48fa91f31cad47d60ee81e303c239349608e48a3e7037c15e8ee3053e4faa898c29101ce09dc46c4e71878a396a148c2912262367c7388151017201f2898c29103b639340ba91310522076c72680dd00ae398c0f18e5721be070c05c80cb00d61a3c348868d0d961c0c37891f504a2263410a8e531c9e47ccab58e55088e10e417e8e650c0a397a8fac29103b6393473190df03860c4c0a8834303f214a445494e6a263032c01a8e4f0dbf0854129429185225632153c1671b3d0a4605c801900f239246cf829123ea3922148c1672b1a39340ee8e5703b24b1472590df1b02083410a821d1c9e394c1a38a7f03821b0c32e82a7052244c436f51f5a57e39948fa958ca57f367c0b180dd0386557cabb92bf0002000c01a91651c9e0afc1628e5525ae394a95fc16321be55dc06e81c3257e01ac00492f0a57f562c02b90df03860374abb91e922c6392c16581e11cad39c605c80cb1ce1437e86f825b0172032c95f50df8196367c97390deab1b032c129558b82ea39340ed958982ce3922ac3ce4903b656160ba8e4caabf1114220955eaaef0c4c0658256a8274b6c72d52c1a2f6392a911c71906c1487603c8d9ea3eb00ac9209173a79e396a8aec1e302b5453e72f90c11cb53d7613b8f5ca1c34bbc86fc26d1c9d433e07090e09d63096c16e845704f609e413a8d9f1caa3ac47278035219e396c1eb954d0d161a3c8c686cb21be03343a78e4d1cc643860ba915ca1bf395416e85eb0b1e504a867c03508ae114c86990cf1cb2163c1ee954d0d16463438e92c31ca64ba472e8f41086a0e041f950cf85ba114c2f54f5d81e60b3c95f4e6faaaa39724cdc317041e097c163824112331b548c490e50e4e00240a546d98db2433a1f8d2071cb5039e1f880f101ce394413d91df0db3006c03c40e781e2039c7329241003601dc86f817f1cc2266c72440e79232039c72b82831caa0c547378e490db2266c7304e6f81e2436c727891904b6039c72b88e123121bbc1418e55237a397c22581db02fe488a4cdc4bf1cc524660738e57046e03c48f692c900fa01e47308e5902fe006c7378e4906560c6c59283db2182397a3a8d2cb1c9d0ef673184bd1cc1039e07383bc8e2b0f341c48e588db3074c15e86d91b3e037c36b816704de39448b987190de20d84177865f0be20f2c72980850d5a10cc2e48e6505ba17b236cc1d301e2062c8c5807700fa398c727801b0ea21c5436c475184b6462492f827b1ca11b6615e83610cc249047324525a192393a1dec3bd07e3396c4cd8e651eba453a1dec05f01e2228c72990db1c9e0ef41418e550582083c12d823703ba47d412086d122da4b0c90e8e650b2a50821dec05f01e2077486d8e4f046e47b496480791cc2005400d80d104be0b7c73283cd0779039e0738e5104f64b02073c44f1cba112c72f843300be03c40ee921d1cca039c72a87c3248e0a0c737957681cf0b2407890db1c9e083c11b805b1cba021c7318e5f04c6039c2f989191cb24b4c8fa82410da21b648c487390ea21c9c1f8852521c12466727820f046e03c484f817f23ea3924120914d1231487616f924108a6009406851f5862603c472883191c9247d40bf921ca87750ec2425583853e09ac5875581838e0724abece492a9f0c8c72b54c9822e5322108c211058209841215151a2a201ba3edc0fb1cbe558406980f31b3e03dc726957d1ca2021405e80bb279e396caa7825304b2096c3ed82c31cae55fe18e832528e555f60e382c10dad55ee0ae816302a63922aa8c4c92aa1496e0ea81d1039639247258e4d24b61d3c6cf50d988724362abcc58f053155de8f68e5908564b4c730954187b62d2a737c0451cdd47ae12d90db00f2393c00d91df04be39428efd2c107993c6602f80f301a11f6618983232a823922033cf191cc612f473081811c9a072c8af955d0626057402b80d300ce395c1918e5104ce01c434987510fb21a6400582408fb3034c05e80b9016e360415d91df0592397c29f87d908d616dc3d54067839655740a7815d00ae034c05c95792a861a6472a82c7059603ec7288e651cbe019c29f8e5d03f255d4364957723d555e604195709e33398c25e8e610302457c1eb83bf1cbe03ec72a826f1e320deaabbc26d2ab155d607d8e5f01ee39340698e5925a61a241ee86930ea211acab9c53f1cc5559e3f88e5a9e330c4c19195671ca23c64123554383920af434c43219caa0574069816f2ab1019e1918e5705ba0c84194955d029e05440308313011e114406880d300ce39840c08e4d2ae6550c72955738392021416180b30e2e4794ab8c1ab1c9555be2d28298aadb180407e556b810a0b0c393406781a61144047806705ba057426a819501ee395415e826f005e1a4437882ef0be24ba42f592e72ac7163c601555daac61fc4aae5569888610fcaaf51df85760b0472a91df1ca5559e22682df0c0222a42f65565a4964302ab1ce5f2ac3))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc013845308a2396c7318e5d0a1a0e1408e40af83ba394402d81151c96020c05680ff004e073c05782490a6e1ad42e7843308a611443518e5b1cc6397439f850d12820e141a381a507e9173e0578249022a392c04180ad039e0774728805b005204641b186a30e7e14dc35a80ff004e398c2e78e5d0a1a25041a38e5305321cf62c783f5070a0be22e7ce4b0b9e1b7628c840c8b9f016c2c785a50dba394a29bc029015e045472581cf010602b40ee8e5100b60924059836386c6398a221d56f1ca50d8e22182f9a482396a124c01d0042070c06980e101a2113472f40af822a392c0e781dd1ca202b407f801d0042009c0e18e650492034c07080d11cbe112c2248e5b1cc639742bc86610a1a12f473080af0f3a1cf44ac87d3034b163c14c8e52815f038472f8e630892397428680af0d6a1ddc0d285370a7207bc8748e4c8493399408a8e4b010602b40e781dd1ca2016caaf86a10f3e45340148e63049215e41e48e5a849319840ee8e51015a009c4ac858f0532394c1248313022a392c0ee8e51015a009c14c8e53062a0be2194c43b088a453a17cc1cf00b6020c1a3824918321b548c487170e4e173c1b141dd85f2396c53283231cae0ca408a8e4b0232007401081c303ba034c07080d11cbe11242268e5d0a3e399473186750a1a19848ee41dd85f2396c02e81151c9629941918e57039e045c08c83290c560c4c04180ad03ba39944ba8e5f086e1a8438c802723ca394c2d18ac892eb04547258a6506260c8c72b82f91cb60774732801d0042070ca99844d01a203ec7b141dd80ba073c04180ad004e1114350871923ca077217cc1151c9629941918e57039e04641948313010602b4014924107220f347328e5d0866112c72f8e630a3e19d4070850d0cc225d491186a0823b55e41fa40ad804e0adc9e7825906120c4c77a8e6505f24f3c05682b7004e094c12d82791caa0ae415e8e531cae168c19183250c56392408e8e4b226209ec6cf513182ce47a4882c03523213bd69e782b7004e0afc77a8e5485f34f3c17c8e65058a441472942f985f2114c72d8e632a92009c9e782b704b2046419483231cae54d48984e6987ae39a46cf42f9a79e0adc00e8021004e070c06882991ca60ae472a85eb05f2094a9e7ce51058e395c160815f1ca54cb633585a30c554c8e336861f0b4d4bc69748e52a5c700ac1e452c58386056a92fc05900b6556c7245237887611142208e5f1cb6397404787baa3eb39340698e5502c6071c18982dd0386456c0a590e50d1e05bc8c8d2e71c9d456e07f81ab258944c61618e52a1c302140708267062a47848c492e31cc5437e1669256898b099426250d984f24bca3ebc45303860b4c78c80150f851d4672d86d79cc612f426495528d630b4c8c8467daad6394a0bbc0dd02ee01b2003c44500ba0b14042800703ae0ef61488e56800f0f5c070844500ba0b1404286990d16001c2bc8e5125de393c01a90e100dd001e04282c5088a017407086a1229a1a8c39586990d160f5c0e1867d0f5a13240038e4900da43840ae8e5126460562148c0e106ee39340e5915b219d07660a2818e81c3038407291308387070c72d80cd0789070e1488e51279e39240f18e57058e076472f81db1c9a03941de8d9f07ae10dc235857903863992235c2671ba9070e0ec8e5f279e39240ed8e4d01ca10dc0ef8e4b0106070c1488e5100b6078c72b82c70d321d2c731853f077a367c1eb846b081e43642f880b30eee033406585ed0cbe25ac29b858d0a16143412d8e5d0d3a25a401b8e58877b0a44728805b03b2397c9e78e4903b63934072843703be392c04181c303c6395c163872723120ef40c186b1062625da358c2911ca202e48c5807d1c9e096c92f46af803601da0eec2971ca507660ec8d9f01ce39341488e510d5e395415d80e303b91abe05c80cb050646d20eec1d91b3e480c72780e71c9a0a4472881dd02ca39240f181df0dae395c7258e632312020cab492e283bb0a447288e632ad21ac404180091c96077c0f08e491cae077418d86af052239440ec8d9f24061d42358c1d91b3e480c72782911ca2016c0e180b30d4243948a686d70d62392236bc2911ca2078c72b831525951ac60ec8d9f2406393c1488e5100b6070c0ee92c503c2266c72b41dd852239440e1923683b30a4472881d91cae078c0f091f51c92392c0ee90e5242d07760ec8e571cc647d40f081dd1c9a03743588e5b21be392c04182911ca2016c0e1868f237e393c05982911ca2032c15d95768d634bc40ecc2911ca2070c06680b9058e076472481df03b6392c7318e4d0106037435887d71caa181c36b86c503f214e424346d78522394402d81c30dad1f5e35881d91c92076c72680dd03be392c0418e63052239440e180cd01720994ac381f90a72121c1488e51058e016c0e185f10c021f5c732932d0dd5561e0ec8e4903b6393406e81df1c96020c73182911ca20b1c02d81c30d8a1b5eab486988d63561c0ecd58b0522394418d82c703861ac40ec8e4d01ba1b5a358c2911ca21ac48a682670522394418d81c3019636e492f80df1c9e55de92b8e54a687181424352f1a5e2395a8fac1dd03c639340b18e48a1bf10fca104291a1be0a4472680e703b656246cf4291a1be0a440f391f51b3e09dc0b28e4903c60dea8fac17521bf0a4486f91f4a583) (ReplayFast.packedGroup 6 0x396c1ec880e8693470c15b82df05b20b7472b8e531ca20c5413191e12312457c377868b05d60a7c72792031b3e05ec03883df07b20fc472c43298c0211342438e552386070c2a58e631c9a55a40e583291ca2016c131834906be0b7c16c8e571ca60c548c0956a86bf17ac99e80d08693017c0308347a336367a194ce552386070c03182dd115a200413a85eb04b6558a193c1c3089a03ec169835f1ca249743008329090e152c7318e4d03960d246cf83471c920184193435f84f222b21a4cf19050648d21a3c16501ba099c6dc83731cad0ca6226860121ae0ca402f806100c6367c724819102d2394418c8ea310050ca692e81c3064f4cf40e242f9a36e395a153c00f038612f40aa81811cc1092600781c302a906c68c682db0492394c2ca81b11cb64b9c72792c31caa0a5613c92e304a50926220824921b23952124c087001e470c857832324be392434c81cd03d74a3c72541b185b646342ca81b1258646420d8c71d0fa6142c72a82790d52003c0e1930b03620ddc72587d91c9907760e592e4838b03ec35841a9806e00d4aac8e58834b551c72640ad8992396a007c00f1c9202b48b940ff84ce3942056c029079a02b4189800f1c92009c067825906323942056c3c71cc6003c724843303aa112c72f80e101fe02b42278e5d010e45940ae80bd002e01dc15340b3816601ba08ec265098a02ce0028240801f00a40598e6505f2003c0598e6505a6395416e8e5104c60b7c72b82d91ca648bc00780b31cca0b74728805b022a392c16f8e5705b2394c1a3821305a639548e1811d019e020c05680ff00521b448c4916d0d661c9c14a81a9087a163c0d240b3838a1b4400780b31caa0b3c72882d11cae0b3472981dd1cb60c543e741dd801e033c1e341c5822a392c00780b31caa0b4472b82cd1ca60d1c1678e510426047406780ad01fe00a48b686b3052a06a42c78595034b142c2068e5c8167003c0678029064e0454725800f034a394416d8e5705aa394c1a3811d2386020c05681c51b3e015c22280b30e2e0d7c3308e62838b003c0d28e5105b6039ca1741a5801e02ec00b81a504b6099490e41a580520ca402d91c3023a003c08a8e4b010602b401486a1229a069472b811d022a392c041800f019e00a41e68e5b0af23fe20d2c0cf05ae394c1098979064d047608a80af823a392a007c029001e0c9c1248e5d03d639940d28021003a070c00780d101a602bc72b81dd1ca2016c08a8e4b0106046405680290af211141b18e4d038a1a848aa879f0dba0c4c2c785d70cbe0dc2124c1eb1cca0694010801d0386003c06880d303ba394402d81151c96020c05680270882092432f83491cb615e41b18e4d038a1a84701879f1ca655e42eb436381a6039c966907b1b6e367a124c2491cb60d2600783c6849307ac73281dd1ca215e41a441eb834a008400e81c3001e034406980af1cae0774728805b022a392c0418119022e02b401482490a1a163c29b8e5d03d60d8c31585a306e2394c189821323c21b448c4916d0e721c9c14a819f0e7907ae0e180af03d6395a29bc5a103d618aa286c249001e02bca6d8e5686930694010801d0386003c06880d3015e395c0ee8e51022a392c056843d1cc6020c0e8915506260dc2124c1a5004200740e1800f01a2034c0578e5703ba394402d81151c96020c08c8117015a00a4335862b1cc607441248e5d087e4b9428686a30dd61cfc39e85eb0be244241778e54834b003c01481a5064f0f3472d41a58042070c00781dd1ca2069473294fd1caa3c643a841a583ba394400780af1cae069472983270bda17bc30186010b4a395472f8e5d04ca367c07395551c990c9e08b8119004e4cb414c41a58052045408b8119001e008400e81c301a20774728836301a602bc72b805b1c96020c05680ff03d618ac73181d101661a8c35a873f034a3974124c5a10db907ae335832706e106966c083850a1a25041fa83490b2e16448f3400f815e395c0ee8e5100b604547258083015a03fc00b80211b0202f421981eb001e394c12487771cb6069473291fd08a2397c7318e5d03a214341c280b30e4e1a8c35a917d0e7e250429b83f5069215dc2bd85ce8eef092412d81dd1ca207ac0078e53086602f402d81151c96020c056844f08a6398c72e8e6503a21434351873f0faa54fc3a8c2671b3d09260ee8e5103d6003c729843300b604547258083023202b41248e5b089e114c731851f1cba39940e8850d0b2a1a84952914d16fa47842c483391a9d09260ee8e5103d6003c72982130866016c08a8e4b010602b407f8d81049239942288e631cba0744286838501661a8c8a486b50e7e15dc2bd894107ea0d242e7c4c30b224312124c433022a392c0568e630af2074470141eb815e395c0ee8115023203841248e5f0892147c0f58d9f01be037472a83771c9907ae72580e11cbe112472e8e630a1a39940738e4d1ca2038472f844b1cb615e457381eb0ea229620d2d4fd1caa099c7ab8d9e801f0454725800f023b0744731400f886602bc72b81dd1ca2016c08a8e4b010602b400b86a10e4e1a8c8a6917d0e7e047473281a5089e112472d8e631cbe15e429b800f06fe25e472c94fd1caa491c1488d9e8a6f10cc05e83c30f5a0f546cf8f4300ed069608a8e4b010602b421981dd1ca2016c351873f023a009c9528298823b)) (q (ReplayFast.packedGroup 6 0x392402e8d9f23921cac34983d701c2071c34282c71cae0ddc7bd932a838f071c0e981a4834f0a1c1398e5d1cb601746cf8e5f07ae001c0e1831d1ca209e48e582a323a616bc0d38e64863b0a4402e8d9f23921ca48a682670d9d09ce72f80070386023c8e98e511cb60a441398e6505a6034400f8443086e01746cf83d701c20b0423542a7859a0bf2139c05d1b3e0b24133805d1b3e0384a41424580ba1d42003c05d1b3e001c136826704e5001e1488e5b00ba367c1228e5f01c20f5c00384511cba4724395869300e20de4ac240078866396c02e8d9f0522091472f80e107ae19e43928e6512f23944731800727d509161488245019e46d2122c05d1b3e096c13f82791c9e394401a82451cca26b48af868b23b2393473184c9054d0bbe1eb954c848b01746cf800f038605a472f8e6301c20f5caa8831304890a46148831d1cb50a461488e5f24e243541c8842e852301746cf829104fe393c01a825b05de10cc22784531cba399419283c388ae0f747a0846d070255342df868b0e3a0fca177c05d1b3e0a4413f8e4f006a0bbc728825b0386434c72c83dd2a9a1a2c8af88e11cae0b441a2431d85de394414882f1063a397c02e8d9f04fe393c01a825b07ae5534731868b0d1e457c36588e1219e06921cbc15d072b0554724437daaf639321b1c59508ae110401b83dd1e821c8a148c2ef1ca20d8c2f886030c0e0bcc7328e5f059215e472d80e1038648dc02e8d9f00ae0e4472e8e63010e0a4472b866103ae1a8c38d85d52566163ca848e5286c70bbc728923105fa399406782d1059a15e47298e5b21a639642c683cd0722444c906837d1cba0d8c72f842f24e10d8e220805d1b3e03841ee8ce70e990d16032922501a10c760e181691cca15e472d844b244a1eea177c279059e0bbc8da8e5e85df09e49798e5305de399414a8e5b00ba367c0038e6285df09e49184295859e0a52122c245006a4542176c21f04a509ce18e8e5084930a7c1764165857e1c9a073d1f11c9502b66f48e6480bb039c726805d1c9201640e380ad1cbe0384124825b050609ec1408e551ca2393c0b290f106324b2c36a9189229a439436586ef029609cc177800908ba1a82124c0ad1cbe03840738e4d00ba39240e380590492395487883451cca0d8c72d92410722006c72e807b1cc64b9429f86c52aad0d8e02e954a868b02b472f843b0492395487880e101ce393402e8e49038e01640b28e630a7e09cc36686c50de21a648de80850012098c7298a731ca20c4c4c6424981ce39346fa80ad1cbe038402e8e49038e016407982491cca10ec13e807900fa0594727801b0dae396c8ef8e5106320b2448c92ca849302b472f80e71c9a070c3eb82491cde396a056c05d1c92398c1b18e55068a02b21b1c1691cca017472480e71c9a03d40b28e63088e480c72781c700b2017c0e191c321e20d8c1ca827b1ca20c64965899b2312395ca8f8726872b03d436c436380ba45cc7244345889641043e14273a38607e2124c45105a63c6202ec00f038605540c18e6100ba551472d405d801e070c0ad81831cc2039c726805f0722398c0e5805d1cbe112c353405d9cba115c02e8e550506491c0798e5908564b4c8f5954080bb09cc87882e301ce3934070800f0386017472d824902ba07e473186c50722056c72e92e524be0dea02ec00f038601741ea89b51cc1017602e827381ce55cc726405d81ce3934aaa8e5d001e017472c805f008e3ab410690f108ae070c1a2918902b60554189818304e6460c728434581c2003c0e186c9013a07e202ec00f038626d41e780e71c9a555472e843700ba43c40708e610a8205e41a281f91ca21b2436686c504c652d4378869905de399404285f125e10d160738e4d1cc21504aaa8e5d079e115c139c0e704f6023c02f800f068a09a4727821521b6011401680bb00f60e5c13985e9031d0d162aa8b508167396c72880b31c9e083c1a28e6512f24624a7740b3857601740708433017a003c0e190ed1cca114472e8e63010e39a41b186a10d3245343459551062602cc86d8d9e86c7072c0ea8e4d054f0a9c724434585760b8c2288e5d1cc639a404380e10866033c0e184c11b3e00d43a7869d0396393210ec2e31cca114472e8e631cd20e14043820d00ba0384219800f0386360411b8215043a393c72982b9053e0d8c350872720321b848be92c30786165caa884c7098613249348e49068a553a1b1c0cf0386496c1afc1d503ae55f2192d4911cb10c769778e4e805f395413781752b020c4c8e1800f038602347d18e5706460c9418e8e49005e1a2c354915b02950d2607b8e4d02ea0d2413c930a86934bbc727803501ee393407d8e5f00ae034cac0826d00d609e434692f32ac2394cab587db2af90ca62b08572864f0e542b942a385ba22b20b4c3271caa1804226845702d202ec96680f51c9a367c1948e510546394c1a482bb02ea470c1898de50a490d2672a8e4d1b3e39441a48e49001e4b12175c57105090a8e1938e5508ae05a49668e4d01ea367c2268601065239441a48e49001e070c90583271caa0aec13791c30b7a115c6c091e10fbe462437782eb05464c4a1a4c3190f690ca672a826f1c9a05d405d91c325ce17ac727858f180642bc8fa91f32af905a672a8601089a070c1948e6106920d7c730805f00c201946cf819102d2) (q (ReplayFast.packedGroup 6 0x554aae815d000e02f402e8d9f001602cc86987f101fa55d4a10400b801e070c0aa800700ba002c96681948017003c0e18155000e0174012800b1ca9009602e8457001e070c0aa800705c6080c07e400b81ee0652003c05d1b3e003c0e18007005e396c0a38e5f001600942298e631cca072c0ea8e4d1c9201bc0598e6107c214ec71e406f80de002a012c02f1cb601746cf80251ca2002c0738e4903a6395c0e18065258e394c056868b22be2062073c1471cbe039c0178e5b00ca001c0128e51057601746cf8265001e070c0ad8313015a1a2c8af91e10482091c7298005011a0e4486980d11cba396416c83c31cc902b60a38e5f005e396c02e8d9f000e0094728826502d21c52005c1471cbe039c0178e5b00ca001c0128e51057601746cf82652386070c0568e53034a396401b83dd02d21a7434580870016457c72e8241089e4b1c18a8e56834b00bc72d8389005e396c1e6805d1b3e015c00391c3004a394415d802f1cb6113c72e82651cc64b9437581471cbe114c95e8e64815b051c72f80e7005e396c00380251ca20aec02e8d9f04ca470c02b80850e4e1a340b48e59071249040564169806e0f74aa64147805e559a073d55f1cca504c017d55d005d01be0ae800f0386051c1ca402f804a39440178e5f015e01746cf800704ca0aec03791c31baa0f64730800f0386548c72680b301c339240ea8e62816706040aa406f804a39440178e5f015e001c15d805d1b3e09948e1800f038601bc0ad8155062605747d240af8af202760b48e6480df001c0128e5100ba0d1a017c3bb000e009472882bb00ba367c13291c3038652c405983d7086e39940178e53011a0b6406880611c9201bc3f580570d321c9c34e868b231200140388149048101be0e9809d1cad00be0128e5100ba367c0038265296239941dd80b3005e395c16f806f013a392491d808b015d027616f81c3039a392c0458fe101a101be0128e510426021421b805d1b3e0f5c00382bb04ca470c02b800f03861a64393868b231201c4120815d02920e52017c0251ca2084c042843700ba367c1eb8007057609948e18057001e070c01786990e4e1a2c8c480710482057418d8394805f01746cf83d7000e009472882bb04ca470c00781c303a63924017824122be1a2c04e8070805f009418a8e50804b01746cf80072386009415b82dd1cca0b54729802f1cbe039c72d83d700de393c2b88e59006e09bc02e80e11b3d039e0178e5f004a0b5472982dd1cca033c02e8d9f21a639641c883631cb9038617786910de246f2037c03504d60a7c8a0806e805f00bc8d68e5a805f009416a82dd01c200bc72e80c91ef900be01282d51ca60b74732859501c2001c8e182e3005e15c460140e1804a0b5472982b7000e01746cf8e59006e0f4c07091c300ba367c12d827500de393c348829f20b1038602e8d9f1cb20f4c01282d51ca6001c07093092b06393a070c05d1b3e39641e98037004a0b74732844505aa394c04282b7000e09bc8e1805d1b3e1a741af8e62805f01741378d9e804b018c003805d1b3e070c0178e5f22e239740128e5b04de0382012c02f1cbe018c0e1844b01a2009486040e19cc600bc72f800700ba367c00781c301c20f640b48e611cca039c1af81cb03aa3934724818102a5039e15f843d010e470c02e8d9f00ae003c0e186a10e321324724955106460c4c17c40e1887a021c0178e5f000e470c02e8d9f02d2399415f80e1220a1a72070c05d1b3e003c0e1835f03ae075472b8e490362054c345815d00e100be0708e5b000e0b8c02e8d9f03864b9c727803504d60bbc34886f1272200bc129821d115900be0708e5b000e0b8c9738e4f00ba367c135803505de1a4437893911cca470c75885f101ce394c01790ae81cf0ae4124402f80c6001c171805d1b3e070c400802f0e9e3932070c007238601746cf8057001e070c9738e4f1cc600d4135843901c2399497182bf04b20c4c1af83911cba021c356839722c503860e184530689001e72a800701c20a5472840e180ba367c13380e71cbe3954003806500ba367c0e180e11c9e069c72981c7034a397404780d105a60b447328e57087643820d2c0e11c9e069c7298e550522071c0d280e71cbe001c032805d1b3e070c21a90e11cae0b4444580d0838f0b0404280e71cbe395402e8d9f00ae10cc87083bd1cc5069e0d280e71cbe3954003806500ba367c0e191db054e15c422785f11cb2397401b83dd08d903860738e5f1caa001c032829100ba367c0e180e0834b039c72f8e55000e0194148805d1b3e070c12d827f04f2393c72880e181c21a2c8af8211135a394c732845323b5038602e8d9f01c2003c0e191bf02ba059c1ca40e79caa070c003844b054639443038007089605a473281c300ca476c72982c50522069407382fc834b084c02e8d9f0386096c13f82f10486393c3dd915f006a022c3458e4b23b247c40d24007852201746cf8e5b000e069c0b486071cca0c7472882c9064a039c92b82fd1c9e096c01a820f04e6090c0e3915f1c9a1a2c8ec40e7859a394c1688e5700ba367c00781c30356099c0734325870a0dfca1d8e5c863b001c0e182a384f20b3c4564273888a23745fd82131c9e437c72941c780ba367c1ec84870a9639820d3c0071cb60a440e18e5f04e639740d38e53011a476c8e98e5100c2) (ReplayFast.packedGroup 6 0x36606c86ec86130c24a65458f86d651aa1a2c345149d15fe19c94988af7335c2948cd08a83013c890453b827204f402889928a6f07f41bd41d380b2074c350452583c24b1a286c621260d039e0738df107b20f541e88e2881cf039c28683df07b638ca286d07307c23892073c0e720e9087630f86270439095e16d8256898f18c4a5244c58a523d62261c4650983509c98944bd8aba19da236c52921f510f6294843c868f17141a3446b8e661e0222ec48b26a6058a227c5b711a1070e2db81c2889719041df8840888b13e425a444382aa45ac0ad443d86ae44da21cc19d28c910de2dc87b0884b11340054413809a47da1f8c3790c110f1e24a817b2909039e073908c87871cd4242854c877b119485143bb9aaa06745834397872e35bc2e68d74872f17042e28d6c872b35cc6bd85bf1af10356040805701aa368a1c4c44d26850e162ac85cd0afd0dfe0e581c90fb90df6926851a86c748e43ba4361822e0c2a1afc5bb0e850d262d685a705b217b21a3c7a50bed0d1627284e909b628e215bc2b71cd639b2192d26b1f5104ee02884b102750c8e181831085db0cbc19882db05d90c8616d8258863b449c4cb893285f30d5c5e042ef8f0a1dba16ac4df0a424732168c493254501a62b0806b065221ac10b804b00d10b3631e86170b010b0628b81ae857b38a42098e26857302647c042b7812239ac7ad82a91ed50a9e56d812f024e2932075c0eb014d0a8e32c87428533176498a429582fe0caa148c0df241e4762139c43f1f09094602b82650576458a124c28f0159091e101912c848b13941df93c92251090e2cd930f069509069509126843b492c1e44213a946334c6814211aa3235a2107c02b052e0a7416c91d083d7062496c41c7808a01ea0e1c4630bed06c62ee92288353183c30592a6834f115c2a941a58b6e2112094c129254d05ee014801b027105be095812715bd05b6047806305ba4eaa0b5c127160905a62948d4082cb350c2948d5482c71884314832e8297026c75e4147868229da08ec3bf0b0503fe230885e81ef390c72286611c45039e6f883dd1c6903860b68dd0815f16ec04d92ae815b16c4a18409d8c32155c1d892a9097208a49ee40718b7a0322037c5b90cb901b61478dd680d70ffc2d64069814602ec07791010531019e2149169085d0176a8c8662805f189c30f832c804b442c0b5817b239d003e21c81d70d31002e16f92de8013038c0b24007862a0d82002c42511b6006c9d040038bce17b422885ac800301740018001000e001472a80fd057e0272002c005004a3942002c001001e0b1c72b81eb0016392418c8007000a01746cf80031c9a058c06981a923d1001602e8d9f01fe01740028d9e8007001c07b8e55001639248b98001057a395c15c8e530576394400380bd2afe42ba000d55d00ba367c0008e510006001612d826f04da395472782152355000e0058e4900ba367c0b38003001639240e68e4b0012003c94740038012000472880050016392400380d300ba367c02b9163000600d48b28e4f0626039a002c00f010607aa000c05d1b3e002c724816700120004033868a8003091400380d300ba367c035802f00020012033c6a900163924007921703d500be00580e0800b091400380d3017a01746cf80570d321c9c8b1868b231200140388243077e39c2004c00b1c92001c06980bd00ba367c02b8e5703a6002472a80fb01ee397c726816300ce394418d8de5005e393a033c009004a3952004c06d00ba367c004826b04ca02bc72782151ca1002600380d300ba367c02b800b1c92395c0e980090e4e46248b786990d1601b405e806f1cb202b4728831b1b720474033806905de4afa056c06d00ba367c05680351c9e039e10a800701760962056c00b1c92395c0e9805d1b3e015c00380d3001245da037c05d1b3e00dc056400980da395c0058e49000e02dc02e8d9f001e021404380010012394c72e806f1c9e085c43c8e59015e02b434586a902ce4952057c007017601746cf825b04ca094472840ad800e034c02e8d9f001e070c0b4806b259a0df2037ce5700ba367c0058e4902ce01746cf8009001639240e9800701a60c5c037406d80da395a037c14b22a605ba036c06d0106392c00781c30355019e0058e49000e01746cf800f03864b34033406d801639240e9805d1b3e0c4c03686ad1ca901b600380d300ba367c02b800b1c92074c393916f0626003c0e180f700cf39348bd9570805f00bc34c91650d16000c344806d1cb20f5c95f402f800e03ec72f800b1c92034c02e8d9f0012052c2b890e51cb21a3c344400b800e02ec00781c302b605540178e55001639441918e572322057402e91f31b3d002e0178e550016396c00781c302b605540ae800701a601746cf826500de02bc72f83d700cd01be0178e55057601746cf82650016396c00781c302b60554aae815d0626001c0699009048e39648af868b064100be0058e5b001e070c0ad815502ba001c069805d1b3e03ec72f83d7005e395c1918e5104ce019e03880670d1500be00380f71c9a03ec72f800b1cb6003c0e1815b02aa55740ae831301a601746cf80570392009472882c71bca393c01785791cca180c2b88e592aea1a2472e868d25d219f2017c00701a601746cf82c71bca393c80485711cb10096003805d0692367a005c00f0386)))) (q (q (ReplayFast.packedGroup 6 0x3dd409f8c7f115205240f385510a9e195464188f70c8642d44b584f906c6289449e80f5027a3b42032c5bd0bb2019209fc6590caa320c7ba81f503f6321c14c813e83f7196432a8c831eea07ec0fac1491eea196430a81f50c862ee455d81ed144a09c463d812f25221d7437d8311045a162459c41f58cb23dd40fa8c85190e138415e8369027d0af632c8f750caa320c32b8c7d057a19bc30f892c857b05240f386590cb616f464087c9225107d632c8c8518f207d42528c8705de138415e42ef9eea19644a682ef181d12964b58f7485df196419c8c8683eb3dd432c836d10d614e424081490cae31f46cd853d1b3207d41be8501242649646c683910992365215ec5bd190244a496881c283eb19647ba8369181e31e46428611277216f464081c30b121ea41778b388293004c7ba86590caa320c32b8c7d11ee07d4643864324720af4642896b27721dd41b685bd029231fc36d8c79090221ac252820301e228946be88130f5e070a36dc3ff2546146c24d81aa894b1964240886b1b1d052600986591eea22a460788f70caa320c0fa8c870c8648e43ba896b216a0824512893d0292362a15ec6591eea195464181f5190e07ee2ec93b883eb19647ba88a9027f0ce460740658bee3212031c6590caa320c32b8c7d0cb6145c95183e918f21bbc20c40618cae431a02fc3ab096500ce32692d10fd9007ea648154803b0af46d540138066017c032803300be26b400e80130ca213e409f81fb1ef6017c2c4803300be26b400f806300c23b6c3fc832b06e607d20fdc03300be26b403180610b120dd41958eda80cb193c032401f80be162400f40c787a64092062c55926b9019602f899722463eba02fc05f0026007441a813924ce0314009801d106a04e40318061224a3a8c286806509aa12d44bc406580c60184032832b06aa017c17b883510490316009801d106a04e441a882f00be018c0308f7b06ee0cac36d4065906a019205bc60b0c264c02032c1fb0949017e03280c700be02dc009801d027213540fd8f7b06f620bc3fc8355224a161c7518824816f031405b854b0415017e063805f040e00ca02fc06100be06347a58032894b23ac44a40c780c2017c00e8013018e129409c8025105d031e06384a5932e00ca063c1fb018e02dc031806100be00740098139094a23ac3f98025050a028c3ff8815101e43242778766894b00740098139126612922ebc66b06f501960fd806300be0194019890112662254142805f0bae018c03094250ae2143425c493380be175c031806111d60a142b884b90a1a4492480c06500660074009899b027123ae1a087f880cb2404030805f11d60194280819080cb23ac0fd806500c6018402f8509004a1fe440782850ae2039a475c06100be23ac499880f0a0a0092499c8eb03f60194031806100be24cc073802505d61fe2499c50511d7018402f8207031907ee19f825b003e0cd40fa81fb11d520d6019820700c2017c4cb8f4b031920a6a1381c2904b20bc414883526f2209245fc26d04ce3f9a0fdc373117d007e009801f046907d649982671ea102ae0fd80ab03e926d61e98fd8935b13fc4cb499b89f6265e030805f040e064a4bcc4e909b620524bac50b0809256632b87b0928316d442b493380be3d4412f891984c637da479c48d0c3923862d885bf0bed23764968625254512f62ad84bc91b7136c87b48d184d6382a43ac6310c6a2cba34ec5a70b5a0b6401c42d785ae1a72435c86b18f2118c642486b88be1194647484187d24f7a3f6c5b70fd9066e0cd8da890332b942978af49007067493d41b3867230aa0cdc19b037206cc73c4801813600023f5c66d06e11f7e40f812f0d4d1c86041917487531aac39083a88fb742c425c47d98b8a3b7a3ebc62b0573126c24c802c8133026415c8e73082e3e423eac1131f511f4e2b08348884b19c42a784250a991f3e7d4931d0ae51f0e06684048f770c8c65247b588fe18223d6c6530cb232e23d2d0b31aca135c69d479da6d6357a3c0c4db19911dde61283bf18b51dbe7f48e9705423fba276c4ef09da2f1a3b3c0011e3e0a84793475182de04bc4eb45f39e363c842f98f1c8e9f3a24000474d976a0cdc505473f81f6121a39ed42d19ba138c5214395872e0e52395c42d223e10a2394c60301911c9e26c90f90ef60f8a392c5590c391c8e774862525511c7626f84910a423d3a38dc6370a46446238cc46510e91c5e385875726411b3e36787be8e2b118c2ff46f181e24882377c39d06511bb61ef83d11b8d1bae9b39385024e2b8a36cc0290036050216dc16305b6143236bcaa7025e304236acac5025e3262368d0f526391b3e3aa93208d9b1b340938f608d9b294c09789d882d705ac53a46c98e861df41d1845f09d64a6c2a481b910a51ad68ff873b134210c2359c6b3157a04ac4e346b3825e049c51446b1958204bc64a46ada15e096416e80c88d5323cc28b46a7a6320c42351c1e124f91a76311862926611a4e08b915c8d23124429784cc8d1b0d5c333468baa32355a344c46508c233fa342c135026e00b2212c0f908490e1631b83848cfb13643b3467988824aca331c639256918661fd91948c2f16d4a8745e9810a3b922ebc2071f190e2607d83888bab062485440b383b602ca2e7c08923ad16be12f88e08b47197c94045978c964a022c8c0811df9) (ReplayFast.packedGroup 6 0xf4c7c44f8589ce27ca7c0c0fb23f13dee6a9852f1af53dd626f84e714c53d5e24080e682cb3d5c0b24f73a5b64ee27b5cb6707de2e027b0d36f19e13d7e1478be89eb7117c68c41659ace14bc0b24f578a4205927a8c2d30bd53d3e32c92a69e971d1c676c46107463a1a670cce119d93d0e2308f1d87461c9a77ecdef07624e0c9c3804b014602f4077840d22050dbe1b786470cda0df4228840710263bd601481aa835306a48d04ee58c6613848d04ee38aae4dda76dc4ef268d3b6611482b28b03099c2c04ed785ba19ba4e3cee71bde4aa409a8137138d39e62ab857295931e9c73c42d78c462b2416b866e99eb138467a4ecb89ca332a758c55909224f1a756c6930c5539e62e087ec853f0a7c73c4a3789ca28da4e4c4e513911d462d98b1082df1d440b78a509d5711944704ea38b7e070a06cc6550b6a1d0a01dc03b01b11a4631c8690844308541104e5589c23b62349c6231ca90c7e18f86928333020c0cc44398cb210e274bc6552465090632c824085ab195c16a4e8980ae458a128c0df04a1036613480d8852309bc14842c781c6550a003c2c7000d38aea8d8e2a9d0309e48c24e7981be3b8a276c4ed29792f162dd9404818b18f406244ed978a13b42798be29ce74a5420380cd1ce3050c9094e558c52395428c44af8c560e34257953a9cdf24042a84e6d89ca136c6674e6b8c96135425a83449cd30d54a17415782ae255c24b84b49ccb1244297843883c74c140f181929cc704844934e61867211ea578c4e115e1397e0978ef88fd711343f54e5d86722ad26dfc195021a064a6d3c3011835132e2658dbf1b4e3e820b4c52f02d1396e10085509cb308140684e578ca619546384cbf8b6a2d8a3cac3050f291aa630f86a8979732fc5e185b3179532fe2da85bb197d0eee1dd8cb69cab1a8c3384e5386720d0450f4e51851e026c75549df86720d044ef4e4f86722c92701c13d000133a67278e0319d1393e2d885b91795393619c8c3a9c97026c09780009bef184c25046a98c4a1aa43364d6b819248342f184048c4f37dc6b542ed8c4e0bb2724d179086138f624b8df09c5345fc33148cd851e3cdc466859c97b316e42db8bd89c4f43240014e038b6a2f326fbc5b10b722ff2504ca6f0b6a28226fac6530caa35da6f8c233046200b26dbc8351b6d000e00180c89bd33dcc9d6499d933a47543324de586ca0caa6eac0cb01720bf26d4c61f0c4e1894176810d02aa032c0f18da89ba32c742da8b969ad735ac2da8bfe99ff136c67f4db9a9a22c826dbc6852a5936d60ff818c9b633b2c7218f991ebe3efa6d7c32b1b574bcca5c85a88bb7176c4b44da98aca094c0174c998cb23262671c36719c52b1e54b85bb158d1bc60c886f1031d11d623e847501a1368e19f8b5a86df191c1b786709b3f0a1c057484b891a14a476b9277251204840a2884a9b370d045364d8f868227b26c6cdbd065605f425a4225844a16aa6c5c4fb2345297e52f8b6c9b03063496484b89afb0d0452b4d55892618aa6a0d5390fc133fe2708b6c99c7054419543b3876612d425983ab0d090ece24a88350d0a0ecc25d4cd783fe064a669ce810969295626d84e914a933461f492949993043c0d74c858ca64e6a641c205001504a62468128990316dc4ac4c7d8b6e51f2353c48d025e1a9c2514c7b91d618aa0ddc339200d00c60dd8031037d31e620185a6981f14bc2bd4ae7851e2b9a601c2fb222d2fee19b8a428f2b0a3c3ca4bb994ca0dea573c3ef09220674888851295c7141c42e434f86aa0d3a56dc19d181d2b1617a82f101a12b060e2837a957b36d4337453b9b9a14ea55dc1db02b1007600e84179b62104420b8dae94cb0da404989ac94b317ac3394a4f89f24372198c8eb066107ee0fd8cd8949b138466c4a39a37651ca512c12f2789265e4cb867293af082406847db81da029a009c0130fb51f5e00987d68573004c15c454180261502342c0130d091496009852486c7004c1b141b1802606c243cc01310f1071600981c48017004c00549c78026494a3bac0130ee926b600995269337004ca97499780264a324bcc0131d59253600994d29267004ca5b49018026521a475c0132975228e009932e912b004c451486b80264422068c01301a100b6009802c906b004c858482f8f261e2a412c1e7038120565a98335184d204e28c949b0a35203e24c93a08fff4bf49f980a68ff3018ca47413f827e0f0c31089388fe714142aa47c986aa403a3d7c341067228423d4c02728ed1e5e0ce809b037d1d9e310923929c91b6e09787cf000116861db88fb097115a60548807009212e229ec0a9100e012c19444a5847a3642212c3ff2506146a177c0130572231401642bd8c86124c9dc896b24264a542d086a30c5507ee6718797197907d632184f9027d05260098568827f004c99284250cd90196143807080c7195430586590cb6195c7ba8c7d190605240f3813f18fe153c2a884d508ae07d4643864d0f7e1cdc03286730cda0db431086db0a32145c63c83e9083a018c01881430971018e0fa8f750cb2195c63e813f18fe05240f3855100ca19b431085190c16153c26a8c870c9a1efc39b88a908ae31ec05b81210a0a018c95d9203031901963058f750cb204fc63f814903ce153c26a81f5190e19343e286870aa2115c32a8c830cb601920fac0130cb2)) (q (ReplayFast.packedGroup 6 0x131e2dc85b7098e2a6499c8bd6a35b16f4952519ba82a2bba804d4552011465692394bf25911ffe053933f0ffd464e5e584ef17c946463018e80a31b180486592a48b5706bc0d680270b5505a60b485c502c92ec6a0c8bb10b7231b28c4c26905611ca6a8087289fb333ec04d8be8991f03249528297019e25a25ddcc8f177616dc5df4a09941216c47ec51858c02039a8c1c7a728cd46063d4821e8ceb19d414e517da67a458a8bdc0eb25fa15528bbca5d07de29228bac44d0ce545ce5488b6701362c7a12ecfed1c0e097470a517193e2118c4f24a9795362a64a2d8a9696232c4458e81c3162d45be77c8b1297ff2ffc8558bcc962b2c5458b516d994a135c64b51638bca178c0684f29860a3ca26e7c28f1d164ccc74b48298f4e20a267cc04b01492f9e5b88b5d1b9e2daa5e9cbd319f216ec5f34bd38b7216dc5e94c8f8b7616e46474b15a15a2c528afc35124de456e143915987d2483261dcbb30b7630ea56bc48d09222b5a8aac2e30f55454e58680d916853a8e5a28b3f16862d047518b3aa2a3135c686514f8c8218f46344efda5723bf27c8cf91163a16ec5b2514d808247dc0ca4cff99fe2e2c26b8b748f2b16d43ca514981960a5a8a0d2850a2d2fbe76887fd1bf61fda46dc8db14952a7654f90ad1539296606580cd06da29625f6d0b117be16dc60444c78cb62fb45f784c717a944c668590ad1a053e462dc85b716213cc62c790c89c2f385c7988f90a25b195c32c8a2aa24b0efc679512189d64a6a88bc38d0ae5444624684a6a2170ed42b9471989ea1c62884cd31077e3332882cfe3019e3cca880c52f1a9543c6126824f1fc53d7e8578f5ea1db114433650e988ca118456950e58c3e16a2870cd3109ae356a86fc5ad0b4e179486450db9ad60e2c90646c797d233ec04d8ae08d3f1b1c34f80009daf09641908ed6a1b3141409f4675852e43cc2f28674a19f006c00c85e50bc60a5c20285aca18f06b40f08670a16316ec2dc8d1880934e1c0249169014610a405e937ea153195c32c8fe500c600cc64550a58926145c28c85a50356078433950158e9e3c1a1c6c38d20293fc67f88404a12332cc765c597234131e60d885a88f87496490945ab8f8653320a4c5ab011a052463c802c91e3136c76548e191e2238283dd2a3084a4f2a4ffca01264227fa83ac5bb234141ce99f87b49bd7194c32b8d569ba713cc5eb49b59bd6374c1ee89b4a0df33ac66183ef19a9089e2b082271bf913762de88dc8253137409450678722481c2d35063819e09627c7c54b03ca24026f1cf871f1e0f4c6f14ec794e229d42e08a789b673b1c6d94ff9a42625a270ece1d20de3fe270ed0631c3a0f64833506f87be0f4470f442fa72a10ba832d2590a313d7ea8082849aa351ec6b3468b82ca1a2c2df93491aa134e669b8f5f192d34b669c93691a59083e2b3820f1f69416605d80bd0bd9410614080e69a7334f49af8d389c8339041ea83e11c71390672083d92121352e32991e28d17352c34550378ca6195c62c4dd99bb2031a813c4030572145a812c5ad11ee169a5c7d0a5171d407605b81a8a03335cc2948d5a9c4741bc71183d720d50ade6d28167056d405e1e692410722033c112500992f253327fcce2307a641aa7f8c5e30ce53fbe7f291a09fd3195c32c8c9e9fcb195c32c8c9c80bb168c02e495192a2257426b898a9fc70a5c0014e7d85e239f21a3c637068d3ed61fe85ac9f27344c0578afa9a9705a42908d4a8d1705a46ae421184221484345492988ca24a27c2c9e50b764d1a704c28f15851cfe7c6873e925324a413682671fc537ee4928267099524a66fd825f1c111afe58f86bf16cd229649488a49d8f3e147634f8d819e02f417e426184c224927a0cf6b17313bfe77f8f8d07a60f748344effa0ca38741eb90629ddf1a5c49283d30d8e000477f81b51ddd3cce4b483489e630f741eb904e9e033d047998f309dff3bfc1e98f009bbf377c22f846516c9377e5c4846116c113de27b89f309e627aa27bc4f709ea2e2a0d1cf930346377a5c7ccef1986118c66e426183360984265499d933a47542e28b8e9f1b387c1e78e209f0b0f841eb8ebe9bbb0e4496d92a4931b26344a780c89bb30c646ec8f8d1bb93dd68c98c0c9c1729742978a789bbb37746ed473d9c161cf27b0c4b31dce20d2709c0c704c63e6470a8e17079e384a73ecfaf06f538b62728f8499c33d846704e0ba85a3dd2344c1650a5e1a22702ce0707a238126fec32912f24832494c9291c120f7c812492987c20f6c702491f84be383248dce2d206e38da47bc2d9052d16ae2d485ab011e0522468c8d11f6a37f41328ff091a3405c4688fe4914b3fa4705484f9252246c47b88a5109e39f448f4fe9a04e0f7481a4fe781ae45627f0cfe11c120f547034fe187b20f848164e199fc2098c1338e189fc3382c13790169f7f3efc7054f799fc20c6418a8f789fc33d9480e4fdf9c1640bc1eb903487374b6c1cd4c0fa93a4d3c69b40c7818e303a7ecca6f0b72281a7dfd02707a640ba7d7c0bb0196082a7d2c5590b7e24824fecbbb17aa2a645e9952913f93e8e137826d04ce3f7a607cfa31c1115ee607857b0a42337a7d1ce05079e381a7d0cde31c7213247234f9984ce031e06383dd07ae408a063c0c720593e4670983cf1c293d866738f6083f303740fc4f8d87ba) (q (ReplayFast.packedGroup 6 0x236a61dc56106524cf401c8c9d0b0e30ea64ec0390c96163429e856106524cf4a8b8dab21ea5334394900926c6011c645836506ea43cc1b380c92ada0342645c37b0656081c1008154987722a4a2a90f119164412611cc2318752ffe32b865918252cee6548c9d194632dc2e68ede8b1f163c14d4b398b762ffa4efcb3f16762ce48558b40807300e44ef833920fa0ce401c8cbf067e29f45988b2f10ea04bc2ac8b23091a3be43f7875299ef46241594cbf93be0ce401c83290da2201c19f8a7d164e392c5854c4789ca2d32541ca8315020e8c8e44c318c961632611c5b90b6e2e9a60cc33f28812f5e5648ac10e852b6e2ec80c89583196459f49df8072277c19f8339165a2c9c58585bb1646196477247d98fb22b023a8c5b70b722f5a32dc65b0ea22c6a32dc65b15b5120ea368561065224548c686010906484c06480bb0356009c14b4adb86be32fa564d4df162d296e587835f1695277e01c833f2a4a277a0ddc0f300fa4b2403c84fb026e12ea0d3c209036104fe32c8b488073161c52d864b183206ec60c8a5b00724df427781b28073306401c8bdb14b604fc26a8ac900c60ce432e8c2f18522aa460f8c21174a1b0c2e08f9f2626079c0d34ac989de523419c8743189a30c45648c46827f135409f8adb067230c42778c1e95b7139419c847b18463084554848f15b642ea65dccf7083d296e2c38c191976296c19c8cbd98be13cc6154a5b9976306426a80391afe39345ed8d4d0f6e0ce43a38c6d156a2ecc6158c5514b6026c1f783db083932ee60c803917b632ec6838d011832135401c8bdb1976341c65e8dd390ba264c1d78e729a0f13546838d7f892624e44c994232529341ea038d0706721d0c3f084e5185e50746114d07867213946144cbb983232ec5724d01a7d213cca4a4cbd997a19543db87911a020fbc41f833918b613cc6134d018672313c2798c22997b0ce462e84f3185132ee60c84d500722f6c09f8d071a021ee473084e5197632f47588c1e9a0f398432a87b70f220ce42728c2328c2309a646c3391cad306660c8c8d0c9a44a431a8c36991b1efc01c8bdb0e860a8c32a8c8c983318cc326803917b61efc15191a906723062662cdf517b6468252dc41f1d0e0fbc22b8c551b16296a5eec4fb17b305ec7394bd586ea19ca0fdc5f90bfe2f542de85c5254a0fa40fd84f308c2341a5eac5f90bfe16f495283e9178613cc4248cc49787337c2308d0e8fb316dc2dc8dd317850cee3258bdc843f194c32b91bf00c5057e2db85b917b22f545eb87d917c100e62b0832920ce161c325815f0c92087c19d803928721404a5787bf0f821d5487a945509020e744dd830b077218ac023848b0e6e12845e987b0807315842498d55098e032c01c8002898f49f428c433b8b0e057c10f856106520ceca2a910486771584572864b295e1efc3b58f33019e000c85780cd0c9218cc6509187007212aca708f7923422eec2638c3a843f057c2c383290ac24cf410f94550d5a0cec645cfe3204e0bc4023828486770ca410f945502be161c2b09104843f192c0af86490b0e0ca42b0833b09261a74200821f15a63204064910d21ae0dea640d2eb228654041bd421f843e1ab219dc5611e66470c54c833b254a432c2a6433b889a15320afc5870c96057c26a833b287204fc867433b82be0cec572c339214d2b0666085bb23790cee19484d50b0e04fc86d90af2199089e27284e91481057e194833b02be515487a8227019205240238f5e844f161c325933d06520cec0af94550d5a2b04240850121ea18cc2b09067073a179432687bf0eaa0c2c14b8227008e1cdc8d090f717a51cde39b8062958343648139141040e011c2008551050a03ec958415f8676161c194864b076e124c94a840102be2b9406490af15c62b04569c37915a60a1487384b495c72b8c09c8027052e43cc73e4ae5a52a10041db8a9d158225660fe895895a70de4900828495832afc8e78493096241940c94abf850601cc5dc4a9d95c6373409c4959840645f20afc4930ac24cf4349862b02be474c33585511f3a2b020afc0c90ce6057c852433b8676433a39bcd7f1b2e0f5c6cc433b86520ebc86d90af0c66161c86691db0c9a1efc3e0876b1fe21cdc19d92a507d22a7431185bb20ea2564555c659157d188e56890ad15a50cee86d858f052e009c8ae836d075e188c2de932d22fa12ac1238ae513960cec5554ae58c9a1f1434387c115ca46d47f74ae58386320457247378652436c2c78297004e0ebc7f886330c9a1efc39b81af0c4615841ce853d21524a941f48e7f0cae196c32c80631fca51c464550a98cd64cb425784ab0d493fc63198ff1254a16f48548e7f8c6619348d087bf17761dac26391b48b5f39fc0cd84cb0b5e1b4c00351db86520dd41bc8ff1050a4a94078917d03fa427a866c329076e0ebc2c391d706e60dd414285512a4a43328ebcff1254a178c8e9837b05ea4ac28e9c201041245f2813d455204e0ee28e7c7c3031908160ff82050361472654390211509470e7999105019e088c00146238c52188c2b0869d1ad610140678038998333042798d0aa37f13cc6a351bd97ee13cc5e6492d87fe24b41a49059236f11343954ccb9a5e0efc6654df79bee1d0a867c3290ac2515487a8c8f0bca433c14b8dfca35b0fa48d651b5867230ea54cc4ab2955) (ReplayFast.packedGroup 6 0x344671815103fa09dc0c947cd84f236f425947c3a9224ffc22a4227875e12ca0d8c0a5041a04cc311814905c6089c3ec8653067e1f0c0d88b5709e62e22113c14906f200e4052820d09aa13c40a483730906181c3019247075e52440c9819502a239cc3c093e108aa21aa099c4f102920b8c10684d5014a549409982f71afe2f6ca0389d7044e1eac49f846119c104ce10684d502663e042a64133841a135409941b18b821eaa0a4c20d029250b4106814909aa02948bd8cb309d227ec4eb85bb013606c42c382270cba1b0c3e6931309ca33823e6c5e709aa115c230855519c2079c74d830f0381196e10088d8836305241068039014a13c426a89fb09d2275c04d85bb1966087c1ce854d08ae214a0a4c4f1041a13540528039121e549465986230fb206c42c384810bce057c0b4878106aa0deca7882030292093c0688455043a52442b941b18c9616341068039014a13c4a9284d50fb2188c65981b1252a196c3e68355046e36341bd47d989c2139466f47cd8e860cfc3c587c3070a2d4c2798b848f8713845c3478189ca213a32dc7cd09ca15ea311cd0909e62f2a278c0a5041a464c3258cb309e250e42c3820d09aa02949d88a3f14aa1e042e093a3262513c6325820d2872083426a93b109e116be08887ce82670de409944838ae625bc01741db83b60caa158c32b060e094a14ac5b526c1087e2b98da92a6d083601c88a9041a02945ed9090841b00e445480a50b0e32cc2cb864d0f7e1d0c0fdc33f0cb506c69b195048293073c14240fda266465206ac3691579029607e80390ac2052419480a509aa50b40d89247052a22a410f950305c60e7406a8003050e1f643a187b70f4e1b9c3a381fb237a3304158809b15e1035601c856102920ca407e80a5285a13540d89247052a22a4833950305c60e742c3918d0c06169c0648e8107d225a41438433052e083406a8299067e2d245c188031525035610f942d02ba0cfc24187430f721edc39787690e0e1b9c4ef8b15242a4ca41ac835b056203542d78e410af6391a2d7c6611c6e38fc70680db15b1120e2708ac8852b057c1bc9446836303f401c856102920ca405284d5285a243c0af88a9043e06c42c38f33019e000c14390f1050a073c1aa87d90f721c1c90a816909c2329a0b4c597243605a43e641cf852a0dea0d8c03901fa0ca40a4933d0ac20294a1684d5121e057c4548597043e0e74325858d231a245430494f3036216f42d6837b050e0d540e782990f720cfc383921516910a6619f8db8839f19943f087e3067e1c24398921513bd057e2498e2b0a31029624180390ac20ca407e839d014a161c4548f33019e000c14385970c9a1ef485b87c50e661efc3b587090b5e057c5dd829924ea0fa41dd92a50b7a073a2d7cca11d950a660af91310b762ce45fb41cf8b2e19343de90b70f8a1a1c85c81650af6057c34485f6814b1f0c3258329029216344e4837906e612c407e8039053215841d783b70b2e19343e287330f7e1c2424186030b4e029474085ab01920a1c1f4839d067e277c93a9215039e188c2d78a928c471dac58a934717ae16ec311933916bd272607e80390c960ca40a4858d053215841db85970c9a1f1439987bf0ed61c2424190670f86491c30185a7014a3284064828707d246341ce833f162a277c93a921506aa27245c1819d152527267fa934714b60ab46d947c38ac20ca432581490b1a120ca7985ad25e64634304891500720ebc99e83b711d603f4a6180270f862724779850702723d524e4c90f03611f0e01c864b0652163414c85610b2e120ca7985ad050e03f41ce837b06aa19343df87c50e121ccc90a833f13bd120e3258039267a0ca42b080fd02920edc1d788eb0906161c6aa864709262724a81827900061f0c6718ae29393191c87882850f8602e4487909e8f87146492c81ab0656009c1b28a368907052401c864b0b1a120c1b986031d021f0a241c64b065205241db80fd153a1584325832902920ebc99e8039076e23ac249858d122a3554323862d01fa0e7448781b10a320dec0cb848306aa18242de87a10c9a1efc3e287090e66403c6448cad192642ac6534363a55644a46cd414986522724a2a8587267a00e4605814905ea30ec323836298771584a818fe29817161c19494550ac2433c8824149865243d4a2a8c0b008e37f447b81489817272401c83290ac2161ca2a8285049e22a47f14ad3879636f24e4c64b01fa50e44e44a378fae191c7f149c986521b4407e90f528aa0e742b0933d0072192c2c68dab053240243948047122a272428488d12a42539c95587bf0eaa0d0440f89c09393338c0d88501032906c68e28203036113a627489c893af13a451b44f1aa4213c4277900a91b716ec2db8c0a81fb1584194933d007230ec1d783b711d603f42c389d70926355432390f115a6236c2c3856100720ca41db933d075e23ac6aa864711b20dec1b28fe3004e21a24ebc58706520ebc2b08ca321e23ccc88289d7019a009c1b995252865328e1b491d693af43c47998285017a549484f48db86e61f0e3e1832a81fb30ec19480390c96163429e8561267a236c8c695112492245407e820113ad236e46d8c9d8c0e492246dc91501fa08044538209036306c430440fd91b20dec1b280d108fe362c39d80fc89535484a7392ab0f7e1d5481084a90256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37441aa8cb32246243c322827109aa0e742b58309035608dc28c848b071a301c97c874316ee34b469e918317d50836590820d173d0e361ce838d1d22189c25086370ea642dc9709349223214a43ce438d99664be431c8d2d243508de891856b073a32cc322827109aa0e3463d8d2a83633744891890f0c8a06c4263832f065a08dc0c0896f1ec5131e31484c6846f448c2b5839d1966191413884d5065e0cb43158181046e3d8c24582e30f9a301c97c85cf1a791f363e68e9119d2189c25087590ea61e3c85b8385178637f46af4bc38b722ff23e6ccb317864be43e886391a5a1d6c3e64bc39966173e97c87431a5a4c420d8cdd11966448c487864504e2135484d837b05c6120c7c6873f073a173c5ed907d02661ee43d38769036233f449f93d704262f0a2e7cc7b1186173c196509b8c8a09c48918dd1196613540c08169065e15cc63d839d1a572f6c83e81330f721e9c3b481b1287a33f66968cfd038634aa83ec7d10eb643dc68fc6391a5a347c6a54dd18c8a09c419485611b5e0d947f18309060e515449691169b5f448c2b08645005e06047588dae843f162410f4c819ba216e42d88b1a98f70eb41da88ea843f448c281821f224615ac63d402f8c8a0dec7c690d71d0200bc6de8c8098f719141db84ab075e31ea7d1cfa3224504a60948b749d8b0fbc762490f9baa243a607cc0f19622c0456c8d36a0eb1fa43334f6f860618e4329819d0922467c99c85bd0eda1dcc3c687110aae3dba833cb01025e34da832cd31025e2bea726ca9116ea33fc72650278ca618546b48d3f1612135c353501d825e2dd2804cbe9025e2a8a7faccb51fe32c1421c8d529fdf0a8c9884e65867a29d2521c33d1485328e19e8a6296d7328c5b58a85167a39945bb4fed867a291a663d21f22721b7c19780cb02a904fe329813e885f10bc2404acb959631fc56c8cc686131914013825306110ac632282b1065d3eb60ce8fac9bff3fcc1378dfe9e3704f41878f0980021d3c1548f1a9b773c241378dba8fbf279c3ef89c09b8309a41368dc09fa322fc6ff4fa39f5e0dd40edc6451d62094c0ed8f329d63009c1838eb09be7380448ccfa3123237ca700c26904be09b47004c8596c232145b4402f86e616a4740802e9c1f030c060808f011a383a7e5c19d201d3f1e05e83f9236e08927a3c8a904223d1a7dac34322ce45827d5cfd11f8e3eac8a28fca9f3b15ec0b28eef21d224fa7b0c6530cb2329a7afc0cd019617b411284050056159c7f14f5ba20a12e27aac21109022e3c39e850721353ccea5494329deb0804a4543f787ee0df276fc0bd07f211cc3954e5b89f2448a46cc37b11b2396a758c0b3065d3ab632c8655145d3aae32286250c523bca74dc3030e3939fe31c91009cfb17146a54e61840e2b149228e5b8aa20d944804e57a74a146a726c48d273d32663298c989c97194ca8a4d419a82198a3bcc7791d55391e1f492089c8312349ed4e2b8ca617149894e0d891a18f430e4dfd89d618dc1df85291cf537de1ff869c9b73194c2e28e288ef31de40624da789d61234294911a8f9b1f3469385291a95335e0a88cd69a1300dc8ec4b8f971e35947ad8cee932344946b949659a1a324456a93391a09240e1df8d1291ff3524689845f05a92076689901927e23392406c0bf011e0df43fbcd09068223fc40e880d1cca1fda42dc8ff09c2240c4b2885b1cca26426c6c33f06822772623c33f188d33d61688cf499a72b149224979867e45bc589812f14f5093658e8d8d162d057e42e81350926334c4c9815f252a338c126897897fb2ff4a318bf49b3703ec068847705f9363e1fc82249b1b18cc8974c4789b6311a6bfc33f1b1d354602092211a9b03d42184a4d89ca2932684c341106d26066be9093130240e21d5c1511b690e6e1d591d107fa0e6a106cb95041a2d22683cdd506f534068b190e299eb13ec6c5939925292bc6578837a998313743d04cbf91661dd2555c657155532b623d8c709953396c1be41a78402069a651c6530cae2e0a64ac3031b4d166629785988d9f1b3c9554c9389261aa47564c898ca61ec261dc33f06722c9a605c33f29012fde19f8b8497c30ce4507417382f205cc0e04bd7825e40725ddc4db19e92d7e2488438848b17141224b3985ea0bc406884851cb52c5607a84849623009c14e4af185ea0bc404980d095c70cfc44d4ad986061a9a564c49311892af61d88f6085af088c16b4a9d8ace3ed202fc49500bd212e31c884a919b16d446647218cae519221ec63908791c7632b871c85df4c9417741cd839a1c823e9c0cf0fa5131631c84c4848b18cc122453b8a76217252dc20306f5295677a93a0947f4ea43364a3786020c0c591459989221662464c8c916e127ee97e80eb0aa1277e27993f093932c7458c85c51621241e8dd890691b713bc1d1860a911f236c5f0484f8fda51c42de888e8f9b43dc69e4781877e3afa311c993124e1a1428345db8ac216b42ed80c88c17188c3df864d0c16514a311c7551bed13c632c865519290eee24687ee85db04f432a8add1b1109de69684ef19c109767f6825d1bf108361248b9a83630eec6a841698c4a0bb20a4c141032904ce5ed8742807300e445480a5841a04cca1680a5041a04cc31184f10292135401c81b105ee0bd417884810bce1f643298dd30f0205a41aa87cd0f86) (ReplayFast.packedGroup 6 0x37ac44980610b6a2e647b78b4680c3124431c8523273644dc6a58061039207bc165926c89ef13dc4f9912b03da049c3be86bb224e2d1a22cc4df000a00243ce800500121c14189815d06861c0c37e84590b0e05744d789b32162500c6b7839b03e234ea22ccdeb08b20bdc108866888b31d0c3f0877d135e26cc6a98b050a4624146b791cd03de07a431b871b08b21a641658d4a8cd31d0c7db91cd0fc2079c22b86688e0b0014004884b0e061c1440c8509111f1b3409e8f46909713d42c38a749033161c858850706611c16382879d8b0e35ea382cdeb0e0a1d462c38d528e0b1d0c3f0877d0a4624148e681e708ae19a417b8a7522562c12334c37b06aa44dc334860f0b7a4ef47fa47038b0e3022380c9c700711ba6652943915b11a3e19e8a0a849b124c12640098012001434746dd84b61632347c25b0be21632345c5b928950e8695587bf0f261c241d0468999824a8c035835515a5184e28383311326119e2b88038874317044664009801200141d08b8b162e16e431984e5158246821d0c00908ce0e822c8d3471aba329c3188eea88cf17c43198005068216443a894150b72119c5fa8a030c9a1efc3aa839b17c6397c54f439b8ac20ec44e3944f046620d4009839b0d0916462c88501287222a49a385971aba46841df86551b2e37746b145918be216443458f610b2e13948d04591915216443a186530cae351a2c8c7e10f7e17c42cb864d09aa29343ec83311c561a2469a43a1801200145fc85b90b2250e469488a9091a26244c283131ad2194c31c8d5b25f24efc9ce8e41074e0e841a181250aba1c122c8c5910be2124c309868b8c8e026406a46138be235a43298d5b0e861ec471583bf0f161bdc5c7809d1d6d16464548d69042218e473e8d5a849b4f8ca0540099152164400485f10c2616e49e885290499184e0048591027e3b922ffd4e71afa43ea2c8c00908ca001458f85b909be392c4548ba0898f0ec4a2786190c450026454800888cf135419884ec87e74aac3e2868707e64de21f6c4651c55002623285f1001213cc2cb912f0c9a1efc3e287c70d0e1e0c2a481e707da16e42948c07111e2fcc217c56112590fce2e28355285e17f21f6c5f70bfe16f4171837b06ca1d0c6598ca101922374864803880130fb40ae8465000a0c4c1a186ff0e021ce400485b909be119a004c4df08ca10bc26390191c5644943bc852b0a4e35e40048d3f0e4e377428083a107460fcc68e83ff210d00264dc89bd085e17c4249929507224a8c2408d1d1b2a31f49898009127d131e2a191cd0efe194c3098763223635ca1f6c465000a1cf41f685b908ce165c99d8a0c88cf303410a8c0087db001439e846507da0d041b187bf0f8a1f1c15186870f0617fc2a482e303ce0dec1aa8a2d068e28d21f6c0050e7a141c1f684670ca651746b991251bba365a233c73d08ca473480c8e2b14f24efc69f442f842237ac8e643ed8e7a141c23285f1066212047aa8d9913260e74a48908d12063344424433180be1c8c71e8ee8855f16e42e282ae83e313ac294867d1b4e3d343f387610ec6119c22c86630cce1d543bf85d32522151409781f0856b16e4157d2fb28cd085629481b084270a3c824420d8c7a37d46bb85591c8106c62a192791a69040e2e290fe81af08546d54099892615846aa8ac90b4223aa017d3550b7205ba00ec3731baa3cca002c585115206c43ce801d0b1215c42b691352246191413884d5005e44e41b290c90006035c89c8355226a0f24487926b03560dcc7d4868b031a026490c8ce9180e127470984570a3600146fd84c52335035e0228183066102661aa83c9031a4864245849d0132384c22b851b07d200146fd80d715de2bd48a58aec81af32cc2628aa528962c1a04cccb319c20264567939f199d00be00e91230b1244d41e48571121e49ac322827102ba08a426a864b06260dec01781ab05c64bbc96b8f8d0e7e09f48bc8fa919664f346de85910862131c36e8bdb042637ec106842f0206347c06b884a82072c0c5838acf0ef22bf206bcad717b6347c3dc87b10cba4a9c3b487570dd22a5c15782b50586040c06b923f260607c45688ae907da4262217cacb10323e6448d420d936a0834565421386863e7438187b90f623eac34787690eae22fc5418be6803b162489186450302007498a83691d6252e419540998c72486a00ed1230c8a1624935924f23da060410181e7226a0f242b8827102ba08a426a864b06260dd419983791b5e058c19782b1085e179c28c82ff019e230c2068099041a2b2c70b826f003a246c7d08d0f0cc23bfa106cbdb196608347db81650af6512c5f9420da0363edc291821281332f6c642820d1f6a026245fc9251a121a7a3cec79d036216242b8856d2246140c32287cd22723bcc75590ef09711f361bd8dd525de3cca3cec5891f45066e0cd825f099508365ed8cb30e861ee43d387070f123a8c106835113920a3c5aa8b631d662e1a345ccb319021edc3dc8791216e083431c899d2435173ea2a8fe2871b37fc13682691c3506c62c281b086133f4445f891e846f37046dd41b18362087e1b4896a8363448c3228589043e374465981b106aa0dcc11b85730c4a155c2b2816929ba49640c185191be632041848b8316922e345ca8e9b16b50c2631c87b9226e486c85b868a846f162410f81b106ca)) (q (ReplayFast.packedGroup 6 0xab63aa833f12f20f3c2da82ac861b0014280805d0ac21a242c994e682a300140858501024604b402e84f3061a0544201430d8b2e19343df8ca10e860d3c1868229079f1d5419f897922a616d41818b710d4e2a321a7d3d10b6a4dea186c5970c9a1efc3aa833f12f214a42da9005055b0c3c464415180ba04b409180050216140427985970c9a1efc6508743079e1ef485b876b0eaa377419f82ad064a1bc4a6c815107d20fe41a742ad867e13cc194839d076a4634a6384f312f214a4186900505f6491c15680a31b650f3e27984a91afa17fc14a83cf03f73774849410b800a04b402e81fb09260ecc01c926b27c610340858868881b141c09c885c8767124c77492a30b56141a0fdc05d09e6048c2cb864d0f7e04b465091a1076607ec201c05d007244d41e480050ac2206406b820c876701740968ca10b2e13cc8d083b107663bf414a89c7026e44d40339387081a02f489e4295852a36321d9c3b1025a048c002805d09e6165c32687bd216e1efc3b585611bba0ca406b8d5129b20fa41fc820d19c61c6c1a7c86b061a42b45c1430d8a5211b49da8994841b539c28389811afd04b62c38123824600142c641238012017427986330c9a1efc3848005024604b41868501041a37741968039090215c4820420d89e618cc32687c7041a34bc33e8d70841b13cc1a78d3d180e08321a7c4f30c6619343e393470cfa3a42196c56100d60ffc95182870a361884314819721e21a24196834f196d0c3631984c7007208cc1188cc502cb158494a8403005a43c47f1814f1bc904b627986330c9a1f1c309812c8247002402e84f30c6619343e387830f7a1d7c85b87bf0eaa1bd4002816513be048c166830d0a02150c22b83b321260e44214d49108510ece66583cf21ed0b361668d10861b0ec44e3839b289e08a4119801302420c8c59d8cae859b346ca598d02824713cc319864d0f8e1e0c0b289df0a0e048c198812d868229dc33e8a5082470d04523405d9152017400280091aca2bcc5fc81230b0e2e2c651822d025a1ba4694412d9ab60efc6b4863917f232940968d610b6a1734147855926ca20bc2cd412d89262fe45c5822d15e615846ee92a30a7a1684686810b0136146474a926b0355048e02e80051a8a124410880091aca35a431c8af30ca62fe44c489851ab60efc2c38b8b045a3294181819d0a221db43b986f70ec61e3438887bb09a6156c2ae900f024604b433f890c80c3156474b405d91520014030833d061a0b34a1c83b30a02017412d8581045a409c3408593181e16d434c8b091a7e2b6465c46998e861f443f085290cfa4f646984681867a1a0468e8d731a7e117c1d191250e4d1a0627b8945128633ec0f88d128b271584951806900d623741ff849b076a4c7497982d9229a338c23a842c8b03303445c88b717d207c460043b394f220b44188a5303e229aa166c00500c20cf402e825b09260ecc16685930b56374c26a868128362c2468e8d73298a35e431e83bf08be026c2ac8cf70dca1cc43c2858107cd1a06a0d87ad0e861df43f0881d0a524fc49ec8d168b57124c4e38efd27c6042c7384593980a3034294863918024f644679364859b0014030833d061a017424983b304b6158456492a30b420f2429e82cd045a042c90981ab24b2050c013926b124e36ac195872921e62464899876f08be240c68e85290b25042e05c815106ce07f429b8ce300f23604085896e8b27484c0d5926b20010b366068c0117be137c29483bf08be4fc43bf87310ec61e141f3826705990ece3478a790a0e3ba427b8a48861b018400286dc80bb22a435d806100ba098e13180050a0250e4447825b04220ecc18688192009098e00285012872223c1088263061b096ca1c85010422535c6f583b30d324014607832529f616d47a3904d061a0a3c36a85a30f72352c2c9868087670844134826d04be417c7218f5d2071098e2b0825b0766035ca6c8ce320720fe4131886b20bd0ece802826904be417c8c8903880bb137c03086bb000a084438283b31bd60174a0d87b9239a1da422f896480bb158403086bb000a084438283b304b62064194805d075e30346ab8b09197216ac1168fac9033158489a94d901ae101467180cf017a1e768648c7880bb168c12d8329076e176c8c692f30612491c03c80f10c120dec2de835500ba3d643f0845f0ed625921d9c25b0762271c6a8913507921e7438d84d50766461410b80c88f3b096c4e391350762354477e9387026e46bc91e91691c251c6e2b6825b113e035c1fc8ce310d6384c70c860108fa11d4064836512660dea382c33d04b61a3c39e850714f208b480281c709ee390c524826f04ce0ec482f896f20711aee00280091aa635ec2918491160a32d47b794031fe10186454806089bb120484644598b5e3cea030c061000a116458f86bb09b91bf62b08df68d9316ec36444dd96ea2e843298e4d09ee19f42da8b670fce2e6426e86628d7700140308ba1163e14a427b8b671726124c5d092a31732145c2da884089ef137c2dd845f1c95116603084f7000a00242c384588d332fa45518ad9178119a6a6090c288b350e46bd84591a76194c33e87e70fa2198c26e940289ef137c0028061098e00242c384599af62e3c5f68e4a80c322a40028459163e2a445d08b810a460c4c27b815d06861bf426f8ba11702) (q (ReplayFast.packedGroup 6 0x5bc9aa802f0dd60a9c17386530b8a1eaa0b0d1230a9603ac8f6820122d6396c09e84d50b0a19147c881db226a49ac2b68571003e0f24059924f06ea18a418383b305623ccc28c8dab019e0b749799263054205bc37582a716d638ac2e28a251bc611840b089e485430fd40008f010542385c5a541db81d6448c8f684d50b0a19141ba8f3303b63ac497994b9019e0f141d983f11e3636940b786eb054e05c42e289e3077e400a00ec0050b0a02b41e7801d11b1007e9358cc6803b37548b5864506e6007416791cb003e0ac21fac5f323aa3c821e7d1230c8a152c1ba83cf1d6208d4029833308610f3e891854b040245ac3228375079e3ccc0ed8eb108624bcca5c80cf076a31ec2b580c90fae230a1f8d123027a19141ba8f3325e60f3c3a78f1b1e0d0f3e20991f70ae6005c0598168876704f45878b1326aa2c7458c8b0d077e123479c8f250bea3d3a1c9c47906ff069c1f8435d850215ca165cce518020b2c6898afb1e961d621a7c39107920e4c28b43438d2243ac69a432d87221fc421440ad8b0e02b209dc5050d9a0d1409e813a861b04e48dc802702450a7645393e6852b0a5450540ad800a096c18980ad02ba0d0c37f8739053907ae3d681ea853b45aca9288a90f5a0a745f6830d19de30245828d7b1ade346469d8cb50c720efc1d184d928b60c0c73d8e0d0eb214bc29985590ab61d1c1fa841e861b0c346798d3f1a3a26447a1430d8b461f443ad82cb0b8a05d2165cce51a62516c689429da2d622a43d6816b03d70e5414e940303d50a761ca87ad1ae634fc65c8d7913224a0424683030427156449041eb8b4605d46048d6f1aea34ec65a8559051e123418192f50f0d05d610387b724361a1c1aa8551248a115c97f416b9152158476f90f119c63982056c005115216240568505068a04f4366813b0ac2377479d910902d62fb476f892d0692535c1f484a30ea61da40ba85b90ea23dec9fb41759eea4fdc5f8416b827a0d1428286cd0276377479d91091b120d149ce413b872a179c7a440ad800a02b42c48bed0196500a056c0051152084c4fd8589015a35ec6798c0d14f235cc5848d1d077e139c0938461013600040bd83c91d7e3af42a581eb1d1e05d46d640ad9152084c4fd8589015a33bc6048a75160a05ac6b78d19077e139c04d800102f60f2475f813b053a0e542f38ec2853b1584194944f1be2043409140ad8b12168c329825b06261edc3c787910d0e0a7416583951a96486c0eb80ad19ca1fb468940ad815a33ac46a8d16859716242b090f10ac2194c3db86870e8e197437d82cb19ca29ac57d8cab1a26213c093832305330e7414c42cb8ca61ee485b87b70d0e171471593490bf2115c1aa82e30aa20cac6de865b02aa261c0be802724263d6a14ecbcf17be235460042138b1222a41d883c7289e1eb41e480cb1dfa0e542f3829d059633bc6048d6f196a35d41df8212859722cc89e843108ae4c4a065c3b1289e22a42b083291fc6048c11980cb23722532156c33f06823e1214cc22906510a56524813d0d9a029c40089d88517197437d820d864628ca0afc68f163d054632b8521089d04fe11686a6825b08b456c40e5814a39942dc868e814b2e742dc8b1e80132e8419e8a78800b22a4004812d01ca51242708da3281a16f4294813f000a018c772815121f6057c22b860905e60a2c064820d21920292145d44900c63b9431984e10c9a098e15687be841b0bcc7408d8f19c621aa0afc4e1281a14a487d85bd08ae18240af80a517964b5c064415f938e0ec472441518c66138432687bd0ebe42dca738295281a14a433390fb0ac237742de835508ae032422e951125e6432410692a3007104fe454815101cb0024031812d000a2d6466e8bcf126a24c4521822d027e17c44548ce5250233cc5668529051633ac0af82630a0250e42c980e50b76330a145c5cd0b6a352a0afccdd19e62b345ac822d00c6057c66185bb1c520194057415f99ba33cc56683b3190e3dbc66a40e58a52352c89b91cd273616f42e885d3039203940648d9f238d04fe0048005179e04b45ac822d00c633bc17385b90e8642fc3db87a7050e1b9c643861719d603242de85f8825b161c09640ad870a02b409f86d323c104b6145812d001200141a08a3b19b2336c454815e835304bc0d4415f99be17143188bc70b724d1c6a584d52872057c2bd428b9152161c0968151801205420b2c64d0f8a1a1c470415180c6165c0a887d919e251445e841518b2e054403184e10a523b943ee90b9091243ec2dc85bb05960dfc072843b125624bc8e34151979a4cd45e4412d801200140968cdc827f0924056828b06b904b62c388a9000a00246798cef19ca2f3c2dc8db8824743c46f28fe282175174a0187430fc20e54331805d9af253140308d7280130174085800909ca00144548bf70c66193409187bf0eaa0cfc5b68e5f1511048e19f86330c9a1ef43af8b17171a52cc5bc83b316c216ec2c840098b0e042c02e8009068229844548d671ab218c427291290f7e1f143de87090eaa1e3c3af93652966357c6a1832d0072342c119823128b60594693410b9152042a001c5610005042e02e84f30b2e19343e387bf025a042c091813f05321d5419f89790b7619f45ae413fa3420cfc09f412382a2048c02e812d021613cc2cb864d0f7e0c346598743069e) (ReplayFast.packedGroup 6 0x161c45a85890266053c406813a829f005405a80770182030c05f88b11dce12142a8837704ea051e044808d007220cc15b88ba8267005405a80770182030c05f88b10a0e1cf40128833106e20ac9bc882682530b7c064412395c2442469c8fd91d5103965ac8b9322e638b43c040cb80964e1a063c4d90b8a12341df863d21ee39ec39387590ea614d423487330f1e42dc3af83e5023a4d249b684d0816711947a640ad8a46447499040ab8b624e7a03ec5bd023901ee67284d91a61007e2908f4c803b0ec4281400989f636dc41a8226800f13ec198400580fa01ec0048005015a00740598007188e01f40048039000a01ec059832524d608a410392ab268e1efc37a8755003e09f41d5886b0356395c40c8be5067e186c0978a82803f49140728355123a1ed2003c07d0012007401c8005015a01ec45480b3064a44d41e493b324d6081c0ae93d11b464e0400f83e929b2032c179827d25de0eac0d58d9b0a720dcc2b889b5018e3bbc77f80ab03921c4c00340cb915241cc072401f867e2a4c00f8b688167362c23f80e505e604a200ec005015a007403d40ad80fa30c4004407d8b0e001403d88a90012165ca92820700fa00e405684d51cda527c47886530b7202cc13b8174816708c42b081231fc643c40a7836505e2073c7d48194815b00e411882291152165ca92864d0f7e1ef437a87550ebe02b45ed8bd30c36158409781231fc643c454b8ac7029e0d946de85bb0b720b344628df0815b4d1c3a1865919321b5405b407d800a01ec10391a7000a01ec0b588a90012165ca9282070c9a1efc3aa9091180e3a44313807d015a16d472f8afe815b397c550407daa260fca03dc8a9001201f403d94e70ca6363432580ad13ae13a42dd809b0cba1b0c0b9900b067e38b2056c2ad1b1901ee00480ad000a192c03d8505277501ee03d816102de2362056c009186201f62c38005001201f401c80cb015a08cc11882b90c9614141a2834f12720d8c3df80b3196604ca059c64b068a141401c82310ac23f8c05d918b090a1cdc05940cb800a002403e80ad0072165c0658cb31ba62f6c9f740cb846608c415c8561252a048c451810d0ae22532056c00900fa328405680b3807208a432583450b2e19348d087bf17a600bc37a87550c3502b6004807d007232841188233106a165c0568bdb234213542b884b2815b15847af9105061a12e203ec0050012192c03e80ad1dea0fdc562842f0bce02cc1bd836512021fca059cac504120dd4068824f19162c4417040ad800a002403e853906620ec416884d5124e165c1b1829d0f8a1e3c0568147068229a4520936514dd02b62cb80ad09aa0d8c3e2878f093e02cc1a08a4512be031453640b386c61f14343878f0f7e1bd40598ce70bf239a43d040b389260d0404e80b3048a28b41d08a668167281c9b28a04815b0d04504407d80fa0024650849f09b6165c1b191a10f7e00bc3aa8ef880fb002400280ad00fa0d0452840ad800a3284004864b0b2e01f41a2864d0f7e1d543a1802f0b720d044ff407d8762032c1e393871dfa48f48cb88d8803f16eca2d83a319750026454801f001202b4002807d01660394179812902be338c6cd800502aa00220b1cba116ce2e042cc8b9882bf08841294155840e1542094cd8b09f606ec66b8d9a81cb081c32d924506ca058a059c01f000a0024103816080fb007c0028009003b081c4a94009803a0014059948b015a007400280b3001204f4366815f04020824072829501d600041bc83450a0a01f40128f2702aa0aa49358f0c81cb04f436684790e560d14282807d07223d1479d8dcb07ae290c5ac40098d9a0024329815f01ca04a44f9822d051504a60048653067a04a454840b3800a02cc00f8169000a181c2a8416f88f20ec42189179227a37ba0b4c65b06f60d940b0816381a211dc2a8416188fe1542059c37906ea02b400e80050402007c104807d00f627ec0b0815f016636a48dc832b25e646bc63c8da5056e2f64136826f1c163fca059c0050412080405984770a96034425a8dc305b502ce002807b13f60824056807d003a18240d390c30a9a0824100815f02d249ac2b880b302c612e20b4c2371b4a0e346f981711c1605b4654416182be27cc548812716ce026c000837506f246e419592f3235e0ada03dc20908f20ec42188393227a3bf200fc01d015a163200ec8a9000a45ac72d813d0b0a1914056801d02c205bc03d87cd24d6071c2b693b3003e0d541b28367227206ac22183071bf63b447f189d313aa270c97689da80f745ac72d8585054245ac72d85850cb6076c8b586450e7601ec2b98017088605a20b7c161003a00148b58e5b027a448c26a85850c8a02b40b782290f9a49ac0e3801f06ce110c17f8ed10fbe278c4f283a313cd05be00e800522d6396c2c280ad02de0a866ea837309063ccca2a91aa82df007405685851f220584002916b1cb604f41bd835506ca154422b92fd05420ac48a38f1b202a05bc3758347054d0ac62b085cf06510a8658e8b21068e2c620b0c01d000a45ac89184d50b0a396c32280ad03ce08048f680eb0a960de40b081db226a49ac2b68571003e0f24059924f06ea18a418382b11e6614646d594b9019e498c150816f26aa1bac15382e70b8a3ddc82e84c920c10a8609e8f0113fa3fb41738f2b1c2e339a0edc13d046e)))) (q (q (ReplayFast.packedGroup 6 0x1ee474587470e0e33ac90a824f050e0fa4064929908a2337459c9244844f06cc12281c3198616dc0028c2d0602018c1aa822719ba2f3c566930d0f72026c3a4870725320fa4643824f9d1648540af8cea844f070c0ec8153179e081c1aa81b3048a330c2db8005185a0c04031822719e6321ca928ccd091a1ee4745870719d6485414380c9159a178c0978f4f157e13540f14227838606cc1228cc30b6e001461680630c76089c90d4245848a0014127833918422aa403182630f621d5c72f4263800a093c19c82950365093e12281c303b2093c26a93b12871093e0e18245199a1234566812f0366018c2518757086e2f3a122c1c302a6076400281b300c63b9c19880070736131c26a8ce90ff230b48a78bcf19d633546728301086e1564a3c41d9800a1ebc0028bfb1859070e0d981c3048a135419a82630b120764246824f0b722c3a127c063273e2a020ecc9e309fa2d320e1c1b3048a190419a90dd0ca21884127827d0b122d6c5a9852928c617143f087e30fca1f9c3aa87630d0e1e0c0e18b4b1dd22d3426b848d25221514267812103ce076213ec1b3048a0cd4131829c849f06cc122833504c6093c14e83350b1254945a8424f8366091419a824f0b122d32127c1b3048a0cd414581b304c6091418083350c82437424682a104fa19443108063049e17142ac858916962d549518b0f169e16e473f427da1ba0cd413e82a18b122d6a13ec33504fa0a762c489e284fb16dc19a827d0b8a0a2e2c48b5284fb018c8bf866506aa0d5c8aa837b040e31fa122c263000a2844613828b185e171413e87e50d0e1624592824517490a2e86e886309aa3084246828a852b16e45d2428b80c62e941298aa884fb518c6128277840e268a131c005067a0cdc2c48b2484a716e49cf424f8b8a18ec3c692690fc60c549a442458b72519a0d9c23719de00140d94237846e001461542378b120cd45ab4227a5aa3392110c5b32759084607892c8841716142c3815382a605c6002817082a70cfc0028e4e811f001404780bd07321012047c1530ada161c04791350816101406781cf819a1e720b8cc2d066a2d620a9d4f1065205cc2c28969017a49942c392c90bb603342b08039039e05c400c80270446545c10581530272084410cd497166908466f983791da209844ec420b84161924257420b92d20334a5584ab29c206420edc3351879073e0e794f1065225a42ed80cf019a3faa0e7c587226a49ac9f684048203040480941c785f22ed20ddd15119f5069610c836082e747040b941758b0e05d42b99133248e18220bad20304fa18220b9d50508a219ca0b8c669191d05be002864882d713849cb416180d20ec4625839d02d631dc46e85bd02c231848038d4082d72adc63488dd0bc615840b092a300d2124c24d90d318961f3c61690070a024d420b4c6591839058683d842f07fe11e46e4842d009a47dc2a8415f850e48320a7d20d0fa643220a3c48d09b2069209dc48d0c6e14a426b86631a8252243f087e30fce1d543b18783252213342a2803f0f960f041d4413394720f32096ca0b051e28ca085c005283d030619a8c60817f1ea410d40bbaaca154205ace1f07aa3882046c0bb2459022612b894f222501e61e283c9017a1aba03aca45077e29b2011c44d0bd900866f78038800b001403a933d0216022400a808d004600842c2823500f24c9c01c8947122626a444c88671176026c147822d1d2501e6454810b000a030c05f80b5018222b400a8023046a01e42c2933d12a204b43198ae30c9a098c9a3412d92262264433895d025a22ea03cc585000a02d400a8ee7262e00e44548079113208441844021800a01d499e89090216030c06085eb262a04cc8b582072a4a008445a8633188e4682099c00500ea4cf406080c30bd64c5408580b5002a01e4099410b800a042c99e813b0186030498a83690bd60bdc922413b800a4cf4484810b040e1624a928587116a0084319808ba34e4682010c021002a050406180c10bde022404589bf12ba0e5c77b88668217001499e85890186030409d933d1212161c45a814712a2523c0854147a67a161c45a8909262e042c319885b2341042e085898a826702d40618487018217ac05f88ad002a0234011815f111a222c448889b110a21dc43685cd08ca412a03ac005016a00540998075018602fc06088ad004622c41958147029e08d41b98df282bf0bf411a8df2829f1ff41a08898828f00140108015028e04e406180bf016a030409988ad11621434045808f0a3a0cac1b485852246111426a814f016a005403a80c100460bf411a81da829f02d400a80750ffa21cc43f883b10fa3da4a944147800a030c05f80b5018204cc45688b1016a005403a80bf01120084045813904162fba099c133000a4cf406180c102774c542c385ea8267001401080150272001499e8587116a04cc31485890116023c28e813b000a030c0998629028d04ce0028021002a22a409c81330c42001499e8587116a1624045808f0a3a053c09dc7f70275053e00280c3026618840a3c31304b616240a78015016a01dc2c38ee7097212142a88375000a030c06080b5017e22c42c48021286615c413c8146829f005405a80770182030c05f88b1011e022404585070e7a009428f88231b6104ce00280c1016a030c05f88b1065e0d54010921f267a) (ReplayFast.packedGroup 6 0x8140b194f703350e0e10e855083b7076c5b3437f843a161c4d0855083ef00141bd89ad03ee1734195cb99066a31ba0fbc00503ed046e08d913521810c9e10e8952861b311417cc33516dd08762c382070433161402241a780b61a0a08dd0c121aa0c9a07bd4f108aa1f0c10e857281cb158c2b94053800a31da023c00518dd011618682f880174cf4005847906fe254c005c00b0aa2002c64e80470c02032493f837a8017011c005811b27c615840298585034e01140278c9d122a0f1407286010a960324103927f04160d1407b86eb1c75046e0058047193a08cc08d420595c22b540808f1c834f011c56d85d9254a49fc0b940e5993a4cf40d38608808f002c2c28019193a158448a83c5267a161c01c85731b56011c02683b7043218241958205068a1414072432b8aa2086600585610ae6013402880470b0a327401c807b0032161c6d58017122a0f1430080c90432023e047832b229206aa10cc5610ae6002c0238585193a00642c38dab040e37cc10c432b84c20e0434b42ef99862f3c566809b199a0e3436d42238b761ec208dc561122a0e0a047ca9102020972005d33d001618040d385508017161c64e8561122a4a94304800b231a101489a8572801703242c391b10016158482b93a709f6484c4c380c90ae6161464e8915254a1ed404791c10b0e4bcc11182ef02360caa111c5610ae60324979822306570cac54c408f8a4a49fc2b994f30716484c1dc400b8ac2327448a933d0a9e023c39a889500160322047c5870a9a180406492f3254a153c04780c920ae229c1dc8561236215ca1cbce37087e38c21c9ca491ee227621c6c017005249ac9d34383a9b244d4202438180f60efc5ac4377956e0cd4548430d82ba0c321b3c0052812298a1b2c005067a2c921b1c16118ad0d86002833b18ed0a5619e8294869730fc2318c74868f08a4353432f8d9a380a186c33d043300149a28218860f00141918c1c85ff0cdc0028341156d0bf63a990b70eb21e3c2e28665062a160a17cc005268a15fc51042f38eda1c2c8af42e9800a4e32172d38701464e4c033416b8c6639540b5845707d2440a170c0051ca504061df8acc802300fc1c1867b002219dc2af86ab077e040426842dba2ba063a07bce1d01ee40f41e990930cc24252167c00518860b3c19a858916d90b3e19c8d2880cb16e411682b500ca42fa166d4f928d21462165d41517ea16e46af42b9800a4c22060c0c117150ade18188bc844f18c411341f3882a07ca0bbc05707be037489f81768563142c8654177806e05da04fc1b5013d044e09e8139022612ca150ca85024e279a14ec4d9110d08ae1fc91ef254907ae3e7818c80f701ec00282b718d101ee57d8c0100f6356c6b7829d1a26026c231848103d60e744038d1483d70a7403d848119ca001463483011ade356c689846318022bec04d85b903d608ac11493b31b061ec437b83110242249c47f422b80f6356c6008d6f0b720a74689846315f6026c4cc83291ada195442987b70cba3bec989839f074a1d1c38882e505d2170c5e28595195649d47c9822b03310a760f58c011ade16e403d8afb1ab60014634899f195619643e88771066a2e4c26393391a9107ae6988afb00f6356c0028c690602419487092910d4e1d5c60082a11ade3004158843680f70a746b6856103d62bec0028c69180232ac03d8d130a7a026c19b8a6b2a4a352457d8cab033a12446989065250e000435e86b919921f3c3ab8769021a4c8428884bf1ccd01ee0f58d4915f606740028c69060230044cf8335066e2e4c535800700f634c483286a726421d4c3ae87070d860d441529286853b07ac6a4800518d20c0457d8c01133e32ac0ce8ae71e52344c3858757066e0cd45358b93000e01ec6989065264107ae0f58561000a31a414e8edf07fe41ec1a482b78b0e0cd45c9429d800a31a4600833714d6344c2dd829d059a0adc6b7429d800a31a419b952514d507ae0028c69057207ac67a829c83d732ac6b68c01051e0014634830115f6267c6989065066e1234535820700f61a9c251822d0ea62e4c38385871e520d2c0f5819706aa296472b8cd285730ae416582cd9a620014634830118022bec03d82a10d4d0b2e6008afb1a26026c2498dd30ad213ec5358bd9024e000215ccc011ada16d40028c691ade0a7415bc2070a9e13ec1658d308563196465542ad850e456428942a1845a161c5c9429d866e29aa14ac005066e2cda145c0e700c5089e31f863718ed02d67118227016909f616e86de84e72adc0978c4a849f14a44288662813f0e0420a827328fe027a122cf092029089e1f083d920d107667f08fde8387001404941a9838a1542072c8d101c9018e0d98005038607640a98245044e0ce401c8ba5183e08c41198229155216dc4638063013602bc3db87470d0e093c22b8463184a00248d18c2109aa06a2127c2870b6e4a5c1f4920d185216542fb422783862f3c11382450386330c0028c2d0366018c127831704fa120466e8b8f261a1b04145837b03ce03ac63e8acd09aa026c42f8f9f1cea0e74666915709750a2e03181b3048a070c66185b7049e09f45c782e3127d09f611381c3000a30b4122815303b2081c92282f5190e0d5c6798263a56245d4924424f844e06cc12281c3198616dc0028c2d060224dc0a981d900c6321c566809b0f6e)) (q (ReplayFast.packedGroup 6 0x29940d588b3004e0054071d0f30191014e2a880f711661aa405c80f501c61a4c2a788a900a613ec922866b0c56126ca7081ea80a703dc45980e30a9e014c28285d71925014e454855101ee0b3405c837d08fe0d3c97488b30d5203bc07a80e30d26115c32181f50b1218ac09e80890936145476880fb28aa21e40298df325ba091207dc0fd00c603ec77789cc81fb274c7778a3c81f7018c77783bf1e3a272a07bc0e301b62ee2071c55101b64c9430280fb038a296483d848481b7033406d855108920df206dc0cd06fa11445ea40bb8b82093a058c0050e99027e4548092811f4aa401c4053938609844ee404d8e460ec42b684bb11f6044a023c64b0089010e2db8cec807f12046c140358c86141200aca552499002e005821d064e00542c280350aa2153c354836f033611dc300850502ea204c33992bb03c2050c0c640358b0e00d42c2803f02c500de002832a806b010c01a8036808700d42c2807b077e002c01a8585008e0c9c68e85871742005403d8043069e1ffc606809b1d4208f4029404780160c9c00a80350b0a01ec021834f0b0e013468b8b990ffe301404d8ea1047a011a026c0350b0a01ec31e85590b9a15f43c58793002a00fc193800b283637a2021c63d15aa2c045668b0926ca1e2c3aa879328b608846688ae0807f005401a858500f618a410e86210176038c312849909260c9c01f93a70ae60134005858701fa126ca8b80510aa2181c047854f09aa506c1ce848b28ba010a01fc01509260c9c3ea93b3064e005401a85850b0e04542b88499013e18a410e86210176124c03d80f70a0a057428d81970aa2115c3008607240608140d3803f0162075c75a8eb90af23a7a058c0db1e4637141328f12807f07440ea80b1007e00047928f151b8e09948b9403f807e075c7578ea11b5a3a3c0e5825083af04bc7ec41a7834e07447608fdb03723cf20e8d1090746240a0d3d029210615e483b41158926189417740f7843a153a071c015064e161c24980e32a2e001412a40e38b0e0ae206dc6bf152100d600a83270072161c89a809f006a0c94325821d0aa2153c1be851b240614140ef8db4813f0c9c10e800b2742154201ac327002a124c005803509662f7425c4035864e119a00ac005002a002c01a85872715005619380350b0e005404f8655000a30eca1a85b32341027e10e91a6802b005401a8587013e001419f8874813f00d432a83270b0e46842d980051875015e1df8cea807b0cd462b40358b0a01ec01a83bf006d00562c2819b002a087426a85530c0219b4339864703c60d1201bc5850b0e05c201ac035006e181c193858725b6002c1e483c50056006c11a80f6806f4b6c2c3811b0c1100d6193800b006a10cc20480b10c024264a758435211d00d62c280370336161c00a8327001600f43018601006a41bc7a080571c26161c13e95172971015e2b894552972097201ac21d002a00f4301805b064e002ca6a8601006e07dc0ae85870b0a17c429c90551c623f5c8449085022a036c0d39071205615c413282bb1ffa225c01a8e88807b08742a88585006e066c2c383270016115c9e98607007a015c82a906f1e82027c97982672021027e82e903b0b2a027a02bc03d00ae087400a860700b6002c9e980370b0e161419385f101c63f5c7ed8fdd010e3d0408a82bf04d609943508fc31f8a1e7c89c92f31f9e3f24330867881c700f400593d3006e161c2c2832703a2038c84441d1807a002c9e9845703360c9c2c2803703ee05742c38539022a038c0d3902b04ca2dd45ac8f1d16cd069e97990450bd21b2c0fc40e384de3d0201ec21d002a181c02d800b27a6115c01b81f702ba066c2c38585064e14e46f68e371c7238c4837809f1ed6165470892f304ba15c401e8e24813f345c78e8d3680b7069c6f680e31c2900de10e805b013e0e0c3008607016200dc0d3c0df01ba3f32058c0b1087e111c84540b1a112110484b4037864e00e404f838303aa181c02d805703ee05742c3821d0a7200dc0ee8fdb2062416c89c906d03920b1c0d34037864e00e404f838303aa016c29c821d03ee05742b886010c0e07cc01b85f103a202c408a8fdb0522416a0eac081010e3a3475d41d182ba094410c82c920b9045610e81cb03a2075c0ea8fa71f9e3d4c08a94f6843305741338e8883bb14e410e832703ee057401c805b013e0e0c30086070b0e0ae402b902b1f8a40440ee903283e7015c8389077209e3f4c83c80e303bb072c15f926d034f1b140fc40db9eda0f74238409f843a002c9e9855080b70c9c01c85870016016c89a840a80b7087400a8ded1c6e072c19380390ae2389400585f10a7238c41cb808700b6181c301871f19f24bbc7198e391c2236b420b8e0701b60b140d3405b802a0e5c7188327007215c47128e37043a37b42c385f10a723854071809f1c661824208827d08de381c3a5805b0576077204fc32700720054718821d1bda038c71b85711c4a07dc0ae819b0a7200f60e58e8d1b5a00f40f9809f1b8e379c027933683ef161c10c419b8b0e161410e854f09f601120b1c0050c9221ba091d17714e1010e97c8122808319c418f862a802b087400a92030aa100562c283830c0205d430f866d06fe161c89990d100863b3c2ab8017002a0064303847f08ee115c0208327007201ec10e800b000a05c40fb825506f6) (q (ReplayFast.packedGroup 6 0x88215fc33502750af619a8b7680b304ec86e8059025e162419a8a9280b3016409d812b066a162413b810280b301642c4858502760aee19a807c828b05140c7819103ce4a2418d8f6504f64bcc2d441b18a52198ca4487e7028a1e0c949818e80b304ec328862d21ba04bc09281310602016419a805480b31714246865309ae14a4a31825d1a820854a4487e108c601643d9884d097904ee89181b10b0a0aec15e812f156a0afc09d8ab0857f448c15e812f025609dc4e242bd85760a4c0d89123155a09f40938277142909f613e82ce85770a4c8918c45057304bc55942938ca2188435b41b1a1ba194409091230c422ae409784b5189904ee29484d70b8a09740d88463027509f62c28c4904ba30820b6c4e502da0014572405f80be3bf41d8813713260b92135c3c70091093e1df8c6683df196407e41d3800a2cb20bbc5b90985041e50c8589020d02ee13888630c42318c2c28c5b1dd2194c62f8c3511aa02ec97d4107867a2cb205dc5b91759003629486390ca614e42f880bb081e16dc231824f03d617242e5844f226e1ee43e8843d0a8e138c1ad87070e9207bc902848102ee026c0da8fbd24b23e540e991650dc20034083829306a105de20784211d9205dc9218e3e849f17046a540bb84d617c4294827d06ae0014031846504ba137c05d824f0a8616f43be876b2672314446e8c6484fb17c413e84c508ca018a13ec5f109be018a137c4df1c9509ae2f8806308ca097426f84c506ae001461b425d89be0972128c3bf02c908e61308a2d04721614518423984d603bc11c8a350a5208e451a825109aa09ac077816504cb11940d8425184ca09842c5810322460942135c00b04cb28c41308239146a194c51685890b8a040c15a89f8847308e41328a30847309f40b2826b01de0054896826f14521ec43ab87630f0a08e4a2d8a26847309ac07780151456123c89682610c86202c404840f09b243e49ce8a2d018a0efc88d863d09a2042433685890b7a040c08e857d089608e4008426f84d603bc527826084d70994518826f145e16c4756826a8523130c0b2426f84c2190c328826f144e0994518816508ca14e426a801d14560a441948e47113d0a4629c826f144e007451584d504ca28c41ce83b114524f5c13ec5b913f1007600e806884df0994518826102ca11942c48103145a14e4207848104de0014507898d094909be1328a310b6e09ae13081650c86130a132c58504c328cc0028be084a30cd45074245866a16240814113822612ea11ec3572899051e0708df30207011411e800b00fa040c4fa814713ca27b40ba8461077e3c7452789e6828f27b411e810313ea00540ba832d149e0efc32189e9027a270496e89e1218e06747784103847a002c03e8639028e27940ba86b504a213e41d8805f1326542c4f489ed01ce091429784570205094611e8175001601f432989e7091a13644ee85b9273e27020a3c23d001601f4329825113ce051c0ba4251847a002c03e85b7081e18e427c817508c2094408189ec84a308f4005852f0a9a0f0c4f48449252908f6128823d0a050946022822104a217c44f59171047a279c26b804513da08544fa8f7302ea12041df908c84a327b40ba823d13ce01144f5877913de119426b8f4d04ba14844fa896b084a27a211ec9eb04a227d411e804502ea27b4110825d88ca0852128c04513d60884122817508ca0b544f48251057a27ba128c17513d61de44f642458b72277211ec17509be27aa110c58500f90756597833713d901f60ea8b89044204840e880051666072c320824516e61b6411e929109ae12343a9875f172206cc1e4829d077e369c29f84d1173e0c6403e8089090240b2122c1d103962c740ea8b8910c613f41388b9f0c423ba40d984f716c908f60ea8b89044204845b9929109ae1d543be823d26b62e7a11ecb730442075486e8187036601f46ef8b6509021b441d18fd484430ba45ce8005166608f419b822113e108f60e88b7303aa2e240d98a8f025e4a443ac8733047a01f45b283a321562e4203eca8f16e62d140d98b1d00fa09145cb407d8c8607545c4812f25221d4c38387590f1e0a3c90a800506aa2ccc3378b910c820c5403e424596e607545c48a8f025e4a443a9875f091a06cc2758b91223614844b5842516fd08f65b981d517122a3c09792910ea61d7c0d98b9f1b4e2e420e5c1cb13e1088627e88ae800f3b9c003421d800a302a10cc0050675082e2dd841e83af03340eb41f99dce0cc20fbc633229d07d60408fe683e719543ca41eb8ca638a20f0c5b70e29077e2dd8e8683bb16cca3a41d7819e1faa0eac1cb13e2081c4d181d185d22e720e7c12727f1072e19b80051665069e0029442833717c4031417582a61614031416d8016018a0b2c20b00c5058e32b8436822b001460c40bd8ac253641cc8405019e02f40e740fd8b721f4207dc005066a31ca07bc12f059d03be06d8ca5000a0ce460a40db8b12001459f83351829014e6f8858c802b4c9406d80150402266c104837d01a225ac33886730bca188428c9251249e00a420380530a9a081c77e850480a7036c00a820106fa4c944cd8673041203442f286710c4214649278029080e005c928862d0bc205b44b588a9040e0b342a588a71efa0d1403b8f79004a287c510847b02ca286a00ac0db0aa2014c51f867306da) (ReplayFast.packedGroup 6 0x2d60ce812706820014385870d0e1e1bdc3ab87910d820c1c1249127037e08a4637817901360ca47428c3d0762312a050c005002a315c32b858711de0efc24889210aae15646378ddd01420dec17a827f04c64aa4a4540a1802a08241009163035a3eea007c00506820574022858718e602c42dc816511da23a41b082270ca6171460e82ff024e02d41aa835901fa32247158fef1a961b0437b846908c2003c17183070d2a0dec0508824816b17142dc88e480f30a140a3407584761a6a02cc63d0c822cba028d0fd024e04ac556401b8ca60aba00cc5850032006c2c482ba8037161400c912300361624599402b87224b6c2d3401b80321614891801b18922ad464a8bb3045a1a9c26c81b28037006c4b340238b12448c2c2801900fa0cd419e8a1e8037161400d858900320aea00dc01922462ecc2c48571046e524403e824f045a3ffc19e84df143e09dc62f40198b12006402880228033448c328805903620064028949100ea059400d8653073a17c431085890ae21cec03c80f7076e11147748139004e095401583791be629f459380ff161501e609e83bf1b8e3cec78584e704da040a03ac051003606c4891816504ba041a028c01b00320e740d8912300a209dc0b2807504ba02ea03ac0c704f901462c4801921ba448c03a833500a101d69238211259244ec1bd405184ee17c40288203003252440d8801b223e0dd40ba85c50ca601d405a835704ba03ba03ac5f108ae12049b9822b19024c4a028d12303c6341c9824023866a0a8200dc02321ba014400d945f21ba17c401180192922014400d8063036219443108465077e137c846848108460cdc28b8a572125006e03a819b09be008c02890dd066a006a03ac0510032524401185f1224601d406f81e3260a0dec9608dd504f201e403183150169037e028802300320e740d890dd03ce162419a8175171a11941de846b0a9101e60ec806280eb008c00c805900ea0844873817f04f63c5c18c8ee080eb006492390dd22460dec89d85892591016e846909d0af240d2028c05b00325244011805921ba448c9d8807900a2255c09c802700ea3e2c18b831920d60c8481740799e7601d619b807480b700642b880190be2194431090dd2246162413b873b294203dc1db8ee9088a04e4013825500560de46f9817509ce040a015c1471f021552011c01921ba448c2b88165292200ac01184d909ce3134a928a22804706c486e912302ca0efc2c48023166d00ae0d890dd224605941df8589166e0064a48857118c6137c011cfff045a2eda00cc01921ba448c01181b10ca218842c48165166e0efc0158295144609dc63184650ef231c46ee898d065240bc8468267240638d2015c4d909663132011c5f100c606c42e285f100b2194430f862121ba0efc2c4857309660c9489a83c91e763cfc797905924421bb200cc589224606c42f88335003214e402c90dd02ea119401184df077e1de45cd8ddd131a423479d902f2582489c4bd40238362006412e8174803317c40d880590ca218b4310833500c60cdc011801909660b3c1df82fd005313649d74019a24619440d88335066e006402c862109664ec419b85f100c604f4081897700f209ec1df8f1506323b72011c01900b2194431090dd0966006c9d8813d00f2528403a8f3a803716245c640198be2018c0d880590ca2187c31090dd2246008c14985c70b8a16fc00c839107921fc41e2802b0052006c06688a502b60c640d1805b03aa25ca02dc4b70322528200cc0630526006402d82bd062a15e470e915d021a3cbc3768f3a80b742bc14f827504f2037c1df8df91c2a38446e3838f02fa016a06fc27904ea095c82983d907a6037c821838f1ff50a7e0648b9a84af09d413c905301be095c1ef903f071e3fda12bd047071e3ffa00cc063057e0af485783bf00320b148238f8b062e387412b827504f20a7c7ff401980c6376c6e383171c3a0c8400c802712e60dd40c942c5a15e0f7c1ec903f1efe0c5c70e825704ea09e47fb829f853e414a15fc3190af23e2c6ed83df1efd0af67df8e0507be0f64811402380c60164328862121ba448c96d905901ce008c22682df05a60b74243837b1c3a12cc9d88317062a04f455d8ed485270a4c15e909521020f4c72242bd857a41e41ec8e2e857b0f441ef8e3885270f243f883c5005600a406688a502b60c647c38f9b07b63e5a0ead3b10b4e358a015c3c9078a00ac83141b1a24606c42c48293224616142c482bf057a075215fd1230b12205215ec465224643742c4813b0ca614a426f85430f0603f45d7833516310a4e62d8335170907561498c66836306c4a9285890ca218840d884b3088a014409c80270ae21614891918f04aa07546f983790aaa1c8c7c042a1866e040a0d8c5850362448c633833704ee29a2149c335172106c60d885b922462ebc9d893f48363016486e91230b120c3409d865302af4e740a2c4d902c904ee6358335172903de89193b102ad0166150829300b204ec13b80f68277437402c829302762bf40978d3281ef03dc576413b85260484150805902761944316861f224614a415e82bf025e123426b8af9036216f42e08af70b52051485790511da50afe02c8293057e16245b742bd8b160be4097833515150a8614982a700b3162402c813b21ba0a4c15e82bf054209dc0ba82cf04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x118c98985bd0ce502c60028c1d066a2d1a048c00503b5021607d807c80df01bc4b5858c80df021403781fd0386080c4cb408592d60112037c015001e0014037804502ca040c00c864322260dec19a85031cee253c30183891432287c126892880df19cc037800506f6021400a923101724c144b5850080df0dec042801501e601bc7c1850080df0dec00293cb00dd0216002837b0926005433985190a2e0e2495d806f010a03cc2ea8d80810b06342588143247a10c40b98dd480df146495d8193234a063a026c00f003b035400e8cd10109007600e8a63012229d40268a4900de29c42d9865502461edc3a38393253102464ec806f14e2282c096804d149201bc5388655015e08b42c389f2809b035400e8507009902160378a71025a01bc5388a0b0b6a4ab42ac807a806307bc3a49298803b00741c9806f0062048c5248a710b6619540058a7502ca11848cc841c806300c40058a74806300741c98085032e00c40759213065d021600e8393141629244ec806f14e216cc32a865d0d861edc3a3929d037e294c090849309720e740b2808188c2077a018c06f003a146428d880f0aa100761308a0b003a0054040401d810a282c00e83c713b201bc5388a5d033a3cdc38786c1037e00c40489386803b27640378a7114a6020400a8a5d033a3cdc3858757003a4c82040c06f14e216d453c800b1d8e0202042c06f02423bf4366406f847202c411480850d9a01bc1914085816208a441980850dee08340908045046608c441a80df8ae212e2042c0df1492021453a85b7047219643d840df81be01be37d82390cb2021453a806f1415037e1e383b1016208a4419820d0242011471e84b8816302c4194839d047219640428a7501aa0ec40b28a49072650aa06ac0b10472196452986cd02ad031e0ce943f0eae0bca058c08514ea16e450540a188c616dc194839d109246b498940819e1e0202042c5870089020e00a90a0810300145104023800a02840118083010a0ce447388c101022272050c0050b0e008c19c8871067e008a04ec0151259026629090ad092218f41df84df27f9021e7e08fb30af23ee2040c5b924f501fe7528ecd0af23b02011c02300fe006427c84ff0102003c40b40818032135427f8081001e1fd2040c0810d7a1d5c09793ae8103020c040928680ff008c432807f134e002c4d9808712b616c432a808301024a72043c865117201fc4d38023001626cc2d88083010e020404289111e6e1c3437387470f2202641598ee30b3d01fe43288b90046020c040808512224ca4386870f0dce1d1c360928712b6002c04c89b3065216e476c402380fe008c04e8971010e42b4011807f013a1dcc388932912210276041809d0142003c88387730e224ca440540a1813a003c40d409d8032020c04084fd013a252c47e93290e1e1b049438854813b006427e809d0ee61c44994809d0eda1d8c47c88f50a420a740de409d810e42b203fc0230106021c4b184910a261dcc07787112651008e03f80a10162006426a802301de245c329809d018e23e427e880b0a52500442340c78106020494e8846813b16e445040238162008c0418081010a4ca438786c1250e49ec2dc883c8047006404e82cf09fa008a04ec0b1000a027400c93290e1a1d1c90280c709fa0b440078810818f02c42f8842f127502760438085018e4ca43868791013a255420d8960813b4ca43868747240a1c443f487910e161bdc0438085092603544d589490b6202742cf40d5810e021420d868d11bd031e0438085131e25fc994930f083502c62c289b71306242c058800511cd02c60418085060a0d5c1a9871120e90286432898900fe26f43298083010222e4050865d0fa24a74361874912b606fc04c8e62814322e44de85b50b76269c4a28069126a0e741d881bd1bfa256a03fc0830102028403f891126521c3438787470d82219494381bf12b6048449388b901330e74043820b0762251203fc0f70162031c06f80f70162190c03f808301024ca438786c1250e073c40b88050132161406a40b181be190c041808104e202c4994870f0d824a1c00288ca8163190c1388083010202c207bc0df0c86020c040833701ee09c407f9329016323e40979287222a02c207fc08301021c3c3608335250e162443d40f7866a16243fd40df8b1220e419a80051085031e007880a816323d401488f88143262445588590032135405080b101060204167812f250e4f0c35e40b190c6008a050c22d0b12220a011c00f1041007626a80190689003e19b801d0b120cf40078005165d0076007834100f5003e00780b102ba003c06380bb01420cf400280df0b122c8c51b8b2d004619640f684f50b0a072c3bc871d18fa007459840df801e16242ac861102ba003c06380bb0142049c19e800516462cb4598802303da13d42c281cb18fa0c7400ecb27003a2caa063c0a1001e057419e80050162008c26a8589164628dc59486a700b20efc491848d04521d643a987330ebe1fbc268855902ce2cc437783e4817713e400c40b598ea318c3bc8c7081630d942c580628143003c2c4833d000a29f2007c2ff000a0d040ae80450b0e31cc05885b902ca003c08587191839003e007815d068201140588005183a07dc0028341002a315c0ae858718e60594181819d016a3cdc807927518de0d5414380710141) (ReplayFast.packedGroup 6 0x44081410f829a0794087818c82bf18f41dd40ed8c0203b207dc4d5157a50e2054c501138e141a04fc08d02be027c1d893ff0b0e16141db80a90ad615c4047858f01f5057e04f83b1075e023494a8f0506e605ca04fc08d0016027c98b89930926249c28b83991ce654ac2c285070c46271c0c3821b02be10c489e8c030cd603ca0afc60708fa26b41bd4123809e502a04fc12d06d205842ef800b011a057c9ac809f06da16142c3950702ce05ac0914171892a47ea091d5372766048a0b5c12d06d205842ef800b011a057c9ac809f06da16142c3950702ce3bb4091416788ea440a0b0c00b02be161c98a808d26b2024c2c2816702d618248b4867306da11d40b0416b86e619ca0b3c1670c3e19b20b3d3150b0a002c0af8587011a4d642b988fb00963bf40b0d3e10247048c07dc01101f5048e08a817502d6048a046c56115b60584046953d15b60ec40b990f3004e4a3c1b9921329e5023656d8561011a05867988572811b002c99e953d0b0e2b6c2b8808d25ee0bec394951707f226b4022408d88460234a2a829682bf0dac2f08672827f442c01c411da26a49ac24e41098a023d5a07fc5b5195d036e2d7802481a713cc1674073934a0b3a020c561046243cc1b680c922c625643358073031a538c02040b586722a52058d0f528aa0c2a011c0231d110266011869a81133b440c6801c80eb1d543a184a1153616e456f40658e0e1da40ce82ad24e9006e16786a715e5004600d833f0021006e002801b04b602242c2816521ba13544b58335067a019450d8a0f143e0c0c03a8a4f142a0efc7a18a130d6a0dcc4e28e010d4d01d60028a0f0cb2161450f8643143205dc4fb4065815a006c32190b521ba135419a800500ca529c1678ab1027e2eb2032c01b0c8602b4002825b0112161486e896b02ca0cd40028065154e2ad432c8177152901960b284d5066a00141b9806504be09a41878e0103123c42032c0650cb20c0c3538c4902ee2ea2032cc1118362e8c353861502ed006e2c2806300360cf4002833500ca287c51186530d1627da032c063003614e419a8005015a01d40328c4d18ea119463580b5077e158478e892d187d019600d80ad00c6006426a8335067a0014329852902c61a2c1328bae80370cd419e800500ca288c50c8005066a0cf44fb8a1b0036002c50f406580320cd400280ad09fe0b3c5d6822d066a001400c84d5294e1a9c5584011800a0cd45da800500220cd419e80751441004612d80050022030419a822d01620cf45108099189605c455b82730d92034c61e401184b60cd40588005067a288400580850022005463b8bb505ce019415a85c118dd02b627e801881330cd40028ab704b60014a9280c102e20cd40588493015a12e41ce8098815b096c05680b18cb202c2056c335000a2ed4116812101b630f4056822281b70cd40028bb5045a0484069c16118de16d43d880ad8dee0c1a04cc3b1187a117c42f8bb480eb0cd4008c01127620cfc008801904b605f403a81670032066a03ac019000a01d485380ff018101d600c80050016018c27284d92a4a312a008c3350322161427f84fd0c9e1354011806302ba059c32b825b000a0264167877729d2317c62d88d711a618f40568c6312d602247b9836d06aa036ca53815f0a5a14c433685bd124215742ad855918ba458c4ac80d300ea134408e82f30eae43dc990945b0212004208ec1a1039a29cc11d8fc480eb008c31e87610eca1d8c3aa878f05e643dc08e81a1074e01d20afc29d0ec21c24807819d156102b62978342813300142488521015a25ac1aa819318ce306c64a911b01321c743b083e90ab21c24636815f2429064e2908491000a119494f85430efe1d8c88d8c17033a2aca056c521092200140b184650a861dfc3b1911b188a31ac15c80ac82c700146248c7518ce238c0b1419189aa059c12d8005066a0cfc0a9819102fa064c058419b82a6001460e81938a42124403d8ab722364fec99c419184b605fe005858c82d7001472a816b08be30ea0bec005022a31820b3c335000a0cfc62b816702f2003c50b4179800a314400c84d518aa13f427f8c4100c6313c3bc83bf08ca314c3938561073a304c2b98303068e2aba0b3c0050b0a0cfc62b4163804607c20adc0f70c8642d4007821f048a285a0a3c0050b122dfc19a8c54828716d41818dce825b161c022412b800a505a093c00502470cfc19c8b2a821b292c19b8c4081ef03dc5c18005066a3162085c347065103de07b8005281d03de2c48d5681db169421540a583a216fc5cc406f82da4682022c0a500de25ac085803d000a011429080c0807b00f45c040a592d603dc0858085000a0114060806f012602c4339894f014a04346ea8f8d1ea20b4c0e291631e3203b41849135219215c42188d6a821b0dec0f3810c814b2e0454880a516bd04367f48005007a0cd45da8ab70b7210e41208fb7091604849f28272808b25ac07b8045000a081c1bd80931baa06a4339410b81ee25ac022806f05d2042c103833f011718cc002833916162ffc2dc808a821703dc174806f000a045419f887509c219343e083391656058c5854107800a220207fc4df02e100f6002803c81f72a4458f80911e8200dc7288b4681ef25ac02280f3000a024c07b81fd132d03de4b5804501e60dec918867281e70bec52d40d58b6e)) (q (ReplayFast.packedGroup 6 0x94050402f89022e3c0808ad5160a2bcc6ca85b709be4dc2012d31501260dac4d682252192439487640218042190ca984021811a163200bc017006a00bc002802500a6158c010856f00d6012477e4021804201aa012c035002e011c029802500d6023c77e81f90462044425694ac80a7161c023c005005e00d400b80470042014a037c01101160ba2029c63302da01e2010c08f138e00841d8826a808f005c01a802524d6011c77e804f0272048c256805e808f44d400b8035004a00bc05f8235076a032a00bc005011a018c272801706520e742b0808f011a00bc3198339008e39740958c951892306c09780c6808f2ffc32694510f7a2e8c5d58a95006712440324017802e02341188c30802f00d4107808d267a192c00b8033092e014a019c0350ac2437c1fc933d004a32fc00b802f006a083c24e8119004a158401982330cea03242d7864b01f614040238959031d005e01280350ac218ac1858111256e49ac00b81a521be0fe499e864b0eea22cc07d8501048e011e2b885610c9614040468025005e0d7406d912d016900d6012802f0072001401a856121be1d9c483821b0cea35aa01ac035001601ba01ac047006a027c037c02f193605b45ed948e808f00bc01c8f31004a158486f8d6b000a241a01ac02f004a00d40028063284e2f6c64d804723421834307863500de4a9c42286d7174e050c61c406f80e63122023d0b309de01ca01dcdbf029100d62c38039004a00bc01a80050ada00ca01ac02f00723cc489a8d6b1936009404f8bdb000a045461d82e90e8620a2019d26b017e0474a564025807601bc0418039004a002c325858d016e08c4016c66b01c5009603782070c8e08040ac8209010600e4005862d0c4200bc023823300ee00b40bd93831cd600d4012912d05c20ce4070402d810600e4023806f040e191c10082090c5a0f2401683750ae200e4119807702b2002c089827509aa152c33985bd001e018c17080331bb2284a016c0830072011c119823100de081c323820102b200bc09e8093035a047c016404780de081c023408380de191c316861f0c4200bc049808304020824103837506f206b40ac80e907620eb41da813d00ee00d408f802d01e2011c07cc23104960a12078c20112021532074c1590016192c2b983330862480c2a5890102fe19cc25982750bca0d1409e8f791936009450f80e1a8a227da041c64700de024c005861f0c9601d404181670ae502de13f837a810752441d8839d00de191c0498075001618b430f802f010602e42a88a59223e153c33984572196483481284d5006a16f41e580270a6e06bc98e82e31e6a3f9472e8c950672132c34b8c4918ce15dc706408380de192c0bf8647012601d42a8917515e101d61b5836d1cdd01be316861f005e192c01d808d00de0dac1b6866b035a4a9406490c9052e00e404783290152009ca1c87cf073a109c1ba86a5155601d2037c06f0076023430f802f0c96020c070803921be3cc41c880c921b612044ac835d285a141c05b40e1810600ec046861f01c215cc86f833307f24dd2070c61f007601bc04180e11bba023432583b10a0250e4074820301f202da074c64b0c3e00ec03783b12872140404180e11bba023499e80e9090e19cc39b8959016903a60668d0081c303c41ae83b500ee2564339408380de00ec30f808301c20a0c1bd4083805e00e479890db01060dea070c06f0076023430f86210c9637741bd82f505e23f1c243808301c20ec428040e19dd203840ca8dbf0f9d03863259439016f1cdc05a407595ae01d49a0408384fe15ca037c03b011a30c201dc03b0c8e0ce4316816d0c9a1efc3aa809f0b0e00440378a7c8077191c0178c9b007500be0b080150c961404017816d02c2001431980798c9a1efc3aa938f00df004472f81a6805f00bc0b08587000a01ae0b6806b00a30144a47406b8cb2195427886b1016d00be01781610ac201bc01c813f00d6237400282d912b223dc07480272796050416d406f811a0054325857100d212042c682811bba0a2a01dc03b00a30ce45d8403b8c6601ba017c161002a192c28481610c96020c01d8051011a0a9c017863123421964359405185da014201dc1610c96020c09e8d89007601e404680b5800a003c170948f0b7250da03cc13d29f63c7c03c8339000a003c4fb40798c960ce4002800f143a0a3c1304051a6aa2b742da91a1000a18d4028403b800a05843258083027a0054284803b0c4201e40b58d891e1a3c9c00794370556523a03cc3730ce100ee03c856b0072058400a864b0a120ed409e8083016a191c166803b025a0de491580e102d70ce402840e181c23b847968f031b96004402280dd201a09e478b412d8c96058401c808300f20054284856b2a5602d401d837b1f5e03a40358673025a17aa074d2a3053500ee323813d081e0dac1b68373084a0a6c28c85170356109c0138e9904b24d5478b8f0d1e4e00ec00040b5807254740b080150c9601e428483b50c3204f4041862b0dfa23ac16b867106ea0dcc351851d084e1a9474c80b480f300e40b0864b0ae618942b2952b02d601e42b9861f0ce101e61b4837506e60c84532893d00f203a46a6416b802a14220b0c16b0a7605840b5c64b0e0215c44938993030e05ac1b68e7082d7027c0b3c37b04fe16320b0c64b002a141a0a6c00f0207) (q (ReplayFast.packedGroup 6 0x1d143ab911080a7015c9ea85b900a6005c07b862f0ca61d0c3df81650c9a13bca084053802e03dc02b805302ca18bc3298339189e2eac279945080a70594029801701ee015c19c8bab00b60d0419f8a17000e2caa02dc5b90ca600e461982290e86118405787a728ae17dc143807118a5015e02080571aa601042c3803c80af04ac2c381268083015c00c804109fe13e4086804102b6123400c84d509fe194c00789cf04a62802020c04100af16140a34041808200442c48b7a8083015c0b2805b08ca17c402083bf0ef21c9c1ce805702ca016c020801909aa16240bc8301066a2a1c0858b7c808302b42c28d231a42010412e80f680b700442c48b7880af003c2c4810280a70ce45574049802201f2023c31728dd010602086590b12004459e404182ca190c2c482cf02ee0044589403b846604fa01ac5e31b1d00b627780d2803f007c2dc80fe803f2efc2d88bbc8037005c01a801b002a007c867801f007600d41188021005a02da01dc64302fe006a00fc643009a006c00586430b1a006c01a933d0082178c2f2801f0076154200fc03500821794335933d0036005430f890103fe007c54e920d219615cc1ae810f1be1007e01a80410b4a191c857861f21be4094013801b002a190c01a83290082179499e890124e6115c33585bd001601ec00f8047035e3e3a023c39d09aa535c0c1828505c612843ac87330d0e17f485181b28083006c01a80150c3e16a49528041219615cc93f86728083055400d403b83fe396201ac0170036002c00a864300f650a401a8d750ab2190c00d800b002a007c03d94d70c8e31cc9e3875303664d340144035803600543219429006a00ec00d8643002a535c03d8647176a156431683010f661e2c0628bce8077190c602403580360054321807b0c8e197c01a8cad18ae16fc321807b0ab2191c55b82b7183900d600d80150c86535c03d801f060200d44a08d1719d6015c7a140358036190c03d83350b72002c01a80a50b7e015c1968337003a00ec2ba80150c86353c4d4800b14b2081c58081ad196201d40ce837b04f23ec201dc01b002a190c180942929ae18b486240358602190c03d801b002a535c3168035285205946a783bf042500d600d832d06020054321942929ae01ec005862d066e007401a83bf124215644d48a59040e2c040d68cb100ea06741bd8551038a3eea01ac301128233aa00fc01b002a190c323862d0016005c03d94d71a4a312c69d86570602007c69b85590f661e2c0628ccc803f190c00b86471896006c19a8b75002a34944ae94d715c2325c03286f3066e0074103801f04520c8c0908041016d007e00b86430036002c69d8be9002a349457094d7192e0194666874106520e7400f808119f5007e194839d0c86005c03d801b0c8e312c00a8d25066a2dd457094d7192e019419b801d199a081c3968edf076a2afc01d84d529da154200dc017006a190c323861f0c42011c00f801b2a56016c024806b00ee020c2d8864300a601ea041c5f12a3a01ec6b0850119d60d3c02b84650e4e42341ce848726e6145c28c857301ea0fec95d8df11b9a022203bc06b003e006c02d864300f601dc167406b808e190c03585871a7501ae00f801b00b6011c321806b00e7161c6ba406b8092011c321807b00a616d438140538602123442b4049803e006c02d850b008e190c01a86471896014c024858718e5012632186550c8e012200dc0470c8600d4323801b189630f42c38c730c86191c03583a3185901ae2db86430c8e12340b492f88037190c0358d0d00e635942db82cf091a0c0403d80350c3e2fe403c8d6115e6006c29e812f013608a400086d10ae501e6180885680d701ac039c587008d01ae321807b00d634ec03980779a6e1de466640738c8601ac67d8d3b08c600d428091091bba1372035c06b00e601dc01a848d0602190c03d86470c5a01e430e94910a0212045c79455211a1ab42bb903480f300d4321850109022e3c6cc407780e600d4035848d0602190c316807b0a0212045c79491211a3664392805680e700d4035848d0c862fb497c85011b2501ae2468301008e190c03d861f073a2fb403188571a2e0d746618ddd0211018e1d18164803f018c0b28643008e01ec01a86470c5a007c2c3806a803f50a4a6b801f18c235841df83011f49007e23287791a6e007c6a7406b9aea35946398d530ab20c0438e40638c8601ec01a80630a0237740468d53036635941df85212125018e321803500c60b3c69285210a0244240fd40638c8600d403d94d70a023774035806302ca2fc457583bf0b72365c9cf40638be2018a035c64319ba190c6a294d715e604bc014875300ca03ba031c5210166018a02dc6212545014e1b18c6e808f011c2f886430b1901266378ab7091a02aa023c0470c86191ca224047808e190c04240478c8601ec323862d0c420234023830100222e2c58f8b9902a62d1c246855903e61c741f485171701011e0088b34806b190ca1c402f977606ea012d1811dad00860108589001e079c00b807b003a081c0468165171e3774240802f004a34341df80eb02962fe2012c01700f6003c00e81fd040645f40468207171e377424080050ac216a4857803502ca01240128c73077e011a024c07b000a30f44818047a05a137c18c805b03023e2201acd911b3a15e46ca402581aa) (ReplayFast.packedGroup 6 0x634059800b02320014099818f807a3c3a0c6c5b9001604620bec0cd017205f20c4c01b269622cc338847314c905ee05d814d04ee0044096c12d01d102ee05d817a830742b406341818106020442f80e882ff01bc25a40b58a5e148405a417d840e26b40bc417baa4a01320bcc6711362006a012c1610049057e2f1815f264505961f1816482ef0f9c0b2417587a605920b9c3a702c905c626f816482db142c24e416b8a16102a0b4c50b0359059e28581ae804b146c01241638a3a00920b0c3ff0049057e200802482b70fec01240c3819a030a0acd33d073500d60678034818300140604155875e05c20a9c56106b904a609481648187030c0d4414fa9b2053a0a5c46502c905262df807a82870ca41ce912102c9027e0468310813b02cc06f8357012502262c2858701110236181830101390226046800d013e01ec2ac801b002202240a18080828f0fbc029404184de0592003c007008105060038f668013001c004403d800e00f2048c007012104fe00386c6827b001c1bb4133800e09ca096c00720390076003801c8183001c060412b800e0e02094c0070409049e00381c680f7001c03d4123800e533a02ec00700b9047e0039108823b001c8044119800e4d3208ac00722d9044e0038b8e8223001c5f6410f800e1eb2086c0070d99042e00383948213001ca624107800e506a082c00710c1040e00388b68203001c4c240ff800e257207dc00719f503de0038c3c81eb001c5ef40f1800e3462075c0071a1903a60038a9081cf001c56a40e5800e2bca071c007160903860038aa281bf001c62540dd800e2e2a06dc007174103660038be881ab001c60440d3800e2fe2065c0071819031e0038d64818b001c63040bf800e35ea05ec007197102d60038d688167001c69f40ad800e3242055c007178102960038cb4813b001c60e4093800e325a047c0071769022e0038ac28113001c5a34085800e2c22041c00716cd02060038b1e80ef001c59a4073800e2ada01bc00716e900a60038ae0802b001c69d400d800e00348338d37180a0054005807702ca1d5c0144015800e358400a8072801b001c00680158b0e00da006c007009a2c0465880151af235d4a92800d1ac101de003801528ba10dc6ba4073800e00546bc8d75280605941f6807a802b001c658800700e6005404f8d74802b001c58080151ac201dc01293390ee207bc6024077800e01cc0028c6f001e007400a8d61160226a4602809f252a35d41f481ef066a1d245cc8bc51a2e3bf41d88619289e1a12039c007002a358469b9067252200dc3ad8c0503de01ca00ac00716020054012804d196206740b295251a6e419c00d80290ea61c1c3e48670809b001c0264075875a0392037c493004901ae3248906800f00140034069924e009202dc5170049014e909802480a30044586402381ba008a020d0091a7204bc70490668077114c099402d8b1200b201cc0e702c900b686e84ff0299005e00a80248013190455b40078082161c003816d00a2005c646400780824cf42b0802d000e00e4004801702ca00ec10380b71c4e49fc094403b801e086419c8c231db62852004c2310076192c004883500b6037a003c02d0082158401d933d0c96014c0478007076208c4009805b802e19240824053802e014c02d833918ea31345db8ab90b722f5a02dc16509de4eda029c02d02ca1394029862f0c9a1efc3aa83391cba312440f812f073a1b3c02bc0690049014e3178653067251445d48a95025e014c367802480a7158404e402d8672014c020816500ae1354279802d03f230d400b84610b6e318c7158c5a80af059402b801700b6308c9a38c4d11b630fa02dc057002e014c0b2805b189a2edc2dc860b073a01a481b943528a1016e95587c7268e16e45d4867d1759015e029933d0082003c325816500ae0e6c1b38a1b13ee005c23285b928b2086202bc48118464d1c6118017176e318c61f834b0a7a2ae404d8d831d95014e99e8041001e059417080170672524c63a8cbd0ca619343df80530736308c3a140538672058c62f4041812601049c5816d002e0874317864d0f8a1e3c3df8011020e17341c287a1062a0364585404182da005c10e862f0022059432687c50f7a1a1c3af804100a6015c16880252966041a02bc64b029a1c0400b805705d2192412680bc80af30ec00b821d0022059446a810680a700440d34041802e0874317864d0f8e0594020867d0229010600b821d0c5e19343df8755029a0594005820728b630ec0378069073a407a01ec5c500f500c62308164804b00140208053007a014c020804d0082014c57580311a0a059402d83b11a4a04bc2b5839d18ae01ec31f805717e216e4180896d1fd2327c03a80f70036524486385af00d635149d8802509aa23cc1df86a70aba156c3938f151de208bc22d8469047e0662035c01b0985016e029804100f600c46828c5706022bac02d8d45000e34940358c9e80eb1714787406b825e136401486a70ea608a473c815e80b7015c029804117e216e423283ed01ee2fc42dc8fe9262616f42df8d4f06523cc4064403180a601045f88aeb00ae026c02d8d4502ca3fa464f835f00621e9c1f487ed00f616f42df92a51a9d016e020805300b62fc2021c04302c9016e020805300b63494a92804c80b70594020805315d6015c09780430746)))) (q (q (ReplayFast.packedGroup 6 0x44088802f0b76161c041402f8022161c0404027808e199a004c027001a16d40048089019600bc06980d901c2498400281268013009c00685b500120352017c027001a16d4004800b01a9009e0048561005e0054246803f004e15cc02b80970a5e00c42de931b0fc21dac28783e9029d00c6004802f002a00fc02b80970a5e15842d383e927ee0024017801500621db43ab848d000e05142514057831200c2013c009005e0054018803f267a0e740a290f70ea61da401383e907f20ac49c480bf003605d4338855119060132013c561001200bc1ce8015028a43dc3a9875f075a00fc812802702da1a7403d801b04a21a4404b403f8ac2058402b85ad028a0e74143803e8063002401780150ac21e9401881610b5a0a1c02b839d007f43dc3a98707004a065c93a80a48063002401780c70a421e942808ddd00f60944849402f8b0e083c1e4800b0a0250e40448561000a0044324812b025a1162004c07b0b72002429c85f1022216c4006810509da158410a80cb003616bc08e820f202e13b428082511e75008687b877b005100262dc80d3000e16e405585b1001a17c40888edf01b203842b0848d028a128c3a98065002e05841a44001804200c40a180090cb214e4000802f0e86006c414402f81f600bc099939c806302240008015091a008429c87a5001219640a1939f01c500060008491004214840048143011210e4071803101cd000600480210a7219640a1808900021ec437b803f01ea038406a810302f20c8c008809505461e9c32c817118fa113c0f481b50a4e49ec4e881e0807f002432c81430112008429c80010f621bdc151877d00c6039c01f8323024206e40bf84d50226152201fc143001219643dc8707054a00fc93a40638286002432c8089004214e400087b10dee0a8c3d3809b01c6118c0bc832304520aa42fd80a102920032000c009009a008429c814301120a8c397800101ce018c090817f00d213541ce8113005201ea000c659263e1d1c03785690a7200040718063024201a41ce81130841018e32c865d0d8606fc01fc19700a50006037853902f24a6400083e9026a0b040b1403182e20542014c25102c90086044802101e2031c00b80090606124406a80e3013606745738007037e003403286b880430084048800f003a001c00b800d0012549401480f501c203641f7819d00c605148874029801200340568031007e1e6c3cc86c30e921e5c0ee8063005102b607380fb033a051438b8f36812300240028021001a050c06080eb01a6529c062828f01220524072809b015a0acc37286e30dee1c1c3c4832324ea16740a08197028d02b604d800d051e0c3c05695090fb63a9c18a82791d3902b61bd81e700f607049e0824881230084006800906aa53fc3868791006500fe00680090067092403d40218066004401f80810ac24cf400b800f003a0014010817d2a4a05a407a80d901fe038400d809100c616bc34f4091803626ec87a80b1022d00fe019803f0012001400b800f003a549400d807b0ac24cf4010817d02d203fc2d78ddd024a094434b80e6807f00240028125012100ce00480eb01a6039404d80ad007e00cc3a040ad81a603ac072809b011214f40af807b078a010a02dc1132625010e240811304a23af201fc03103be4a5c1ce83e907de0034906832912fa4a92004c03f015a02ac04480a5001e007400480ef000e549401884910126018c25387590e8e077c04540098012050c0568089014a4c343a4803f0156022c5e283ef015e003201fc0090112005c05280ab01de02b407e874901162f141f48043012601bc02d40098caa003429e808b0012022405280ad0cae005c0778463007d05e63e88749024201bc25c839d022610641f4805a82eb006c33641438112044207bc0f7066a020a09fc7b10dee0c441148142827b1b44000413381f604bc073403b807602ca04cc09900e504c61ce80110246060203bc31100220c0403b41299e6e0032030c07b00c20032092c017092201ec0038129081e0492094c19d0136019435c81be824b04f40389525006204a201ec03d047902be3db80a10e8e08a45e2915b015d047e045812f012501860858060822f05b4315410d88a225d2082c0d30296035207fc0710fb64bf494592448187001c00b80bb821e055a04cc08f013603da04bc0cb0b7202fa004c009015501c62c4804c80db045c3154009813602b2003c17b0176001c10385890219001e003858902f5001e05d810d00da001c09788a9001205140458303020a04c409280170cae022408c811d031a06240bc80e706aa00c4031902111e61d643a987470e0e1064210900f242a0fac1c38097033e0a24146809880db001c01d812f0116194c05d811d031a19743888071001a01b408f4071817604740c686530cba1c44002813306ae375c31d828700e2239201dc12f0109001e05d817b023a063407f80b30ca600a401d82f705c6024c09f81b7000e030c86b413f817604740c686530cba1c443d1811f800a04ca003c11d217a0a1c064800681ff05ec01d82f5017600a407f810d0242005c00d817d02d22b149678189023e029c34b403b817600a4086811d024249141aa80930322022400b801b11520db47e58169033a1c343a3934b031219b422b81d725fa2c5407d813f0076077c49281751d05064605d8093023a) (q (ReplayFast.packedGroup 5 0x2400780011c1e005c00d837b242203248ce805312ea4a9200dc00b0012003c026820303fa061c0c580d1003601a407c86ad05d5005e0058009001e00540008e0f009a005c10181fd01a2006c0bf8685030a03e200dc00112ea1f4a00bc015001601341bd81e30002484400480c902a64a948ce8ff8802b161c005400f8012159c007802b02a9003e1fe8001000a01aa005c00f0b1a002c00d801d002e543410b804f24d600242c68139226a0f241d88d51002a017c01c860101910056004801d1b42005c9359135001e12b400a401d8b1a002c004801d01521c8a00ec58d001e002c00dc0110102036c04180dd024616ec02040178012003c2c6800b002e37bc0878131001254dc00bc0170012003c2c6800b0ae201a405a91350ada49ac0b394d907d2006c95b84bb0916141c287876d0dee00742d486010bba53d402580a3000a02e41b880f2803b16342b680d7226a0f242b8822900f646cc076807f010e001403b8011036e03a200dc10d12ea41fc06440178012003c2c6800b0ae201a489a807b1dfa05ac9d98005001a041c05a80171d8a03da00bc099092201e200ac16f0a81003e044858c8013002400a80aa8013005c00a808b012600240078615022a1a9a007c015001e047c21b86f7000a027a004c0150126005c077811f0012006c05e8c890eae4a4200dc0150452005c077800f0012000400d8075029601ec33685bd248200bc9894017803a001c00a8009002e024c32b8156803b00540498009000e02ea00ac00f00120054018801d000a00940198084804b002432c80150062001400e802502ae0272012c0090cb20c0c00a80310f721c1c7e5900f032e00ec01b94ff004a003201dc65900121ee438392150606197437d801500620c44114803729fe0a94006853d027a0ca201bc00902ae0362018c00702810076000801d0312002432c87d10d821ee43838769009a057400a82cf020203942479127100606747e587210a260724161929d087e07d200ec0090cb2005400b8157059d00560048659001e0c0c2f8801d002a02cc01d813f0212018200ac01d0cb200243a187e10062001400a4031800a003c01880090067063c03940318012196400787b70f220014018800d0b823c3c019808e80630c0c32c8009025e04fa00ec01b0cb20024148800e802b003c059803d01bd003e008800f0b0e003c0058037091a003c04480db0ca6002467f812d254d003e0528015001e031c32c80090fa21d6c08c9290801f029406a8007002a038c007801d040e00fc0188753234e4c8201fc0150012030a018c707091e06740328128805f195c00b81150a0209446cb40098012) (ReplayFast.packedGroup 4 0x16e400b80111631005e00680150296196400785b90b620c0c0088001003213540048b1316361a9c14c8020802b003400880150296000c53f8659001e16e453d401580020224009c58900f9003e00086430981003600880010b1200040228355005a002407782cf151204bc00c84d5029a123425187530e0e48541438005165a0d340cb86410fde155c18186a7045200343218329019248346ee8b85111225642d782510d2d0036000802d0b1200340088b16801b0004044802d0b120b2c0068011170d0036000802d01de02240248001051e0c0c0168011170a16fc2ac824306aa0112005c14b04290026000801909fa0534001c58900030054026800b001e000c006807b0012004c0008efd03f20ec477389c7024204dc09a81870452019c6f880b707d2056c1b4808d06221be437987910ed220fc0c140138016005c00483b11dce271ca27823300261a14002806b00cd005e00780030216003432a810700ba016c0f580c6801f002c004952500e1000e026800b00120564004804d2a4a001400a81130902003c1e4800b00f6000c17182f50222029c1288043002e365449f401781aa03c404d80e28007000432480150226120400783c900f6005c06780cd0ac214f400190af04a2010c816809906320c547c4906922ba53840364017802a))) (q (ReplayFast.packedGroup 3 0x1904008800904ee003400c84d5170a001c1678b8d04a212342518753216e1d7c2688585062e4d2403e40058002004413b81d300020044006801909aa00240028b29166e2cbc53e80590a5209446f09356800f001c0068009059e04bc02a400f800e002403e814b14bd00360008089001a0044009400d8002162400b800d0296006c00a800f0b72014200ac001002a0024321865500222cf45a1812f0ac216bc6c3401b8002005c006814b002a0024321811b0036003c32a8011167a2d045a1812f0ac216bc1288d848037000401680890e7e120400b85b9003e2c3401a937306f60da419a8ba2802f00340a58659001e) (q (ReplayFast.packedGroup 2 0x1600080070022003400c84d5000a4a449ab8585001e2a4c545821500f9001600087530ebe123400380050c820c4c008815d001a006426a8013027609442688319044212343a9875f04a21334293852b0eaa1df43ac878f0e66052c014858302ee15240b985c70045004e3af90b70a52009a003c001000a) (ReplayFast.packedGroup 0 0x3029a00040088009001a006426a8007000a2dbc5bb800b0441)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34753 : (runProg 6 (evenMask 217) (s34753,get4 s34753 0) p34753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h94 h96 h100 h107 h111 h114 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3984 u86 86),(R Z7549 u111 111),(R u1 Z4 1)⟩,⟨(R u96 Z794 96),(R Z4776 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1911,(R (R Z5305 u86 86) u115 115),Z1911,Z1911⟩,⟨(R u116 Z2910 116),Z6807,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4162,Z7814,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1012 116),(R (R Z4909 u78 78) u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2077 u100 100),(R (R (R Z5527 u93 93) u100 100) u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),(R Z4394 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5052 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5728,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3583,Z7075,Z3583,Z3583⟩⟩,⟨⟨Z579,Z4662,Z579,Z579⟩,⟨(R u1 Z1666 1),Z5170,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),Z6031,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3761,Z7266,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4023,Z7604,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4811,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u46 46),(R Z5444 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2956 121),Z6851,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R (R Z4199 u86 86) u93 93),(R Z7850 u111 111),Z270⟩,⟨Z1079,(R (R Z4934 u78 78) u86 86),Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5565 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,Z6964,Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4486 u100 100),Z440,Z440⟩,⟨Z1381,(R Z5072 u86 86),Z1381,Z1381⟩,⟨(R u43 Z2402 43),(R Z5763 u115 115),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3633,Z7117,Z3633,Z3633⟩⟩,⟨⟨Z618,(R Z4706 u115 115),Z618,Z618⟩,⟨Z1714,Z5192,Z1714,Z1714⟩,⟨Z2757,Z6715,Z2757,Z2757⟩,⟨Z3824,Z7294,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4062 u78 78),Z7662,(R u65 Z62 65)⟩,⟨Z938,(R Z4846 u100 100),Z938,Z938⟩,⟨(R u7 Z1993 7),Z5465,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6877,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4315 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z4975 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2198 43),(R Z5660 u100 100),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3456,(R Z7019 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4540,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5110 u93 93) u115 115),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2472,(R Z5818 u115 115),Z2472,Z2472⟩,⟨Z3671,Z7158,Z3671,Z3671⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4733 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u43 Z1779 43),(R (R Z5233 u86 86) u93 93),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2827,Z6737,Z2827,Z2827⟩,⟨Z3860,(R Z7396 u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4113 u78 78),(R Z7731 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z4886,Z973,Z973⟩,⟨Z2042,Z5492,Z2042,Z2042⟩,⟨Z3231,Z6897,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z341 7),Z4356,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,(R Z5019 u78 78),Z1177,Z1177⟩,⟨(R u43 Z2248 43),(R (R Z5698 u100 100) u115 115),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3524,Z7049,Z3524,Z3524⟩⟩,⟨⟨(R u28 Z549 28),Z4587,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1578 u32 32),Z5141,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5848,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3718,(R Z7212 u111 111),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z745 71),(R Z4754 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R Z5267 u86 86),Z1836,Z1836⟩,⟨Z2860,(R Z6761 u111 111),Z2860,Z2860⟩,⟨Z3882,Z7494,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3993 u93 93),Z7567,(R u1 Z12 1)⟩,⟨(R u96 Z804 96),(R Z4781 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1921,(R Z5310 u86 86),Z1921,Z1921⟩,⟨(R (R Z2928 u118 118) u128 128),Z6813,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4171 u115 115),(R Z7820 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R Z4914 u78 78),Z1025,Z1025⟩,⟨(R Z2082 u100 100),(R (R Z5531 u93 93) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3337,Z6933,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),(R Z4408 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5056 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u100 100),Z5734,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3591,Z7084,Z3591,Z3591⟩⟩,⟨⟨Z587,Z4667,Z587,Z587⟩,⟨(R u65 Z1689 65),Z5175,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u114 Z2707 114) 116),Z6155,(R u116 (R u114 Z2707 114) 116),(R u116 (R u114 Z2707 114) 116)⟩,⟨Z3784,Z7273,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,(R Z7609 u111 111),(R u65 Z32 65)⟩,⟨Z864,(R Z4816 u93 93),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5450 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z6858,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4224 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1088,(R (R Z4954 u78 78) u100 100),Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5578 u93 93) u115 115),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3422,Z6975,Z3422,Z3422⟩⟩,⟨⟨Z453,(R Z4500 u100 100),Z453,Z453⟩,⟨Z1387,Z5092,Z1387,Z1387⟩,⟨(R u43 Z2407 43),Z5772,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3649,(R Z7125 u111 111),Z3649,Z3649⟩⟩,⟨⟨Z625,Z4716,Z625,Z625⟩,⟨(R Z1735 u50 50),(R Z5212 u86 86),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6720,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3828,Z7303,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4068 u78 78) u93 93),Z7672,(R u65 Z66 65)⟩,⟨Z943,Z4857,Z943,Z943⟩,⟨(R u71 Z2007 71),Z5470,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u107 107) u115 115),Z6884,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z329 71),Z4330,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z4994 u78 78) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2207 43),(R Z5668 u100 100),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3471,(R Z7028 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u43 Z503 43),Z4551,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1464,(R Z5114 u93 93),Z1464,Z1464⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5830 u115 115),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3677,Z7169,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4739 u78 78) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z5253 u86 86) u100 100) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2833,Z6742,Z2833,Z2833⟩,⟨Z3864,Z7427,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z156,(R Z4118 u78 78),Z7777,Z156⟩,⟨(R u28 Z981 28),(R Z4895 u115 115),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2049,(R Z5501 u115 115),Z2049,Z2049⟩,⟨(R Z3235 u64 64),Z6902,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4361,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5032 u78 78),Z1198,Z1198⟩,⟨(R u43 Z2252 43),(R Z5702 u100 100),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3534,Z7055,Z3534,Z3534⟩⟩,⟨⟨Z555,Z4636,Z555,Z555⟩,⟨(R u96 Z1586 96),Z5147,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2551 121),Z5852,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3733,Z7226,Z3733,Z3733⟩⟩,⟨⟨Z762,Z4760,Z762,Z762⟩,⟨Z1871,(R Z5275 u86 86),Z1871,Z1871⟩,⟨(R Z2873 u115 115),(R Z6776 u111 111),(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨Z3886,Z7507,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4007,Z7581,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4801 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z5421 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2942 57),Z6822,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,Z4180,Z7826,Z247⟩,⟨Z1044,(R Z4919 u78 78),Z1044,Z1044⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5540 u93 93),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3357,Z6942,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5062 u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R Z2318 u46 46),(R Z5744 u115 115),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3596,Z7096,Z3596,Z3596⟩⟩,⟨⟨(R Z596 u92 92),Z4672,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1698 65),(R Z5184 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2729,Z6431,Z2729,Z2729⟩,⟨Z3801,Z7278,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4043,(R Z7615 u111 111),(R u1 Z36 1)⟩,⟨(R u114 Z894 114),(R Z4823 u93 93),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5454,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4236 u86 86) u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1100 u30 30),(R Z4959 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2177,(R Z5582 u93 93),Z2177,Z2177⟩,⟨Z3428,Z6987,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z460 26),(R Z4505 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1391 u92 92),Z5098,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u43 Z2414 43),(R Z5781 u115 115),(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨Z3654,Z7146,Z3654,Z3654⟩⟩,⟨⟨(R Z651 u93 93),Z4722,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1755 114),(R Z5218 u86 86),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u62 Z2774 62),Z6726,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3833,Z7325,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4082 u78 78),Z7707,(R u65 Z70 65)⟩,⟨Z964,Z4865,Z964,Z964⟩,⟨(R u71 Z2019 71),(R Z5483 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6888,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4340,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z5004 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2213 43),(R Z5680 u100 100),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3500,Z7038,Z3500,Z3500⟩⟩,⟨⟨Z525,Z4564,Z525,Z525⟩,⟨(R Z1472 u30 30),(R Z5131 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z5834,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3696,Z7190,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R Z4744 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R (R Z5257 u86 86) u100 100),Z1820,Z1820⟩,⟨Z2842,Z6749,Z2842,Z2842⟩,⟨Z3874,(R Z7458 u111 111),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z166,Z4131,Z7797,Z166⟩,⟨Z997,Z4899,Z997,Z997⟩,⟨Z2055,Z5505,Z2055,Z2055⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6909,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4366,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1213 96),(R Z5039 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2258,(R Z5706 u100 100),Z2258,Z2258⟩,⟨Z3550,Z7061,Z3550,Z3550⟩⟩,⟨⟨(R u28 Z560 28),Z4643,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1605 u93 93),Z5153,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 (R u114 Z2602 114) 116),(R Z5867 u115 115),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3739,(R Z7235 u111 111),Z3739,Z3739⟩⟩,⟨⟨(R Z779 u32 32),Z4765,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1893,(R Z5290 u86 86),Z1893,Z1893⟩,⟨Z2878,Z6789,Z2878,Z2878⟩,⟨(R Z3973 u78 78),Z7518,(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R Z7585 u111 111),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4806,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),(R Z5427 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2946 57),Z6835,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z264,Z4184,(R Z7834 u111 111),Z264⟩,⟨(R Z1072 u86 86),(R (R Z4926 u78 78) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2126 121),(R Z5550 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z6955,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R Z4420 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1349 28),(R (R Z5068 u86 86) u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5750,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3611,Z7106,Z3611,Z3611⟩⟩,⟨⟨Z602,(R Z4701 u115 115),Z602,Z602⟩,⟨(R u65 Z1704 65),Z5188,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,Z6675,Z2740,Z2740⟩,⟨Z3808,(R Z7287 u111 111),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4051 u78 78),(R Z7627 u111 111),(R u1 Z40 1)⟩,⟨Z921,(R Z4839 u100 100),Z921,Z921⟩,⟨(R u7 Z1986 7),Z5460,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6868,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4247 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z4965 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5586 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3451,Z7015,Z3451,Z3451⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4510 u100 100),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5103 u93 93) u100 100),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2454,Z5785,Z2454,Z2454⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩,⟨⟨Z663,Z4729,Z663,Z663⟩,⟨(R Z1760 u100 100),(R (R (R Z5223 u86 86) u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2787 62),Z6733,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3840,(R Z7380 u111 111),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4095 u78 78),Z7714,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u115 115),(R Z4878 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2035,Z5487,Z2035,Z2035⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6893,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4350 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5014 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2244 43),(R (R Z5688 u100 100) u115 115),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3506,Z7042,Z3506,Z3506⟩⟩,⟨⟨(R Z544 u107 107),Z4582,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1568,(R Z5136 u100 100),Z1568,Z1568⟩,⟨(R u57 Z2518 57),(R Z5844 u115 115),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,(R Z7199 u111 111),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z733 71),(R Z4749 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R (R Z5263 u86 86) u115 115),Z1827,Z1827⟩,⟨Z2853,Z6756,Z2853,Z2853⟩,⟨Z3878,Z7469,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4150,Z7802,(R Z190 u100 100)⟩,⟨(R u116 Z1003 116),Z4903,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2070,(R (R Z5521 u93 93) u100 100),Z2070,Z2070⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z369 71),(R Z4383 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1227,(R (R Z5048 u78 78) u115 115),Z1227,Z1227⟩,⟨Z2280,Z5714,Z2280,Z2280⟩,⟨Z3568,Z7068,Z3568,Z3568⟩⟩,⟨⟨(R u28 Z565 28),Z4648,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5165,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2632,Z5871,Z2632,Z2632⟩,⟨Z3756,Z7261,Z3756,Z3756⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4770 u86 86) u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1900,(R Z5296 u86 86),Z1900,Z1900⟩,⟨(R (R Z2900 u52 52) u64 64),Z6799,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3978,Z7541,Z3978,Z3978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,Z7551,(R u1 Z5 1)⟩,⟨(R u96 Z801 96),(R Z4777 u86 86),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1914,(R Z5307 u86 86),Z1914,Z1914⟩,⟨(R u116 Z2911 116),Z6809,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4163,(R Z7816 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1015 116),(R Z4910 u78 78),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2078 u100 100),(R (R Z5528 u93 93) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5053 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5729,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3585,Z7078,Z3585,Z3585⟩⟩,⟨⟨Z581,Z4663,Z581,Z581⟩,⟨(R u1 Z1669 1),Z5171,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2638 u52 52),Z6083,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3762,Z7267,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4024,Z7605,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4812,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z5446 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6852,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4200 u86 86) u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1080,(R (R Z4935 u78 78) u86 86),Z1080,Z1080⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5569 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3390,Z6966,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z446 26),(R Z4488 u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1384,(R Z5088 u93 93),Z1384,Z1384⟩,⟨Z2404,Z5765,Z2404,Z2404⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩,⟨⟨Z620,(R Z4707 u115 115),Z620,Z620⟩,⟨Z1723,(R (R Z5208 u86 86) u93 93),Z1723,Z1723⟩,⟨Z2758,Z6716,Z2758,Z2758⟩,⟨Z3825,Z7298,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4063 u78 78),Z7663,(R u65 Z63 65)⟩,⟨Z940,(R Z4847 u100 100),Z940,Z940⟩,⟨(R u7 Z1995 7),Z5466,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R Z6878 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4316 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2200 43),(R Z5661 u100 100),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4545,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5111 u93 93),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5820,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3672,(R Z7160 u111 111),Z3672,Z3672⟩⟩,⟨⟨Z705,(R (R Z4734 u78 78) u86 86),Z705,Z705⟩,⟨Z1788,(R (R Z5247 u86 86) u100 100),Z1788,Z1788⟩,⟨Z2828,Z6739,Z2828,Z2828⟩,⟨Z3861,Z7404,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4114 u78 78),Z7769,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z4887,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2044,Z5493,Z2044,Z2044⟩,⟨(R Z3232 u64 64),(R Z6898 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4357,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5020 u78 78),Z1182,Z1182⟩,⟨(R u43 Z2249 43),(R (R Z5699 u100 100) u115 115),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3527,(R Z7050 u111 111),Z3527,Z3527⟩⟩,⟨⟨Z551,Z4623,Z551,Z551⟩,⟨Z1579,Z5144,Z1579,Z1579⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5849,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3719,Z7220,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z748 71),(R Z4756 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u52 52),(R Z5270 u86 86),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2865,Z6763,Z2865,Z2865⟩,⟨Z3883,Z7496,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3995 u93 93),Z7569,(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z4782 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1922,(R Z5311 u86 86),Z1922,Z1922⟩,⟨(R u57 Z2938 57),Z6814,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u115 115),Z7822,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,(R (R Z4916 u78 78) u115 115),Z1027,Z1027⟩,⟨Z2083,(R Z5534 u93 93),Z2083,Z2083⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z404 1),(R Z4411 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5058 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,Z5735,Z2295,Z2295⟩,⟨Z3593,Z7088,Z3593,Z3593⟩⟩,⟨⟨Z590,Z4668,Z590,Z590⟩,⟨(R u65 Z1692 65),Z5176,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2710 116),Z6175,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3786,Z7274,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4040,Z7612,(R u65 Z33 65)⟩,⟨(R u26 Z869 26),(R Z4818 u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1973 u118 118),(R Z5451 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6859,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4227 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1089,(R Z4955 u78 78),Z1089,Z1089⟩,⟨Z2164,(R (R Z5579 u93 93) u115 115),Z2164,Z2164⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨(R u26 Z456 26),(R Z4501 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1388 u92 92),Z5094,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u43 Z2408 43),Z5773,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3651,Z7127,Z3651,Z3651⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4719,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1743,(R Z5214 u86 86),Z1743,Z1743⟩,⟨(R (R Z2769 u118 118) u125 125),Z6723,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3829,(R Z7304 u111 111),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4074 u78 78) u100 100),Z7681,(R u65 Z67 65)⟩,⟨Z944,Z4860,Z944,Z944⟩,⟨(R u71 Z2010 71),Z5471,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4331,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z4995 u78 78) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2208 43),(R Z5669 u100 100),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3472,(R Z7031 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z514,Z4559,Z514,Z514⟩,⟨(R Z1469 u30 30),(R Z5127 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2498,(R Z5831 u115 115),Z2498,Z2498⟩,⟨Z3689,Z7173,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R Z4740 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R Z5254 u86 86) u100 100),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2834,Z6744,Z2834,Z2834⟩,⟨Z3866,(R Z7431 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z162,(R Z4120 u78 78),Z7778,Z162⟩,⟨Z982,(R Z4896 u115 115),Z982,Z982⟩,⟨Z2052,(R Z5502 u115 115),Z2052,Z2052⟩,⟨Z3255,Z6903,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z362 71),Z4362,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u32 32),(R Z5034 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2253,(R Z5703 u100 100),Z2253,Z2253⟩,⟨Z3545,Z7056,Z3545,Z3545⟩⟩,⟨⟨(R u28 Z556 28),Z4640,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1588 96),Z5149,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u116 (R u114 Z2589 114) 116),(R Z5863 u115 115),(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3735,Z7227,Z3735,Z3735⟩⟩,⟨⟨Z769,Z4761,Z769,Z769⟩,⟨Z1873,(R Z5276 u86 86),Z1873,Z1873⟩,⟨(R Z2874 u115 115),Z6785,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R Z3927 u100 100),Z7508,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,Z7582,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4802,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5423 u93 93),Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z6831,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z261,Z4181,(R Z7827 u111 111),Z261⟩,⟨Z1046,(R Z4920 u78 78),Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z5541 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z6947,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5063 u86 86),Z1341,Z1341⟩,⟨(R Z2320 u46 46),(R Z5745 u115 115),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3606,Z7099,Z3606,Z3606⟩⟩,⟨⟨(R Z597 u92 92),(R Z4695 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1700 65),(R Z5185 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2732,Z6615,Z2732,Z2732⟩,⟨Z3803,Z7283,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,Z7617,(R u1 Z37 1)⟩,⟨(R u114 Z906 114),(R Z4824 u93 93),(R u114 Z906 114),(R u114 Z906 114)⟩,⟨Z1977,Z5456,Z1977,Z1977⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6864,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),(R (R Z4961 u78 78) u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5583 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3443,Z6988,Z3443,Z3443⟩⟩,⟨⟨Z462,(R Z4506 u100 100),Z462,Z462⟩,⟨(R Z1392 u92 92),Z5099,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u43 Z2418 43),(R Z5782 u115 115),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3656,Z7147,Z3656,Z3656⟩⟩,⟨⟨Z653,Z4723,Z653,Z653⟩,⟨Z1756,(R Z5219 u86 86),Z1756,Z1756⟩,⟨(R u62 Z2780 62),Z6727,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,(R Z7329 u111 111),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u78 78),Z7708,(R u65 Z71 65)⟩,⟨(R Z966 u115 115),Z4866,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2022 71),Z5484,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6889,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,Z4341,Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z5005 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2215 43),(R Z5684 u100 100),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3501,Z7039,Z3501,Z3501⟩⟩,⟨⟨Z540,(R Z4571 u115 115),Z540,Z540⟩,⟨Z1473,(R (R Z5133 u100 100) u115 115),Z1473,Z1473⟩,⟨(R (R Z2505 u111 111) u128 128),Z5835,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3707,Z7195,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4746 u78 78) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z5258 u86 86),Z1822,Z1822⟩,⟨Z2843,Z6751,Z2843,Z2843⟩,⟨Z3875,Z7461,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z184,(R Z4136 u93 93),Z7798,Z184⟩,⟨Z999,Z4900,Z999,Z999⟩,⟨Z2058,Z5506,Z2058,Z2058⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6911,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4368,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1217 96),(R Z5040 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2259,(R Z5707 u100 100),Z2259,Z2259⟩,⟨Z3563,Z7064,Z3563,Z3563⟩⟩,⟨⟨(R u28 Z562 28),Z4644,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5154,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z5868 u115 115),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3741,Z7241,Z3741,Z3741⟩⟩,⟨⟨Z780,Z4766,Z780,Z780⟩,⟨Z1894,(R Z5291 u86 86),Z1894,Z1894⟩,⟨Z2888,Z6793,Z2888,Z2888⟩,⟨(R Z3974 u78 78),(R Z7519 u111 111),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,Z7587,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4808 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1946 u46 46),(R Z5428 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2947 57),(R Z6836 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,Z4188,(R Z7843 u111 111),Z267⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4927 u78 78) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5562 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z6958,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z4472 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5069 u86 86),Z1358,Z1358⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5751,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩,⟨⟨Z605,(R Z4702 u115 115),Z605,Z605⟩,⟨Z1706,Z5189,Z1706,Z1706⟩,⟨Z2741,(R Z6679 u111 111),Z2741,Z2741⟩,⟨Z3809,Z7289,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4052 u78 78),Z7636,(R u1 Z41 1)⟩,⟨Z924,(R Z4842 u100 100),Z924,Z924⟩,⟨(R u7 Z1987 7),Z5461,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6869,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4248 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5655 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3452,Z7016,Z3452,Z3452⟩⟩,⟨⟨(R Z488 u78 78),Z4515,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1404 28),(R Z5104 u93 93),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2459,Z5786,Z2459,Z2459⟩,⟨Z3665,Z7154,Z3665,Z3665⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4730,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R (R Z5224 u86 86) u93 93),Z1765,Z1765⟩,⟨(R u62 Z2792 62),Z6734,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,Z7382,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4096 u78 78),(R Z7715 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z4880,Z970,Z970⟩,⟨Z2036,(R Z5489 u115 115),Z2036,Z2036⟩,⟨(R u62 Z3181 62),Z6894,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4351 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5016 u78 78) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2245 43),(R Z5690 u100 100),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3517,Z7044,Z3517,Z3517⟩⟩,⟨⟨(R Z545 u107 107),Z4583,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1569,(R Z5137 u100 100),Z1569,Z1569⟩,⟨(R u57 Z2521 57),(R Z5845 u115 115),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z7203,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R Z4750 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,(R Z5264 u86 86),Z1829,Z1829⟩,⟨Z2854,Z6757,Z2854,Z2854⟩,⟨Z3879,(R Z7471 u111 111),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4151,Z7808,(R Z191 u100 100)⟩,⟨(R u116 Z1006 116),(R (R Z4904 u78 78) u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2071,(R (R Z5522 u93 93) u100 100),Z2071,Z2071⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R Z4384 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1228 96),(R (R Z5049 u78 78) u115 115),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2281,Z5715,Z2281,Z2281⟩,⟨Z3570,Z7069,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z566 28),(R Z4654 u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5167 u115 115),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2633,Z5872,Z2633,Z2633⟩,⟨Z3758,(R Z7262 u111 111),Z3758,Z3758⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4772 u86 86) u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1902,(R Z5297 u86 86),Z1902,Z1902⟩,⟨(R Z2902 u64 64),Z6801,(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨Z3979,Z7542,Z3979,Z3979⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3991,(R Z7561 u111 111),(R u1 Z6 1)⟩,⟨Z802,(R (R Z4779 u86 86) u115 115),Z802,Z802⟩,⟨Z1919,(R Z5308 u86 86),Z1919,Z1919⟩,⟨Z2914,Z6810,Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4164,Z7818,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),(R Z4911 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2079 u100 100),(R (R Z5529 u93 93) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3328,Z6928,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4403 u93 93) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5054 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5730,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3586,Z7081,Z3586,Z3586⟩⟩,⟨⟨Z583,Z4665,Z583,Z583⟩,⟨(R u1 Z1672 1),(R Z5173 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u114 Z2703 114) 116),Z6143,(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,⟨Z3763,Z7268,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4030 u115 115),Z7607,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z4814 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z5447 u100 100),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6856,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4208 u86 86) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1082,(R (R Z4936 u78 78) u86 86),Z1082,Z1082⟩,⟨(R Z2160 u58 58),(R Z5570 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,(R Z6968 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4494 u100 100) u115 115),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1385,(R Z5090 u100 100),Z1385,Z1385⟩,⟨Z2405,Z5766,Z2405,Z2405⟩,⟨Z3642,Z7121,Z3642,Z3642⟩⟩,⟨⟨Z621,Z4712,Z621,Z621⟩,⟨Z1725,(R (R Z5210 u86 86) u100 100),Z1725,Z1725⟩,⟨Z2761,Z6717,Z2761,Z2761⟩,⟨Z3826,Z7299,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u78 78),Z7667,(R u65 Z64 65)⟩,⟨Z941,(R Z4848 u100 100),Z941,Z941⟩,⟨(R u7 Z1996 7),(R Z5468 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6880,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4322 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R Z4978 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2204 43),(R Z5662 u100 100),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3469,(R Z7024 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z493,Z4547,Z493,Z493⟩,⟨Z1458,(R Z5112 u93 93),Z1458,Z1458⟩,⟨(R (R Z2477 u46 46) u64 64),Z5821,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3674,Z7163,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z707 7),(R Z4736 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5248 u86 86) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2830,Z6740,Z2830,Z2830⟩,⟨Z3862,Z7416,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4115 u78 78),Z7771,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z4888,Z976,Z976⟩,⟨Z2047,(R Z5499 u115 115),Z2047,Z2047⟩,⟨(R Z3233 u64 64),Z6900,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1186,(R Z5029 u78 78),Z1186,Z1186⟩,⟨(R u43 Z2250 43),(R (R Z5700 u100 100) u115 115),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3530,Z7052,Z3530,Z3530⟩⟩,⟨⟨(R u28 Z552 28),Z4624,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1584 96),Z5145,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5850,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3721,Z7223,Z3721,Z3721⟩⟩,⟨⟨(R Z754 u111 111),Z4757,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1842 u52 52),(R Z5273 u86 86),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2866,Z6764,Z2866,Z2866⟩,⟨Z3884,Z7497,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3996 u93 93),Z7573,(R u1 Z15 1)⟩,⟨Z811,(R Z4783 u86 86),Z811,Z811⟩,⟨Z1923,(R Z5312 u86 86),Z1923,Z1923⟩,⟨(R u57 Z2939 57),(R Z6815 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4176,Z7823,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,(R Z4917 u78 78),Z1028,Z1028⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5538 u93 93),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3353,Z6938,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z4412 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R Z5059 u86 86) u93 93),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2310,Z5736,Z2310,Z2310⟩,⟨Z3594,Z7091,Z3594,Z3594⟩⟩,⟨⟨(R Z593 u92 92),Z4670,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1694 65),Z5177,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R (R Z2717 u100 100) u115 115) 116),Z6215,(R u116 (R (R Z2717 u100 100) u115 115) 116),(R u116 (R (R Z2717 u100 100) u115 115) 116)⟩,⟨Z3787,(R Z7275 u111 111),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4041,Z7613,(R u65 Z34 65)⟩,⟨(R u26 Z875 26),(R (R Z4821 u93 93) u115 115),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5452 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3018,(R Z6860 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R Z4228 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1095,(R Z4956 u78 78),Z1095,Z1095⟩,⟨Z2166,(R (R Z5580 u93 93) u115 115),Z2166,Z2166⟩,⟨Z3425,Z6978,Z3425,Z3425⟩⟩,⟨⟨(R u26 Z457 26),(R Z4502 u100 100),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1389 u92 92),Z5095,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u43 Z2412 43),(R Z5779 u115 115),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3652,Z7141,Z3652,Z3652⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4720,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u114 Z1744 114),(R Z5215 u86 86),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6724,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3830,(R Z7317 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4075 u78 78) u100 100),(R Z7682 u111 111),(R u65 Z68 65)⟩,⟨Z945,(R Z4863 u115 115),Z945,Z945⟩,⟨(R u71 Z2013 71),Z5472,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6886,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z5000 u78 78) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2210 43),(R Z5670 u100 100),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3473,(R Z7035 u111 111),Z3473,Z3473⟩⟩,⟨⟨Z520,Z4560,Z520,Z520⟩,⟨(R Z1470 u30 30),(R Z5128 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5832,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3690,Z7176,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),(R Z4741 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5255 u86 86) u100 100),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2836,(R Z6745 u111 111),Z2836,Z2836⟩,⟨Z3868,Z7437,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z163,(R Z4124 u86 86),(R Z7779 u111 111),Z163⟩,⟨(R u28 Z984 28),(R Z4897 u115 115),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2053,Z5503,Z2053,Z2053⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6905,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4363,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R (R Z5037 u78 78) u115 115),Z1205,Z1205⟩,⟨Z2254,(R Z5704 u100 100),Z2254,Z2254⟩,⟨Z3546,Z7059,Z3546,Z3546⟩⟩,⟨⟨Z557,Z4641,Z557,Z557⟩,⟨(R u96 Z1589 96),Z5150,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z5864 u115 115),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3737,Z7229,Z3737,Z3737⟩⟩,⟨⟨Z771,(R Z4763 u115 115),Z771,Z771⟩,⟨Z1874,(R (R Z5287 u86 86) u115 115),Z1874,Z1874⟩,⟨(R Z2876 u115 115),Z6786,(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨Z3942,Z7515,Z3942,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4010,Z7583,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4803,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z5424 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z6832,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z262,Z4182,Z7829,Z262⟩,⟨Z1049,(R (R Z4922 u78 78) u86 86),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R Z5547 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z6952,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R Z4418 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1346 28),(R Z5065 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2339,Z5747,Z2339,Z2339⟩,⟨Z3609,Z7100,Z3609,Z3609⟩⟩,⟨⟨(R Z598 u92 92),(R Z4698 u115 115),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1701 65),(R Z5186 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6635,Z2735,Z2735⟩,⟨Z3805,(R Z7284 u111 111),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,Z7623,(R u1 Z38 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4825 u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1981 7),Z5457,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6865,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4244 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),(R Z4963 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5584 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩,⟨⟨Z470,(R Z4507 u100 100),Z470,Z470⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5100,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u43 Z2420 43),Z5783,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3658,Z7148,Z3658,Z3658⟩⟩,⟨⟨Z654,Z4724,Z654,Z654⟩,⟨(R u114 Z1757 114),(R Z5220 u86 86),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z2781 62),Z6731,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,Z7334,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R Z4091 u78 78),Z7712,Z88⟩,⟨(R Z967 u115 115),Z4867,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R Z2024 u111 111),Z5485,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6890,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5010 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z5685 u100 100),Z2242,Z2242⟩,⟨Z3503,Z7040,Z3503,Z3503⟩⟩,⟨⟨(R Z541 u107 107),Z4575,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1553,(R Z5134 u100 100),Z1553,Z1553⟩,⟨(R (R Z2506 u110 110) u128 128),Z5836,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3708,Z7196,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R Z4747 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z5260 u86 86),Z1823,Z1823⟩,⟨Z2849,Z6752,Z2849,Z2849⟩,⟨Z3876,Z7463,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z188,(R Z4142 u100 100),Z7799,Z188⟩,⟨(R u116 Z1000 116),Z4901,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2059,Z5507,Z2059,Z2059⟩,⟨(R (R Z3263 u111 111) u125 125),Z6912,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4375 u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1225 96),(R Z5041 u78 78),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2260,Z5710,Z2260,Z2260⟩,⟨Z3564,(R Z7065 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u28 Z563 28),Z4645,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5155,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2626,Z5869,Z2626,Z2626⟩,⟨Z3750,(R Z7245 u111 111),Z3750,Z3750⟩⟩,⟨⟨(R Z781 u32 32),Z4767,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1897,(R Z5294 u86 86),Z1897,Z1897⟩,⟨Z2894,Z6794,Z2894,Z2894⟩,⟨(R Z3975 u78 78),Z7535,(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,Z7601,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4809,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),(R Z5429 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6848,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z268,(R Z4195 u86 86),Z7845,Z268⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4929 u78 78) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2131 u107 107),(R Z5563 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,Z6959,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4474 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5070 u86 86),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z5752,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3620,Z7113,Z3620,Z3620⟩⟩,⟨⟨Z609,(R Z4703 u115 115),Z609,Z609⟩,⟨Z1712,Z5190,Z1712,Z1712⟩,⟨Z2743,Z6687,Z2743,Z2743⟩,⟨Z3822,(R Z7291 u111 111),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4055 u78 78) u86 86),Z7639,(R u1 Z42 1)⟩,⟨Z926,(R (R Z4844 u100 100) u115 115),Z926,Z926⟩,⟨(R u7 Z1990 7),Z5462,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6874,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4252 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z4969 u78 78) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2194 43),(R (R Z5658 u100 100) u115 115),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3454,Z7017,Z3454,Z3454⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4528,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5105 u93 93),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2461,Z5787,Z2461,Z2461⟩,⟨Z3666,(R Z7155 u111 111),Z3666,Z3666⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4731,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u43 Z1770 43),(R (R Z5231 u86 86) u93 93),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2825,Z6735,Z2825,Z2825⟩,⟨Z3858,(R Z7389 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4103 u78 78) u115 115),Z7717,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z4881,Z971,Z971⟩,⟨Z2038,Z5490,Z2038,Z2038⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6895,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4354,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5017 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2246 43),(R Z5691 u100 100),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3519,Z7046,Z3519,Z3519⟩⟩,⟨⟨Z546,Z4584,Z546,Z546⟩,⟨(R Z1574 u32 32),Z5138,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2522 57),(R Z5846 u115 115),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3715,Z7204,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z739 71),(R Z4751 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z5265 u86 86),Z1831,Z1831⟩,⟨Z2855,Z6759,Z2855,Z2855⟩,⟨Z3880,Z7473,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4152,Z7811,(R Z192 u100 100)⟩,⟨Z1008,(R Z4906 u78 78),Z1008,Z1008⟩,⟨Z2072,(R (R Z5524 u93 93) u100 100),Z2072,Z2072⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨Z386,(R Z4391 u93 93),Z386,Z386⟩,⟨(R Z1231 u86 86),(R (R Z5050 u78 78) u115 115),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2284,Z5716,Z2284,Z2284⟩,⟨Z3581,Z7073,Z3581,Z3581⟩⟩,⟨⟨Z573,(R Z4655 u115 115),Z573,Z573⟩,⟨Z1659,Z5168,Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z6011,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3759,Z7264,Z3759,Z3759⟩⟩,⟨⟨(R u96 Z790 96),(R Z4773 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1903,(R (R Z5303 u86 86) u115 115),Z1903,Z1903⟩,⟨(R (R Z2903 u52 52) u64 64),Z6802,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3980,Z7546,Z3980,Z3980⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,Z7563,(R u1 Z7 1)⟩,⟨(R u96 Z803 96),(R Z4780 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1920,(R Z5309 u86 86),Z1920,Z1920⟩,⟨(R u116 Z2923 116),Z6811,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4170 u115 115),Z7819,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z4913 u78 78),Z1023,Z1023⟩,⟨(R Z2081 u100 100),(R (R Z5530 u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3335,Z6932,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4404 u93 93) u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5055 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5733 u115 115),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3589,Z7083,Z3589,Z3589⟩⟩,⟨⟨Z585,Z4666,Z585,Z585⟩,⟨(R u1 Z1678 1),Z5174,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u114 Z2705 114) 116),Z6151,(R u116 (R u114 Z2705 114) 116),(R u116 (R u114 Z2705 114) 116)⟩,⟨Z3773,Z7271,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4032 u115 115),Z7608,(R u65 Z31 65)⟩,⟨Z859,(R Z4815 u93 93),Z859,Z859⟩,⟨Z1957,(R (R Z5449 u100 100) u115 115),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6857,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4216 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1083,(R (R Z4952 u78 78) u93 93),Z1083,Z1083⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5571 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,Z6973,Z3415,Z3415⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4495 u100 100) u115 115),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1386,Z5091,Z1386,Z1386⟩,⟨(R u43 Z2406 43),Z5771,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3645,Z7124,Z3645,Z3645⟩⟩,⟨⟨Z623,Z4715,Z623,Z623⟩,⟨Z1727,(R Z5211 u86 86),Z1727,Z1727⟩,⟨(R (R Z2766 u118 118) u125 125),Z6719,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3827,Z7300,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4067 u78 78) u93 93),Z7669,(R u65 Z65 65)⟩,⟨Z942,Z4856,Z942,Z942⟩,⟨(R u7 Z1997 7),Z5469,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R Z6882 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4324 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z4991 u78 78) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2206 43),(R Z5665 u100 100),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3470,Z7027,Z3470,Z3470⟩⟩,⟨⟨(R u43 Z500 43),Z4548,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1461,(R Z5113 u93 93),Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z5822,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3675,(R Z7167 u111 111),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4737 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5251 u86 86) u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2832,Z6741,Z2832,Z2832⟩,⟨Z3863,(R Z7420 u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,(R Z4116 u78 78),Z7772,Z141⟩,⟨(R u28 Z978 28),(R Z4894 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2048,(R Z5500 u115 115),Z2048,Z2048⟩,⟨(R Z3234 u64 64),Z6901,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4359,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R (R Z5031 u78 78) u115 115),Z1195,Z1195⟩,⟨(R u43 Z2251 43),(R (R Z5701 u100 100) u115 115),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3531,Z7054,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z554 28),(R Z4631 u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1585 96),Z5146,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2550 121),Z5851,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3722,(R Z7224 u111 111),Z3722,Z3722⟩⟩,⟨⟨Z758,Z4758,Z758,Z758⟩,⟨(R Z1843 u52 52),(R Z5274 u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2872 u115 115),Z6772,(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨Z3885,(R Z7498 u111 111),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4002 u100 100),(R Z7575 u111 111),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4799 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R Z5419 u93 93) u100 100),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6818,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4178,(R Z7824 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z4918 u78 78),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z5539 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R Z4414 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5061 u86 86) u100 100),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2316 u46 46),Z5737,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3595,(R Z7092 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R Z595 u92 92),Z4671,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1695 65),(R Z5183 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6331,Z2719,Z2719⟩,⟨Z3789,Z7277,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4042,Z7614,Z35⟩,⟨(R u26 Z881 26),(R Z4822 u93 93),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5453 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6862,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4235 u86 86) u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1098 u30 30),(R Z4958 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,(R Z5581 u93 93),Z2171,Z2171⟩,⟨Z3427,Z6985,Z3427,Z3427⟩⟩,⟨⟨(R u26 Z459 26),(R Z4503 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1390 u92 92),(R Z5097 u115 115),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u43 Z2413 43),(R Z5780 u115 115),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3653,Z7145,Z3653,Z3653⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4721,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u114 Z1746 114),(R (R Z5217 u86 86) u115 115),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2771 u125 125),Z6725,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3831,Z7320,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4076 u78 78) u100 100),Z7705,(R u65 Z69 65)⟩,⟨Z948,Z4864,Z948,Z948⟩,⟨(R u71 Z2016 71),Z5481,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3105 116),Z6887,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4338,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5001 u78 78) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2212 43),(R Z5671 u100 100),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩,⟨⟨Z522,Z4562,Z522,Z522⟩,⟨(R Z1471 u30 30),(R Z5130 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z5833,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3691,(R Z7185 u111 111),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R Z4743 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R (R Z5256 u86 86) u100 100),Z1819,Z1819⟩,⟨Z2839,Z6748,Z2839,Z2839⟩,⟨Z3873,Z7454,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z164,Z4130,Z7787,Z164⟩,⟨(R u28 Z987 28),Z4898,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2054,Z5504,Z2054,Z2054⟩,⟨(R (R Z3259 u125 125) u128 128),Z6906,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4364,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u32 32),(R Z5038 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2256,(R Z5705 u100 100),Z2256,Z2256⟩,⟨Z3547,Z7060,Z3547,Z3547⟩⟩,⟨⟨(R u28 Z558 28),Z4642,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1598,(R Z5152 u115 115),Z1598,Z1598⟩,⟨(R u114 Z2596 114),(R Z5866 u115 115),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3738,Z7231,Z3738,Z3738⟩⟩,⟨⟨Z773,Z4764,Z773,Z773⟩,⟨Z1879,(R Z5289 u86 86),Z1879,Z1879⟩,⟨(R Z2877 u115 115),Z6788,(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z3947,Z7517,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,Z7584,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4805,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R (R Z5426 u93 93) u115 115),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6834,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z263,Z4183,(R Z7831 u111 111),Z263⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z4925 u78 78) u86 86) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z6954,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4419 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1347 28),(R Z5066 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5748,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3610,Z7103,Z3610,Z3610⟩⟩,⟨⟨Z599,(R Z4699 u115 115),Z599,Z599⟩,⟨(R u65 Z1703 65),Z5187,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,Z6639,Z2738,Z2738⟩,⟨Z3806,Z7286,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4048,(R Z7624 u111 111),(R u1 Z39 1)⟩,⟨Z917,(R Z4838 u100 100),Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z5459 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z6866 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4245 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z4964 u78 78),Z1129,Z1129⟩,⟨(R Z2186 u122 122),(R Z5585 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3447,Z7011,Z3447,Z3447⟩⟩,⟨⟨Z481,(R Z4508 u100 100),Z481,Z481⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5101,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2425,Z5784,Z2425,Z2425⟩,⟨Z3661,Z7152,Z3661,Z3661⟩⟩,⟨⟨Z657,Z4727,Z657,Z657⟩,⟨(R u114 Z1758 114),(R Z5221 u86 86),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z2786 62),Z6732,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3839,(R Z7340 u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4092 u78 78),Z7713,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u115 115),Z4876,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z2030,Z5486,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6892,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5013 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2243 43),(R Z5686 u100 100),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3505,Z7041,Z3505,Z3505⟩⟩,⟨⟨(R Z543 u107 107),Z4578,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1566,(R Z5135 u100 100),Z1566,Z1566⟩,⟨Z2507,Z5837,Z2507,Z2507⟩,⟨Z3710,Z7198,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z725 7),(R Z4748 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z5261 u86 86),Z1825,Z1825⟩,⟨Z2851,Z6755,Z2851,Z2851⟩,⟨Z3877,Z7468,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4144 u100 100),(R Z7800 u111 111),(R Z189 u100 100)⟩,⟨Z1002,Z4902,Z1002,Z1002⟩,⟨Z2064,Z5508,Z2064,Z2064⟩,⟨Z3317,(R Z6914 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4376 u93 93) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1226 96),(R (R Z5047 u78 78) u115 115),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2262,Z5713,Z2262,Z2262⟩,⟨Z3566,Z7067,Z3566,Z3566⟩⟩,⟨⟨Z564,Z4646,Z564,Z564⟩,⟨(R u96 Z1640 96),Z5156,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2629,Z5870,Z2629,Z2629⟩,⟨Z3754,Z7247,Z3754,Z3754⟩⟩,⟨⟨(R Z782 u32 32),(R Z4769 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1899,(R Z5295 u86 86),Z1899,Z1899⟩,⟨(R (R Z2899 u52 52) u64 64),Z6795,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨(R Z3976 u78 78),Z7539,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R Z7602 u111 111),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4810,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),(R Z5443 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2955 121),Z6849,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R Z4196 u86 86),(R Z7847 u111 111),Z269⟩,⟨Z1077,(R (R Z4930 u78 78) u86 86),Z1077,Z1077⟩,⟨Z2136,(R Z5564 u93 93),Z2136,Z2136⟩,⟨Z3386,Z6963,Z3386,Z3386⟩⟩,⟨⟨Z436,(R Z4484 u100 100),Z436,Z436⟩,⟨Z1379,(R Z5071 u86 86),Z1379,Z1379⟩,⟨(R (R Z2347 u111 111) u125 125),Z5761,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3632,Z7114,Z3632,Z3632⟩⟩,⟨⟨Z615,(R Z4704 u115 115),Z615,Z615⟩,⟨Z1713,Z5191,Z1713,Z1713⟩,⟨Z2744,Z6713,Z2744,Z2744⟩,⟨Z3823,Z7293,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4056 u78 78) u86 86),Z7660,(R u1 Z44 1)⟩,⟨Z935,(R Z4845 u100 100),Z935,Z935⟩,⟨(R u7 Z1992 7),Z5463,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6875 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4314 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2196 43),(R Z5659 u100 100),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3455,Z7018,Z3455,Z3455⟩⟩,⟨⟨(R Z490 u90 90),(R Z4535 u115 115),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5108 u93 93),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2463,Z5788,Z2463,Z2463⟩,⟨Z3670,Z7157,Z3670,Z3670⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4732,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u43 Z1773 43),(R (R Z5232 u86 86) u93 93),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2826,Z6736,Z2826,Z2826⟩,⟨Z3859,(R Z7392 u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u78 78),(R Z7727 u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z4882,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2041,Z5491,Z2041,Z2041⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z340 7),Z4355,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5018 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2247 43),(R Z5692 u100 100),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3521,Z7047,Z3521,Z3521⟩⟩,⟨⟨Z547,Z4586,Z547,Z547⟩,⟨(R Z1577 u32 32),Z5140,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2530 u50 50),Z5847,(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3716,Z7208,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),Z4753,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R Z5266 u86 86),Z1833,Z1833⟩,⟨Z2859,Z6760,Z2859,Z2859⟩,⟨Z3881,Z7490,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,Z4160,(R Z7812 u111 111),Z194⟩,⟨(R u116 Z1009 116),(R (R Z4907 u78 78) u93 93),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2076,(R (R Z5525 u93 93) u100 100),Z2076,Z2076⟩,⟨Z3323,Z6923,Z3323,Z3323⟩⟩,⟨⟨Z387,(R Z4392 u93 93),Z387,Z387⟩,⟨Z1235,(R Z5051 u78 78),Z1235,Z1235⟩,⟨Z2287,Z5725,Z2287,Z2287⟩,⟨Z3582,Z7074,Z3582,Z3582⟩⟩,⟨⟨Z577,Z4659,Z577,Z577⟩,⟨(R u1 Z1663 1),Z5169,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6015,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3760,Z7265,Z3760,Z3760⟩⟩,⟨⟨Z791,(R Z4774 u86 86),Z791,Z791⟩,⟨Z1905,(R (R Z5304 u86 86) u115 115),Z1905,Z1905⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6803 u111 111),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨(R Z3982 u86 86),Z7548,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34753 ok34753)
