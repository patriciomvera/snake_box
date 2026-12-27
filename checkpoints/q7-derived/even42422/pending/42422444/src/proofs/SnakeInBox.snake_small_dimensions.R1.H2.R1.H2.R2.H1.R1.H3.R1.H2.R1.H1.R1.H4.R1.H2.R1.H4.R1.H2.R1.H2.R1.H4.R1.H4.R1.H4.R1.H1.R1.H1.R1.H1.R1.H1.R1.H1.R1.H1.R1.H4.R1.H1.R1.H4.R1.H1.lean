import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s11924 : Store4 := (node (node (node (node (node (lf 286725) (lf 129206375243971) (lf 3293511) (lf 286725)) (node (lf 116558702747780) (lf 991321) (lf 1917034) (lf 116558702747780)) (node (lf 94569074278532) (lf 136355080093896) (lf 138001058627616) (lf 94569074278532)) (node (lf 2523156) (lf 9445854497302812229816) (lf 2523156) (lf 2523156))) (node (node (lf 1220741) (lf 5436465223) (lf 3539301) (lf 1220741)) (node (lf 10478164982626875818004) (lf 6241869909) (lf 139652607492186) (lf 10478164982626875818004)) (node (lf 128654538801323) (lf 15906726093) (lf 1130517866820010022) (lf 128654538801323)) (node (lf 21072527386) (lf 17249067233) (lf 21072527386) (lf 21072527386))) (node (node (lf 1302673) (lf 101553310987325458780586000) (lf 3441021) (lf 1302673)) (node (lf 12819112095) (lf 1144037465285836958) (lf 1130507969470382092) (lf 12819112095)) (node (lf 1433647) (lf 9372022478413690945710) (lf 1130534360165761072) (lf 1433647)) (node (lf 106115691323553) (lf 3195149) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 11879456909) (lf 14698569875) (lf 1409068) (lf 11879456909)) (node (lf 123705863938193) (lf 7315726373) (lf 138001058545686) (lf 123705863938193)) (node (lf 12819226795) (lf 2007253) (lf 1103509466550960216) (lf 12819226795)) (node (lf 1630279) (lf 3375413) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1161964990027153412) (lf 1053962173398221003) (lf 3178833) (lf 1161964990027153412)) (node (lf 2214764553) (lf 6510288969) (lf 128654404042796) (lf 2214764553)) (node (lf 11544076420) (lf 61030076604459) (lf 1130534359092019232) (lf 11544076420)) (node (lf 12819308695) (lf 893021) (lf 12819308695) (lf 12819308695))) (node (node (lf 9887652997286160605188) (lf 7449731143) (lf 3252619) (lf 9887652997286160605188)) (node (lf 846764701413228692) (lf 6510321741) (lf 138002265882632) (lf 846764701413228692)) (node (lf 26941055131685) (lf 1957999) (lf 138001058709546) (lf 26941055131685)) (node (lf 1564735) (lf 17248821441) (lf 1564735) (lf 1564735))) (node (node (lf 1695903) (lf 123709085556881) (lf 3383707) (lf 1695903)) (node (lf 1302683) (lf 12986944727638820388896) (lf 1130485979774369812) (lf 1302683)) (node (lf 7449485359) (lf 203417570787410) (lf 138004682702958) (lf 7449485359)) (node (lf 9445602264933595480224) (lf 3293455) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 1812111379) (lf 119311307530389) (lf 116561923440716) (lf 1812111379)) (node (lf 1008911880453079196) (lf 195720318353444) (lf 1130491477735243802) (lf 1008911880453079196)) (node (lf 16040583343) (lf 17114800375) (lf 828752501322055700) (lf 16040583343)) (node (lf 44535120453641) (lf 3506485) (lf 44535120453641) (lf 44535120453641)))) (node (node (node (lf 1597587) (lf 12249124504285601153036) (lf 3539285) (lf 1597587)) (node (lf 6107160603) (lf 136904298930389) (lf 8265096220299510841420) (lf 6107160603)) (node (lf 126455515504802) (lf 9224435015574619766954) (lf 1130512369127571492) (lf 126455515504802)) (node (lf 1107989974287270038) (lf 2056381) (lf 1107989974287270038) (lf 1107989974287270038))) (node (node (lf 95118293049477) (lf 16040730831) (lf 3449251) (lf 95118293049477)) (node (lf 1302559) (lf 6241755165) (lf 1130484879725854732) (lf 1302559)) (node (lf 97318390292621) (lf 140203773485287) (lf 1130517867088445482) (lf 97318390292621)) (node (lf 17114325167) (lf 3285391) (lf 17114325167) (lf 17114325167))) (node (node (lf 1140957193) (lf 1008921229187940496) (lf 112160655638556) (lf 1140957193)) (node (lf 1318945) (lf 1153045214162190496) (lf 138001058529300) (lf 1318945)) (node (lf 4228243495) (lf 2056439) (lf 1130531062570352702) (lf 4228243495)) (node (lf 1630403) (lf 3277089) (lf 1630403) (lf 1630403))) (node (node (lf 1220629) (lf 6510288981) (lf 1736788) (lf 1220629)) (node (lf 2886000675) (lf 131407143297191) (lf 138001058578458) (lf 2886000675)) (node (lf 1369129474381430800) (lf 2023655) (lf 1044953873154637912) (lf 1369129474381430800)) (node (lf 128107132035271) (lf 3440955) (lf 128107132035271) (lf 128107132035271)))) (node (node (node (lf 2483101701) (lf 15906513101) (lf 3490145) (lf 2483101701)) (node (lf 119857371898002) (lf 1558296054712647754) (lf 123159530176596) (lf 119857371898002)) (node (lf 7181000739) (lf 7315742765) (lf 1130500274633703462) (lf 7181000739)) (node (lf 16644571321) (lf 210015244697662) (lf 16644571321) (lf 16644571321))) (node (node (lf 253969) (lf 1695943) (lf 3219847) (lf 253969)) (node (lf 4228112411) (lf 17114554527) (lf 1130494775330652172) (lf 4228112411)) (node (lf 8707655931444491223180) (lf 1144045712696983758) (lf 1130507971886301232) (lf 8707655931444491223180)) (node (lf 175926223028272) (lf 3383707) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 5435957257) (lf 745555) (lf 1277980) (lf 5435957257)) (node (lf 87046201075363972919820304) (lf 15504007331) (lf 1130488178931875862) (lf 87046201075363972919820304)) (node (lf 11879702695) (lf 1859795) (lf 1130534361642156102) (lf 11879702695)) (node (lf 14295867587) (lf 3195179) (lf 14295867587) (lf 14295867587))) (node (node (lf 117108525670533) (lf 6510288969) (lf 139652607492186) (lf 117108525670533)) (node (lf 15235063971) (lf 8121032807) (lf 1130517866014703642) (lf 15235063971)) (node (lf 105564995960976) (lf 206716307161176) (lf 105564995960976) (lf 105564995960976)) (node (lf 58829979639883) (lf 3547567) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 548869) (lf 129207314784459) (lf 3342663) (lf 548869)) (node (lf 10604437650) (lf 66526426865737) (lf 2031736) (lf 10604437650)) (node (lf 11544076450) (lf 16644907208) (lf 1130507970812559392) (lf 11544076450)) (node (lf 20669825044) (lf 2089211) (lf 20669825044) (lf 20669825044))) (node (node (lf 1351813) (lf 7449747535) (lf 3391851) (lf 1351813)) (node (lf 88521223397525) (lf 6241869901) (lf 139653412798566) (lf 88521223397525)) (node (lf 128654404575394) (lf 15906726061) (lf 1130522264866586662) (lf 128654404575394)) (node (lf 12953559213) (lf 17249067201) (lf 12953559213) (lf 12953559213))) (node (node (lf 1433745) (lf 12396576851988690042896) (lf 3473789) (lf 1433745)) (node (lf 1319071) (lf 139652608147614) (lf 1130512367516958732) (lf 1319071)) (node (lf 3288719403) (lf 974947) (lf 138001461477438) (lf 3288719403)) (node (lf 106115288670369) (lf 3162383) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 14026940557) (lf 1531274456747122770) (lf 139649520484396) (lf 14026940557)) (node (lf 123708011454621) (lf 195720318353506) (lf 1130507970141470742) (lf 123708011454621)) (node (lf 16040452267) (lf 8523817079) (lf 1130534362850115672) (lf 16040452267)) (node (lf 12027736546106405347394) (lf 3391797) (lf 12027736546106405347394) (lf 12027736546106405347394)))) (node (node (node (lf 1204357) (lf 1053962173398212802) (lf 3211601) (lf 1204357)) (node (lf 1269787) (lf 8120967257) (lf 128655746220096) (lf 1269787)) (node (lf 161631296610338) (lf 13355938164705535475786) (lf 1130494776941264932) (lf 161631296610338)) (node (lf 12416508055) (lf 25502253148) (lf 12416508055) (lf 12416508055))) (node (node (lf 9887797112474236461060) (lf 14027448523) (lf 3375481) (lf 9887797112474236461060)) (node (lf 846764701413228684) (lf 6510321693) (lf 138002668584968) (lf 846764701413228684)) (node (lf 26941055131661) (lf 69826438324327) (lf 1130507971483648042) (lf 26941055131661)) (node (lf 8523358271) (lf 3187075) (lf 8523358271) (lf 8523358271))) (node (node (lf 1695919) (lf 123709085524113) (lf 3408255) (lf 1695919)) (node (lf 12819095703) (lf 15101272273) (lf 1130491477332590612) (lf 12819095703)) (node (lf 3154468903) (lf 2007267) (lf 1130512370872401982) (lf 3154468903)) (node (lf 9445602263833815416992) (lf 3326223) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 10134659219) (lf 14564368533) (lf 123158993305676) (lf 10134659219)) (node (lf 1008911880453062800) (lf 1892455) (lf 1130494776270176282) (lf 1008911880453062800)) (node (lf 1450033) (lf 2040055) (lf 936849887495585812) (lf 1450033)) (node (lf 48933166964745) (lf 3522869) (lf 48933166964745) (lf 48933166964745)))) (node (node (node (lf 1597603) (lf 14027432139) (lf 3359067) (lf 1597603)) (node (lf 10404368998033204142098) (lf 136903762026697) (lf 8265123241897275113548) (lf 10404368998033204142098)) (node (lf 1400875) (lf 1941613) (lf 1130514568150859812) (lf 1400875)) (node (lf 1107986675349635222) (lf 1941693) (lf 1107986675349635222) (lf 1107986675349635222))) (node (node (lf 112711552966797) (lf 13893198023) (lf 3506553) (lf 112711552966797)) (node (lf 2214846491) (lf 17114603739) (lf 1130488178260787212) (lf 2214846491)) (node (lf 95119232770189) (lf 140203773485263) (lf 1130531061228175402) (lf 95119232770189)) (node (lf 1144019871287591070) (lf 3318163) (lf 1144019871287591070) (lf 1144019871287591070))) (node (node (lf 3288473613) (lf 1728595) (lf 116558702215196) (lf 3288473613)) (node (lf 4362346525) (lf 843875) (lf 1130507970007253012) (lf 4362346525)) (node (lf 7449468967) (lf 2056419) (lf 1130534361105285182) (lf 7449468967)) (node (lf 1663171) (lf 3162407) (lf 1663171) (lf 1663171))) (node (node (lf 237589) (lf 5973385289) (lf 126458467762266) (lf 237589)) (node (lf 11208532131) (lf 9076870068535266394278) (lf 1130507970409906202) (lf 11208532131)) (node (lf 106114751783085) (lf 2039929) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663051) (lf 3408193) (lf 1663051) (lf 1663051)))) (node (node (node (lf 2483134469) (lf 14027432077) (lf 3514795) (lf 2483134469)) (node (lf 1286173) (lf 1558296054712647706) (lf 9150593983432754987092) (lf 1286173)) (node (lf 10994736874783114616866) (lf 893005) (lf 1130507971215212582) (lf 10994736874783114616866)) (node (lf 4228210715) (lf 210015244632126) (lf 4228210715) (lf 4228210715))) (node (node (lf 385055) (lf 16040714439) (lf 3375485) (lf 385055)) (node (lf 4228112407) (lf 139653010899150) (lf 1130496974353940492) (lf 4228112407)) (node (lf 8707709976289488486540) (lf 1144045712696983726) (lf 1130512369932877872) (lf 8707709976289488486540)) (node (lf 175926223028256) (lf 3178761) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 3288604689) (lf 14698586323) (lf 119858310889516) (lf 3288604689)) (node (lf 106113677910173) (lf 15772442819) (lf 1130491477466808342) (lf 106113677910173)) (node (lf 12819243183) (lf 1728691) (lf 1130517869235929162) (lf 12819243183)) (node (lf 14295867593) (lf 3178801) (lf 14295867593) (lf 14295867593))) (node (node (lf 85771907383428) (lf 8120967257) (lf 1835104) (lf 85771907383428)) (node (lf 11476983971) (lf 7047274569) (lf 1130534358689366042) (lf 11476983971)) (node (lf 1466531) (lf 206716307046488) (lf 1466531) (lf 1466531)) (node (lf 12175256455500821782594) (lf 3162439) (lf 12175256455500821782594) (lf 12175256455500821782594))))) (node (node (node (node (lf 548883) (lf 981897982156300482) (lf 3195211) (lf 548883)) (node (lf 1543675913) (lf 5973385289) (lf 2080894) (lf 1543675913)) (node (lf 94569074278532) (lf 61030211084331) (lf 1130514567882424352) (lf 94569074278532)) (node (lf 20669825044) (lf 2056427) (lf 20669825044) (lf 20669825044))) (node (node (lf 1188989885118226436) (lf 5302214727) (lf 3482023) (lf 1188989885118226436)) (node (lf 88521223397517) (lf 6241869853) (lf 138000118136840) (lf 88521223397517)) (node (lf 128654538793122) (lf 15906480301) (lf 1130534359494672422) (lf 128654538793122)) (node (lf 12953559197) (lf 17249018081) (lf 12953559197) (lf 12953559197))) (node (node (lf 1695889) (lf 12396644407632502259728) (lf 3506557) (lf 1695889)) (node (lf 10671579287) (lf 1843297) (lf 1130517865075179532) (lf 10671579287)) (node (lf 3288719399) (lf 974931) (lf 138001998348358) (lf 3288719399)) (node (lf 9445602264933595545776) (lf 3211535) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 11879587985) (lf 12544200349672429731860) (lf 1572928) (lf 11879587985)) (node (lf 123708011454609) (lf 1603340847951921188) (lf 1130514567211335702) (lf 123708011454609)) (node (lf 12819226791) (lf 991351) (lf 1044953867785797640) (lf 12819226791)) (node (lf 1035941177416278210) (lf 3424565) (lf 1035941177416278210) (lf 1035941177416278210)))) (node (node (node (lf 1335429) (lf 1679437) (lf 3391829) (lf 1335429)) (node (lf 50029725442067) (lf 8120901705) (lf 139650862661696) (lf 50029725442067)) (node (lf 1324114368627269666) (lf 9224444023324234498250) (lf 1130496975964553252) (lf 1324114368627269666)) (node (lf 12819161239) (lf 2105595) (lf 12819161239) (lf 12819161239))) (node (node (lf 9887797121270329483268) (lf 14027448519) (lf 3408249) (lf 9887797121270329483268)) (node (lf 846763051944411276) (lf 6241820749) (lf 138004279394312) (lf 846763051944411276)) (node (lf 26941055082509) (lf 61030076833871) (lf 1130512369530224682) (lf 26941055082509)) (node (lf 8523341855) (lf 3195139) (lf 8523341855) (lf 8523341855))) (node (node (lf 113261375897744) (lf 1008921229322191048) (lf 3441023) (lf 113261375897744)) (node (lf 1302679) (lf 15101272225) (lf 1130494775867523092) (lf 1302679)) (node (lf 4228243499) (lf 2007251) (lf 1130514569895690302) (lf 4228243499)) (node (lf 5033746499) (lf 3195163) (lf 5033746499) (lf 5033746499))) (node (node (lf 10403094675) (lf 1098997070630109332) (lf 128656551526476) (lf 10403094675)) (node (lf 1335331) (lf 61029808136231) (lf 1130496975293464602) (lf 1335331)) (node (lf 11215908654132681342992) (lf 17114783975) (lf 8560262110191096102934) (lf 11215908654132681342992)) (node (lf 57729259986953) (lf 3359035) (lf 57729259986953) (lf 57729259986953)))) (node (node (node (lf 106663500726404) (lf 114912724082829) (lf 3318163) (lf 106663500726404)) (node (lf 120407060603027) (lf 136904298930377) (lf 128656551526476) (lf 120407060603027)) (node (lf 7181017131) (lf 893035) (lf 1130534359360454692) (lf 7181017131)) (node (lf 1107989973884518550) (lf 1153058959936815292) (lf 1107989973884518550) (lf 1107989973884518550))) (node (node (lf 774704907479523460) (lf 1695947) (lf 3539321) (lf 774704907479523460)) (node (lf 2214846487) (lf 17114603727) (lf 1130491476795719692) (lf 2214846487)) (node (lf 130304007577741) (lf 140203773485231) (lf 1130534359763107882) (lf 130304007577741)) (node (lf 1581121) (lf 3350935) (lf 1581121) (lf 1581121))) (node (node (lf 2214731785) (lf 696403) (lf 123155772080156) (lf 2214731785)) (node (lf 6509830173) (lf 876643) (lf 1130514567077117972) (lf 6509830173)) (node (lf 7449600047) (lf 2056403) (lf 1130514570432561222) (lf 7449600047)) (node (lf 13624729795) (lf 3227943) (lf 13624729795) (lf 13624729795))) (node (node (lf 696341) (lf 8120901717) (lf 128657491050586) (lf 696341)) (node (lf 11476967587) (lf 9076870067985174806694) (lf 1130512368456482842) (lf 11476967587)) (node (lf 106114751766673) (lf 1693419988264484952) (lf 106114751766673) (lf 106114751766673)) (node (lf 50032947060803) (lf 3440961) (lf 50032947060803) (lf 50032947060803)))) (node (node (node (lf 10000375941) (lf 1695823) (lf 3391845) (lf 10000375941)) (node (lf 18143888236565) (lf 1126020317460381850) (lf 126458467762266) (lf 18143888236565)) (node (lf 129204227498147) (lf 892973) (lf 1130512369261789222) (lf 129204227498147)) (node (lf 21072691242) (lf 9445881521099734106302) (lf 21072691242) (lf 21072691242))) (node (node (lf 647199) (lf 1958095) (lf 3391869) (lf 647199)) (node (lf 10805829787) (lf 123159933730974) (lf 1130500272888872972) (lf 10805829787)) (node (lf 8707709974640019669132) (lf 1076488969238724782) (lf 1130514568956166192) (lf 8707709974640019669132)) (node (lf 106115691389105) (lf 3227913) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 5436219409) (lf 14295916739) (lf 126455380754476) (lf 5436219409)) (node (lf 123705863954589) (lf 15772442787) (lf 1130496975025029142) (lf 123705863954589)) (node (lf 16040468655) (lf 9224480056518695862450) (lf 1130534361910591562) (lf 16040468655)) (node (lf 14295834757) (lf 3211569) (lf 14295834757) (lf 14295834757))) (node (node (lf 116558702747794) (lf 794713) (lf 136354475212896) (lf 116558702747794)) (node (lf 1351717) (lf 8121032777) (lf 1130496975696117792) (lf 1351717)) (node (lf 1466515) (lf 9445854497302812360920) (lf 1466515) (lf 1466515)) (node (lf 12175328519692063703115) (lf 3211591) (lf 12175328519692063703115) (lf 12175328519692063703115))))) (node (node (node (node (lf 548899) (lf 1053955576194228418) (lf 3457357) (lf 548899)) (node (lf 2214780937) (lf 8120901717) (lf 112161729380396) (lf 2214780937)) (node (lf 94569074278532) (lf 61030076801067) (lf 1130517866417356832) (lf 94569074278532)) (node (lf 12819308711) (lf 2056411) (lf 12819308711) (lf 12819308711))) (node (node (lf 1155085) (lf 7449731147) (lf 3359091) (lf 1155085)) (node (lf 88521223348365) (lf 6510321749) (lf 16845832200) (lf 88521223348365)) (node (lf 1417261) (lf 130307833036972) (lf 1130500274902138922) (lf 1417261)) (node (lf 12684992669) (lf 17249018049) (lf 12684992669) (lf 12684992669))) (node (node (lf 1433759) (lf 123709085556937) (lf 3359103) (lf 1433759)) (node (lf 12819095707) (lf 1585320401323098144) (lf 1130534357749841932) (lf 12819095707)) (node (lf 4228259887) (lf 811091) (lf 138002669437008) (lf 4228259887)) (node (lf 9445602264933595545760) (lf 3244303) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 14027202705) (lf 1531272257522515988) (lf 1638472) (lf 14027202705)) (node (lf 864779649745649808) (lf 195720318304292) (lf 1130534358420930582) (lf 864779649745649808)) (node (lf 16040452263) (lf 1040503) (lf 7674566191972782178324) (lf 16040452263)) (node (lf 1646665) (lf 3473717) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1335443) (lf 44535388921869) (lf 3490133) (lf 1335443)) (node (lf 6107144219) (lf 123709622493385) (lf 8043735291414593568844) (lf 6107144219)) (node (lf 161635054764071) (lf 9224444023324234498218) (lf 138001058660388) (lf 161635054764071)) (node (lf 1107989974287270054) (lf 2056429) (lf 1107989974287270054) (lf 1107989974287270054))) (node (node (lf 95118293082253) (lf 1712335) (lf 3424633) (lf 95118293082253)) (node (lf 846764701413179532) (lf 6241820701) (lf 138004682096648) (lf 846764701413179532)) (node (lf 97318390292645) (lf 69826438324303) (lf 1130514568553513002) (lf 97318390292645)) (node (lf 17114341567) (lf 3252619) (lf 17114341567) (lf 17114341567))) (node (node (lf 1187857) (lf 941365585509941392) (lf 3539327) (lf 1187857)) (node (lf 1564831) (lf 15101206689) (lf 1130496974890811412) (lf 1564831)) (node (lf 7449468971) (lf 2007219) (lf 1130517868430622782) (lf 7449468971)) (node (lf 5570617411) (lf 3440925) (lf 5570617411) (lf 5570617411))) (node (node (lf 10403111059) (lf 1777753) (lf 1671244) (lf 10403111059)) (node (lf 2617548835) (lf 131407277777063) (lf 1130500273828397082) (lf 2617548835)) (node (lf 1369121227842879504) (lf 2089207) (lf 8560262115688654241824) (lf 1369121227842879504)) (node (lf 14027399367) (lf 3391803) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 872488965) (lf 13758980237) (lf 3408225) (lf 872488965)) (node (lf 119857371906203) (lf 136354476007636) (lf 8265123246295321624660) (lf 119857371906203)) (node (lf 7181033515) (lf 7315742797) (lf 1130496976098770982) (lf 7181033515)) (node (lf 16711688377) (lf 210015244697710) (lf 16711688377) (lf 16711688377))) (node (node (lf 918828892453732493) (lf 16040714443) (lf 3187075) (lf 918828892453732493)) (node (lf 2080595991) (lf 17114603679) (lf 1130493675819008012) (lf 2080595991)) (node (lf 6936768500368374268044) (lf 140203773452463) (lf 138001058758704) (lf 6936768500368374268044)) (node (lf 35738356162593) (lf 3514795) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 3288473609) (lf 6107603027) (lf 128653330300956) (lf 3288473609)) (node (lf 6510092321) (lf 15772475619) (lf 1130534358286712852) (lf 6510092321)) (node (lf 11879702699) (lf 2056371) (lf 1130517868967493702) (lf 11879702699)) (node (lf 14295834819) (lf 3309863) (lf 14295834819) (lf 14295834819))) (node (node (lf 117108525670547) (lf 729173) (lf 1785946) (lf 117108525670547)) (node (lf 12013838499) (lf 1908841) (lf 1130514567479771162) (lf 12013838499)) (node (lf 97318457409680) (lf 206716307161192) (lf 97318457409680) (lf 97318457409680)) (node (lf 58829979623499) (lf 3522881) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 11074117765) (lf 5436465227) (lf 3457381) (lf 11074117765)) (node (lf 18143888236557) (lf 6510321755) (lf 128657491050586) (lf 18143888236557)) (node (lf 95669055742114) (lf 7315497005) (lf 1130514568285077542) (lf 95669055742114)) (node (lf 21072691226) (lf 17249067257) (lf 21072691226) (lf 21072691226))) (node (node (lf 1216014783430770704) (lf 53331750395977) (lf 3416479) (lf 1216014783430770704)) (node (lf 10805829783) (lf 139653010899102) (lf 138001058463756) (lf 10805829783)) (node (lf 8707709976289488437388) (lf 1144045712696787118) (lf 1130517867491098672) (lf 8707709976289488437388)) (node (lf 106115691389089) (lf 3178765) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 10805715085) (lf 14295916691) (lf 128654404042796) (lf 10805715085)) (node (lf 106113677893777) (lf 7047241765) (lf 1130500273559961622) (lf 106113677893777)) (node (lf 11745452199) (lf 2040053) (lf 1130534362313244752) (lf 11745452199)) (node (lf 14295867525) (lf 3260721) (lf 14295867525) (lf 14295867525))) (node (node (lf 116558232961156) (lf 8120901705) (lf 1884262) (lf 116558232961156)) (node (lf 368677) (lf 16644907238) (lf 1130500274231050272) (lf 368677)) (node (lf 2523172) (lf 9445854497302812360888) (lf 2523172) (lf 2523172)) (node (lf 12175328519692063694914) (lf 3227975) (lf 12175328519692063694914) (lf 12175328519692063694914))))))
set_option maxRecDepth 524288 in
private def p11924 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c4090459782ba0cfa2c8c19b0a7104be1c2812f0245136e1b9819889930214268429b853e096414d40c78706031c0ad81b2817b026405e80ae837306ac0dc40fb870a03ea1f7c43f07dd025e1c88387012e163c03680af004e031425884c90112136a0afc1c109dd03ee07d815f02490b1616282ba8b130ddc2c1c38b085a10fc21e43b784ae0a1c15083b688630d8c1bb442f886210ba2c0c4f3018a138a2bfc4e10aef0314278440d887e10322a4c35706a2065229bc1bd09e1132e0b6839985d60ce2084c3670731031606281088963021c04284cb061612c2223c449088e1622287c4ed061213da286c169070a08f419f45098462013226cc143028a145a25fc169095f0e0c1c2833e806b01b401a44ab88be13f205ac505016a1392201c40309b202cc26d44a9816213f405980b509da042426e412d85ea07541da4129825a04a425d44a783a6082a252c387070a14bc0ea852c88bf021c26e41178292045a053c161070a049407680a688b713742678085094904b6096812b0a190ef621483bc889705fc2c1819e87db11241f64403816a02dc2744129825212da0dfc35706a206fc0c943fb8a3e0bb42aa40d981b205ba1efc387070a13ac27b82ed03aa13d21eec349071615dc21343b987720e621e9c0cb07950ebe01f83c7075e0f5408743cb847203ca1dac51f095205b402b85808757005c0828025021a0eec00383ab07f6078a037c22b00dd0ece11382290aa90926201803f076a0f2a082c3d307ae0eac1d983bb0802041202ec05d02920e1c276852d094a08a424e8091042b00fc1e183c707560ebc1dd83ff020b04140124133826604820b6c0f1021901be1c3838500dd03ce1c3838305850306007812480bf05840924053861613fa00dc05f0276040c0c38529030e05941c8838d0706006c0e58214803703cc00f805f030e04ec0b28383018206cc0c6801b097d011608a848080371384095814f003602dc029812b036a053c022804d043a0ec2022c3870706011407282c0803706d4278858f00b6002c007809b0202143c029801b005205b41e0843907b903ce0c3853680bf061c067816500be092400f8391071a0e0c0d9804d036a072c0c6830b01e6049c1ef8537043a08bc0a4805d07610f7e27080b709e1041600181e280bb017402b84aa81e703cc082424982ca092400f8391071a0e0c06781b3036a061c0c6805f0396013418583df0a52138429b84f1029e02dc10e83b100ae129a211c4ed016e13721efc5370a1e04a429443d1830e14a202fc391071a0e0c020805f0b210e6e1c2848084930e1407d8124831306d404e4117807e0f1c073c3af07aa165a053c145013f00fc1e383af07aa042a00fc0cf003e12bc1248509013e045c07380a709ae1524042818909cd045e12481168617029402d4249895e021c1ef409d82da15fc085401f803e04ec0ad8383013a085606781b2813b007c04e813b87220e3c1c2813b027e058410a409f803e0e441c783850706010402181b302ea027c09d813f042b03d4092409f803e01041c18043036605d42a081b5024e0e441c6806300be157c28481cb0b36061c2928145013d07e611a82c2838303041c1815b038206ca00fc01f0a91016e1c38096803f007c02d81bf870603040df81b280b714242578189010e139a01ac0c70b1d007e02181030a6a016c0ad85410252145409584c7003e00d40c484e703f2029c2848087095d07e62ce84d6823308340fd41178a1206fc2a4409d837a1522037c2150411016e067838508be040c29a811702320c5416a838708b60e0c231806f0352016c0d9816502b614942a0810b07aa0ebc1e3809d007e015c257409d83f20e6c185844b087e108a02dc549036a0e1422f81030a6a045c1c3845b00de0e0c0df81bd0a12150404f805b0abe0ec410e81f9013a1574160824904110f261eb803f07660f22084c38707a1040e1c28161024101be03784fb016e0f7a051c103001a0422037c59b0a1202c41c380970132028c03784d709ce167604284ae8b3702c41c380b3016a13ec1e884e68b3300ec2cbc0f10215162e02582c287bf162c27343d180de02621d8c16d01b300fc1ed84370785027e1c3838500ba05b41ed83ab078600fc10f82210b2902761c3838300b605b41ef83b107a20b0416280d90136027404b84fa813b026c04e809f09ae131c00e80348b2b15640ea855c8b2709ac03f4591839606ca1dcc447077210ee21d838a8b1f0e1c04c458d84720b0a2c5c1890a91160e2c183ec876f09942078379076e10ca050c08f014116261b183988b0f10b41f1c43f07c516161b5835f074e065c1c04105803e04122c1c44907c10f960c080f9871603e41f244138892104a1e7c0e305a109461e7824d88620f92119c24d008a09420eac23303aa082a2c0c16f0aff0f4c21b83da8afb010402282bc86d3068c1ca40f98862110207bc0f701f20d7215fc2350415084e11e804c81d7030c15e40e981d6010407441ef86be0da41c041c380ca070c0bc41e583a6084a0e8c22d03de07440f242bb857e012415d42cf81860b3c11782c08427084c11582048af7069c1ca4579834a0e5214cc2a303ee0c5c14c838b082615de224843a8aeb10b420ec43f08390d361aa834d064a0e522b9c449088d12661b2828106f109d613d82750931097612e825f0029) (ReplayFast.packedGroup 6 0x8d41e4803f07860f1421b843908121014001851d0a3e14940e682c501e5000e05c803f078a10e420283c3086e0efc11a8239009600241c2802503d204cc2aa82cf03fa07ec18480030059009605c803f078a10e420283c3086e0eec11e8239046a00240128555059e0b2c0fd4025833602e401f80ef05da0852000c03f078610dc1dd802500020432107c1ff03f614ac1078131098100b629681310242130c093802c859f083c2618131033614b2165c00300490b160ff820f0a2e04c425c400d817207340cd8046801301140068009009e015402b805902a609040ad81c10a0e08bc02641ed897e122a048c35306a20e0c1c2809080130e1c1c1804500120b0a0a9c3870706054a0dbc383070a06da0a9c54f059e140a0a4c08b0166100c0c6850281b3056c25e402b870e0e0c16781c10a9d0026006835306a20e0c1c28239047a122c004854b0056006c048c2f508fe12041958484805701141c1804b001a08e42468009801a08f42458239045e0d4c1a880090a9e00ac00d852105ea0bb423f402b808a0e0c025800d045e00242a781b3037a151a004c21d001a08f42458009029e0244014c03f078610dc20481e9070e0e0c0f64009847a0034014800901f6006c2954009847a08bc01481e9001a122c11a8239043a012c045835306a20e1417a802b0242049c048805d0012036429e405d8292054c28c402b8a4e145c176805c8053003401480fb07a214aa014c00d043a012c02283830122023c0158017005204c429581b3037a14a2014c00d047a122c11a821d097600a425c402b801a08f42458235043a14bc28f802982a600a200bc017041e00ac1e08439081603ca160c22f0472155a006c00d00aa014402c80570482066c0fc4241870e0e0c27f82cf0a7d07e61c3838303ea0b3c27e8131096907d626281310a6102260b3808883d70e0c1c28596825f0e0c1c2812e82df0bac0864133847208f42ac412f82ce0cfa087c23d0b2d00360cd800c821708bc11e855e81e70e1c1c181e9058a0902006c0f3001903d61c38385046a129a079c387070601140fc400d808a117c099810b02aa02e40228387070600fc1e184370812003407d82cb003303ec1c38383003201a602280f2803308bc29881e903d90036085815501720b04014800d0172055401f8045070e0e0c2c58045070e0e0c1c28121024e16341e1843707b605540b7853a801b055405c803f078e10a41ea81e10012147c1fd810e801300fc022838707060734046858b078a10e41d683c3086e0eec1c28125001a003c07680f50a160064004802500d207ac26685930a450236022838707060e1417682c300960494076810c805300fc022838502ae04bc0988121024a049c0768029079615541e28439075a0f0c21b83bf0a22130c00c81f4805300fc1e28439075a0f0c21b83bf011a006425b851f0972073401444b785da0432046c3c508720eb41e18437077e144c25b81cd002e00a604680288583055405c803f078e10a41ff8045070e0e0c297851705820b2e2c6852c858301141c3838305da0ef42988143845e0b0a085c45f008a042c099c3cb0765042e29a80fb03520f2405c8045070e0e0c01f83c3086e0eec085858d0ab1042e02283870706042c0f581e90ac6157c11782cb0581042e022838707060e14012801700320b0c2638515009604ca077c3c708520f5429a80fb0a4a06a41e4814301de042a22fc3870706011422f40478a5e033c023445f847a0b0a098c157026107d622f802903ea02360468008841304ac104845e897b019c0e08506891b152c0d981bd0a89019e11580670099122e00f855288bf005c016438f80aa015c1c78504877b087c0e681e383d2078a1d8c05700a212f21c7c1c10a79070e1c8838f070a0484092804d01ea070a178c237067d070e031813e808f0e14297855b01f6058c02c8046836f050419f40cf846201261c1838502c60cfa023c12503d2147c07a81510a2600fc00c83c7077a0092022c383070a011c02480c9008a014402c80cf096613e4037833f0761033e06181b7019e066c2a18502817f020c05f414d870e0e142ca40bf8a56053c2a94045808a033c2a184d0808b011c02281a905e2053405f835706a2070c0c842f185e201241c38385094e0ec20a6c53901f6066c0a64209841a0822020c041008e05da1d8c53901f60324197c39b0a1e13ea0ffc30903fd06de29c80fb029b06dc27e4083829a020a0f6c2c5048902261c183850111011602280c309fe033404384de816307b410a4045808a134429c80fb008a032406184e9033613f2022c38d0722034429c8049070a0e0c023833f0036072407d80b1008a122c08a81b7819a117a022c0fb070a06dc022852a816314e407d8049070a0e0c023833f0036168c1c6839101a2072406480b10aba0e0c1c283b1091a122c197859b0aa515760db85438a72062c04384e287670ecc2ac82250ab9062e0c585428b47032c0a3852a8b4313b4078810c87930f240a981550a350f2629281510aa504361e4810c8b3f0e1c1c284a68a730d5c1a880cf019a0652268c0c3019e140a178c049008e12ba0a1c535025e1452065c14d028614e2044c2f10681020e0aa853480d70d5c1a88089010e1344270806b0106032c0c7459b8b3613ea097c0f5025d167606680828b37066c29a4131870a)) (q (ReplayFast.packedGroup 6 0x49429840038006012c1cd804502660f2c11a800706121552012c39b08b600941848042804b139c04284d68007012c006839b008a0e1c1c28025018a0264007806d024a020c01b811105d608d40168059043a000c021c4e5010a135201bc0c50a9100b605d84e709ca00a618484dc804b00041cd84fb004a03ec0144025800213ec0aa81e900b208741cd84eb05da0094014c2350a1d00960008131075612ca004c05b013201b4004804c801b0e141c1810e8013018403280ae800b00040228387070a13cc002852a800f00040228387070a13d4296800581820262001c249077900060228387070a0024000804f00ae01640018005076214fc037838f000e007c048853b045a03cc05f8526800f05a428440058006000402a806a8007001c004800100ae014402c8003000a0e1c1c2800d0982122c0378120801b066c003c00100ae016402a82410002014402c805503f1000e003823103d6000402b804500b216440014007800201640288057000b14fc2a7819b03e900060168000800714fc293816303850006001800900ce0004003801f00360174002838706a60d441c1838508f211d41958115061204b4239400580060004003801b00ba007c03380290012022c022838706a60d441c18385000a0034079851708f211d4195847305ea0f4c21183ae801b00a40338001045e001629881610009001e1c1850d000100160228383036606d41c2853101f6040c0928521024e03b40a2809c8003019c014800300120e1c1c28047000203ec2d1803f078a10e41e683d9080a003401280430336153c245854b03aa153418481ff03fa0014003820d0126046c04d8127025613040318036808700940068029008e019c001800101f6168c01f83c5087210141e18437077e00241c383850086153c24581cd0a9a01bc11582090981010e0cd802580d2000407d8029045e14c2006c029008e019c001800101f6168c1c1838502ce00340cd854f04620d0404482eb05de152c0588550801b059c07d8383070a14c4118834101120bac177852d016214ca000c029008e00041e4803f078e10a41ea800d004a066c2a7854b0a3605b417581d0804b0034014804700020f240018009008a0e1c1c280250a9e152c0a7851b0a5607540e1854d0086074401f83c5087210141a9835105d60bcc08681f101650096014804700020f2401f83c3086e0f6c0338009070e0e0c23c81ab02e10036034800900520004117835106a6078417a83870a4203bc2af40018052011c0018383070a003401280010196066c05b851a800300a4023800d004a0004024852a8003027c0148047001a009403381470092129428b800103ce00fc1e28439080a00a4012800907060e1419f8339008605bc059c24f000e0462023c0b90166054a006c00d008e000c065803f019e066c28d40cf878e10a41ea823107060e1426540478052066c2a7400d80120e1c1c18385013e08c406781b70a5602e401f8001078a079c21c840503ca003419f8047008607ec106824e813f00a41c285210a62153c0a88163024a02e4076809e81e705840e14091803614642a0838706a60d440f080f280cf000c01481430a7d00a601482210446087c22f814c8053000c22f80290036007c0a48090805301a422f80290012019c07d814b070e0e14245854b0a560754090414b81f600a40c5406788be00a4004823906a60d440338558829308e403440f1847a04ba05bc0f102de0ce2033c2f500cd00a6014806880030e0c1c2851707320002014c00300120e1c1c2802901f608f400d80b70172122c29582350243153405fc309093d02de0048003005203ec11e801b017e07a41c38383070a00fc1e183c7086e10a420483ff016e066c24584a1093e09141218307060a0cac15481e306ce073c1ee40b7870e0e0c1c285350942127c19583bd046a14ba014c1e100120d4c1a8823d05ea00a405c848b00cf0e1c1c183850942127c195849c8053000c11e802900bb0f2402e801e8057012c1c28125024203b4093809c803313640a58518800701140018159003208740158067095e01141e5821480cf00ac10e815903c2089405b806703d60eca05bc59f0ab500ae10e82210446087c0a680890b3e155200cc003016e006405c802b0291006600c80b7058201a20a7c54f045a152a012c2310476155a00cc045070e0e0c1618019000602dc07d8009047a007c11782350a62156c0a7803f039a00941e2401980d2000c07d823d017e00fc1e28439080a02dc0018009003208bc11a810b039a156a05bc069000602dc0e08187031a13840438500839b07340ff40b7816e083c11c854a841f000c07d80b70317066c11c852c816f000c10780b9016e062c271420f800603ec11e80bf001200fc1e28439080a0b1424582350a9a073410742c5800603ec11e80bf007e066c00cc3c3086e102400c406b808a0e0c0ad81b3037a07042804003808a0e0c001815b036606f40e0806b0a01050e02283870706050a10ac387076607942ab4003800601a4004838706a60d441178239047a042c160852101e70bd4077c2ed0939000e001802d843a01a2001c0030a3601141c383830586002411c823d046a152c245854d05da07341de820f07fa009621c84048007000c10e82210446087c0f5814c800701141c38383058602e40048239047a) (ReplayFast.packedGroup 6 0x26a04ec09d02760aa414f848e827712441518496826f04dc18b8319090d00e614480388273037c0e44137892a0c7c2444133816210c2098c37105b20d72060c2b108a9020e18a80830181027615082ad054e124a04dc075013500e606b8038812f025c04e40b5816a060a04dc09b016d04be2c3837481eb03d41bc412d8346019a02ac36500a904ae03881808253022c0d0412786be0e941ca412580ea0eda090c071011602b208dc11b089903d607a842c80cf0d7c0334085810a0de208dc42f0861046601b842d0861045e0d5844a821f055c0bc410d8b060dea02ac27b00a9042e18a80c081030c540404069854e01a2081c3a30205041e11e81630099027603a809c820b0a440034103835e033a080c31506361252050c2a50141003619082db0402003207dc27704fa0a0424d403980720b2207cc36506f102e605c8376810f021c2b640f7816a0ba204fc2a1013d03d61f1818481e70d8c1cb40f184060032077c0b906f500261b58197001103b612a826281cf02d40bf40dd808e113a037c1a700dd036610b81d30409033e1b780248197069c05580af00da0262063c3a906d1030e0618267068e0b9c062c0b50301030e20880450305030616a82e281370d1404d4009874e002205fc039058d02ee12382d0817310b41f18180816f0604022843506f102d601d83e6816703e40bf40b1885a0f8c0bf40a785aa0b9204fc25704c9027612a827704c9026e13280978302024e0228410812300d401d82e2811b0fb40ce408980ca030c0264085888e10aa041c57506ed020616a82e68073010c01c407d849a0fd2037c033015d014e0d4805280d70b4c172406984aa09c41324067874e0e52031c081001601f202fc29f058d017612d801a80b70fc4126818080b30d8c1bc405781c2037402640558b060de2029c0d1038d001616e800480a30c8400c404f81ee041a025c139072604da024c39f03dd00de21f8036808f0fe41fb404587f20faa021c41b083100fe20d840e807b1094203403b884a107a015c449005500e6222838a806f10f41c5403588860e2a016c441071500ae213834880530e14187402587060e7200fc35f06f9006e1b0826c80330e141884017870e0a72006c385061900261af837e800f0d7c1c04001800212b2002c2db0029000e03680c90b1d00060228003000a00040b2818d000e00340e08403046a0022006c0070002005c00140078002000c006801b008a001c0b2805b070606cc1c68391030e00d2006c007000600040228165031a03ec0e08009001a08f400f4007800203ec078802c800301141c38385000e00940038029000a00e401d8003000201141c38383070a13ac277801909da05840d98125036a004c015820a803300a400084eb070a0e1c00381d509ea07cc002803d007200ec001839b06a60d4400c801f05ea0f7c08a845d02da04ec082806f03d213e200cc00307060e140b482f0800f000c0228387070a001c04c800f00be0e1c00380450132002c00780c50052000c1cd845f003e0124006830b027611840808128801b00141cd84a9061202d2003c029000a00e401d8003000201141c1838509d613bc003810302c2049409381b301da0622003c00109ee00140018383070a00b427681690b320f5c19f833b082a08c411d82eb080213e41de84f4800b000c002800d000e006400bc0170035006602380050006003401b8006801b000c022805500b2006406c800c800f00140228387070a001c04c80110416012c01f4007800a00a41c2838703aa000c00084eb09ea13bc0a28007003e08a417680a70b4100d60e580df042500160018005008600d400181870992000c0c380010afd011e02280030382025a021c003000a00de0c3800109e10016001835706a2001400c80c5001a031c0de81928033015c02a80030002057c2744005800601141c3835706a20e0c1c28005028206cc01b80c5013206fc0c9800f037a049400c84aa806f000c0228383028206cc00084eb028a14dc2774005800601141c38385006e0264007805f000a00a4001839b0086007c0248229044e0cb425281150769010e002821d097e000a002c39b0052000c01b803f02c205a4024801f000a0c2408b851e807f01140628003037e025a01bc029000606a400084ef09ee13ac01b821d044e07b201bc001000600fc05383c701ce13b2014c003000201141ab83510706056c0d981bd0aee064a001c001000616042798387008a0264036808509a5009604c8011057d005e11b812e800703d40014007846e167a001c45f0006011c0628387008a0264007806d004a01a2001c45f000600dc07d802d001a00b41c38045013201b406281e10766010c1c3804507060b0c1cd80c500520e1c022809900da016c04d8007002e12c2014c02909cd012629e85270612150201bc45f00060f2401b8048804b0e140258125004901260f0835106a60bd41d98001070613ec01684eb05da01240d684a280930004277805701190036022805500ae014c1d84005870e011404c806d018a133c04284dc800700041cd8045070e0e14006800309e6122c04c8011000a0c2415f854c800b000c00281570a55011e0008045079613d2001c00300d100261c88387001100b6000832e8007000c003c04b00020e6c0228387070a08bc085823509f2156c04c8309001e))) (q (q (ReplayFast.packedGroup 6 0x4b2029c35f07060e7c0b6404f86d6014a012c1a50049008e12d838706c2008c0274053874a0412025c1a3004901061b380bf00a60ee2018c0ff08c100861ad817b02fa008400d809300f5005618e8460801f003c0bd801480230e14008402f870a043a005c0310015000e10c8002802703cc009401d83ee120200bc3a1056e052406782b500a9004616b814c800300041c183a3005602a40d28011002e010400e8161026a00bc06d8056805f000401580a9020600440ae8017008205d4025802f00b20af200ec00100b2004401580a9002e01040ba810302ba0dcc0d283a3035e012c017814502ca0324066829701f6021c177816902fa0072017c059056e00ba025c2b902e50106081833102ba00ac1b98177064e0104030804b0706056c081833107460acc04e80b7052e03ec1778560802f0004081801100b200ac054837305fe01bc00b816507060c8c0ad810302ba0e8c0d78059028a0394066829701f6021a00bc0010022040c0ae802b015205dc0208061002e012e036857c802f000401580a90022040c0ae817700c2037c1b982b3015e01c40a980ee8023000401580a9035e0e8c098810302f2036c08380590312052402681670132012c01880a501d6040c0d783a3026201640bc80db009a059c0a4801102360d6c00b814a813306bc0c4802b07060c9c0ad8099016f06bc1d18011013a0d3c08d408d822a0232054c051015203040b140a980a2000401b80e506ca162404180f8806f039c230400180561214028800102b211ba000c47b016e10c421683ef07c602f41b9803701c60ea40d1818100e2053c054808b033e06a40c4813502c20d540b78000806f10c4216847108de0ab401b40b7816e01440608118816f02f405b8361018e040423781190562116201bc31b006d02de02880b7023104ce1b080c681e70ca407940bd817a00ac0738462817b00ac0998460813b06940af409984ea04dc04e400b801601e405e406d81c601b404c40e5875206bc0818059056e03940a44025835e0dbc012415b874606120acc2a90231047623d82a908dd006608e801882ab0c54240415381ea09f423e4149866a0ccc0264051863611ba00ac36f0b3a0642006c291009100160028015001a0142003c3a5000d0146100805080030c0c0a4800080df057419e401783a6005a032c06f027e019409e4095860215c2014c3a9079d0046008809480330064014409d813a0432036c0e3029e01b40ac40f584f611ea060c0c108d60aac22840b781ea0abc05b40f988da0ac422b40038436000c07c411b86de0552072c15301ca068c0e440f9875215e207ac4690562114a05bc2ad08a1026e23d82a708e1024e0eb811a80ab06c402640218042006a015c3730292015424c842d07c610ac1408365013611c414780b7012600aa04dc25500ea03e4216840d04cd00ae0bf82df005501561b9805502b5016611e810280ab0dcc0a48055050211ec155836500e605c417080f480ab11ec22c818b013611c40c6848504f601641708054831b0e0c1d181850626015602a81db08dd062e23d827b08ca126406b84330086017c23b818d031611c20c6c47b013709ec04d418b86c20e1c12d812303ba076c0eb8015029a0b5c04a409b854e026a055c033015506261d480e302f1061e1568118830b0d842bc409384a6024a0c1c05d0036097c05ec0bd0159026604c815882a306c40a840c381ae030a09ec1a70279058e1b28588825b0c940964067834a019a09ec325006604f2087c32307290196032810e827f069c0198325027d05260a4848282a30e840a840c185520302031c26b00c502c6058837482ab16740ca4139863a0c6c243412f825e060205ac417016902e61b280b8822f03f408b4131834a04e206cc38501b1049e1c2812680070e4400140a78632029a091c17b0261047e148801a82130c940b040f183060d640aa40858356021202cc0b100b102260d58108804b0e8c0e381c50112009206cc3230259006600c813d046e0362009c32101e10036009811f0246058c00640af834a02ba0c1c20300a105e60d281c882e708f40ae804c80b7016c0cf417180e60f920b7c28f003505b6192857a828b069c0a9814481cf0c74073416986e206520b2c089020505861b0857a81cf03fc0734089847a02220afc3870729007e1d28291003d056e24182f908fd05660d280aa82af0a442c24127834e0c8c09341558406005a073c1550686039a0aac0b106ed024e038801a80cf0e14190806680d30604049806881bb03740a0408f811e0a6a076c40d01d9054e0ba8173009900b6151802c82a30db419b802481430284128818081130574044407d80fa05020a7c1a501c602ba02ac2a900a9000e0558003015d021e2b780870ac905060d581ba812b098404a8141002d05361b8814b06b900e61548038829705ec0be80148223059c088411b84ba005403b801a819706ac0ce4057819202aa017c057009a00bc06540f3823603ca063c323070a031a07bc0f702fd04ce07f813282930bf423340bb874a0a5405d40b581ae0b1a040c0ff016a0202073c0e705c902161b18084828f039c040414582720132053c0ff01ce029a03ec07d0301030e14f80be80d70bec035407f81fe030a00ec0a90156007403f414381ae02fa01cc23f0071025e03a8096828308d4103413b850e) (ReplayFast.packedGroup 5 0x4402b8480801b000404d809708e1002e0d3800a80070c8c00c4001800611640008465000f01cc050400380061044022800f08e201d40c04003801a120c001800f08e2001c12a826f00ea099a007c00f001a120a007c003009d00360008465001a12141408084801b0e841598477001e003412c801308e20a3c168824b048e11bc14c80170901004e001800d0026120c1b282b3024a11da006c2b308ee119c006848306ca007c23882a105060de4076842c803f0034241836508ce0acc23b83a1070609fc1bc842f003e0c4c016846f064a01ea00fc16100f500361598477000600340178470801f000c070800f003e0b34024401f859a120c233828d009a00ac04a400f81c2034415984770742000c00084650026120c1b28499086a049402381bb08e206a4147836f001e013401080cf0222063a009c2950091000e0008465000611c400984610052007c2418075006e121401f8481030206ac04683e0807f01d40008465030201f40d583e107d2034402d83ed007e02ec04580cb08ce044c14280f1013e11da01bc2b308ee00be15080968053000c238802f08dd007e00084da8027004c0d3800308e20004232812702aa007c237805300da121200fc075055a0f92001c0030026049c240836b003e0bdc0aa82d5005211bc01b825b08ee0a8c0484037824e12041b5801f05ee047c03880c5021500a6093848105aa05541d281a705c60d34210811f008a04aa009c0010331000e0008199006200541b5801f05ee03da000c03700de120c001826f06ca00ac1ba842d07de04bc058807101fa00040198030800701bc2418365006e00a407180a5002611c41b0828100560dd4216841d0006000407e82e880df1614148801308e100de0438098802700dc0098483014a038c017846f0176119c1398075012e0a8423b805500fe1182009c365002612040158082802701bc009848280df00bc2378067006f01bc22c402f855a025a009c0a5005600bc0728013090a061c237402f805600da009c02b075200bc072834b090a004c08c82a108ed02961c48155002a03640998483027611c2050c45901a6029403e80a1090a0acc23b40a588f61164155818107c609f405a409988b2120c039802b0131027614580ee813302e4241408788b2055c238806f855e025a025c197009500be0d1802e8067069c019806f027901ee24180370056120a037c0ad022604a2036c1ab006601b41f983e307de0604090819e80db05040dc80d102d602ac09f808b022d00960cb802480c3035c06e808880b301cc06a80a0809b0ad415b8151009900461b081df0021015e07f8146800f0dac0034055870e)) (q (ReplayFast.packedGroup 4 0x11ea004c00300e2000423d802b0139001e003846480070034000847b001211bc0078483001611dc02e829308ce08cc11f800308b20354039856701d2065c2b54003801e120c006800b08ee01741498467070e000c004846f000211ec008846500a200e2008c001023a11ec01280110909002e006800f0906002c22c8259000211ec0018009023a11bc0098485053212041c2801100c21192008c3a7034a065c00880408027000423d800d001e120c00584590006002408e8383073e00440a1802508c9004618981610271002e000805908f5000e137801108ce0024006805100ba11dc000811d08de02cc01a80fd006200f400984590016069c00d818301260d640138003003a0842009c00900a2000408e847b0876104c0474011800209e423d400f8012003c000811d0056014408640098012120c015800f06f610b41f183ef02fe03f401880330131003e00080f480130034000847b03b60dac2338279001203f40bf83e107d20f8c2b98043001e1194044848501ae02d402f82ab08ee11640298022801f004405140098002003c004819705ee00442308031014e15a4240807300ce1162008c04b00aa0aea007c00d03b6119c232800f00ca001e0038458801f000423d800d03b2118400a803102fe02cc1f3829f007611dc035825b08fe) (q (ReplayFast.packedGroup 2 0x6041f085730012120c00283a7073e11940448484800b000c038800108f600140348470800b076c0008467000a0e0c1c382ba800b0424001807900ee002c004848306be000423d8015000a09a412d858508ee030c2324005800601c40c083e700760054018806b08fe1184091800501021202005c00104fa) (ReplayFast.packedGroup 1 0x7000a000400180630b09001e0008098800b001c000c001000a0474001807100a20f92002c00300e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11924 : (runProg 5 (evenMask 217) (s11924,get4 s11924 0) p11924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h114 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5112 u20 20) u56 56) u84 84) u93 93) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u50 := (R (R (R (R (R Z5180 u20 20) u56 56) u84 84) u114 114) u120 120)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s11924 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1903,Z3649,(R u1 Z6 1)⟩,⟨(R (R Z492 u76 76) u90 90),(R u43 (R u12 Z2252 12) 43),(R (R (R (R Z5187 u20 20) u56 56) u84 84) u120 120),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2717 u84 84) u120 120),(R Z6312 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3120,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),(R u7 Z1984 7),Z3783,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z675 u30 30),(R u62 Z2354 62),(R (R Z5836 u56 56) u120 120),(R Z675 u30 30)⟩,⟨(R (R Z1073 u69 69) u93 93),(R u126 Z2806 126),Z6432,(R (R Z1073 u69 69) u93 93)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R u126 Z3293 126),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z2052,Z3876,(R u71 Z320 71)⟩,⟨(R u71 Z739 71),(R u111 Z2451 111),Z6068,(R u71 Z739 71)⟩,⟨Z1129,Z2877,Z6532,Z1129⟩,⟨Z1640,Z3373,Z1640,Z1640⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z2128 121),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u71 Z363 71)⟩,⟨Z799,(R u50 Z2573 50),(R Z6196 u28 28),Z799⟩,⟨(R u71 Z1169 71),(R u126 (R u121 Z2997 121) 126),Z6694,(R u71 Z1169 71)⟩,⟨Z1765,Z3563,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1921 u69 69),Z3689,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u12 Z557 12),(R u12 Z2260 12),(R (R Z5307 u56 56) u120 120),(R u12 Z557 12)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z2735,Z6348,(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u91 Z1373 91),(R u62 Z3191 62),(R u91 Z1373 91),(R u91 Z1373 91)⟩⟩,⟨⟨(R Z268 u5 5),(R u7 Z1996 7),Z3854,(R Z268 u5 5)⟩,⟨(R Z701 u110 110),(R u62 Z2362 62),(R Z6008 u68 68),(R Z701 u110 110)⟩,⟨Z1077,Z2825,(R Z6456 u28 28),Z1077⟩,⟨Z1553,(R u126 Z3306 126),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z331 71),Z2071,Z3881,(R u71 Z331 71)⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z2480 u64 64),Z6104,(R u111 (R u71 Z746 71) 111)⟩,⟨(R u7 Z1139 7),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6568 u28 28),(R u7 Z1139 7)⟩,⟨Z1656,Z3388,Z1656,Z1656⟩⟩,⟨⟨(R u1 Z392 1),Z2166,(R (R Z5138 u20 20) u84 84),(R u1 Z392 1)⟩,⟨(R Z807 u76 76),(R (R u50 (R Z2586 u34 34) 50) u58 58),Z6236,(R Z807 u76 76)⟩,⟨(R u71 Z1175 71),(R u121 Z3045 121),(R Z7085 u28 28),(R u71 Z1175 71)⟩,⟨Z1825,Z3569,Z1825,Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1949 u34 34),Z3715,(R u65 Z32 65)⟩,⟨(R u29 Z615 29),Z2280,Z5710,(R u29 Z615 29)⟩,⟨(R (R Z966 u67 67) u84 84),Z2770,Z6376,(R (R Z966 u67 67) u84 84)⟩,⟨(R u91 Z1390 91),(R u126 Z3199 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩⟩,⟨⟨Z290,(R u71 Z2013 71),Z3861,Z290⟩,⟨Z705,(R u62 Z2368 62),Z6032,Z705⟩,⟨Z1105,Z2862,Z6476,Z1105⟩,⟨(R u91 Z1597 91),Z3324,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u7 Z335 7),(R Z2082 u120 120),(R (R Z4910 u20 20) u84 84),(R u7 Z335 7)⟩,⟨Z758,(R Z2506 u110 110),(R Z6132 u28 28),Z758⟩,⟨(R u7 Z1146 7),(R u121 Z2954 121),Z6596,(R u7 Z1146 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3472,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z440,(R u43 Z2243 43),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),Z440⟩,⟨(R u1 Z823 1),Z2658,(R Z6256 u28 28),(R u1 Z823 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R u121 (R u91 Z3059 91) 121),(R Z7764 u28 28),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1850,Z3593,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u98 Z1962 98),Z3762,(R u1 Z38 1)⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z2316 u47 47) u61 61),(R (R Z5771 u56 56) u120 120),(R (R Z651 u69 69) u93 93)⟩,⟨(R u29 Z1041 29),(R u62 Z2781 62),Z6408,(R u29 Z1041 29)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z304 7),(R u111 (R u71 Z2021 71) 111),Z3868,(R u7 Z304 7)⟩,⟨(R u7 Z719 7),(R u111 Z2443 111),Z6052,(R u7 Z719 7)⟩,⟨Z1125,(R Z2872 u120 120),Z6500,Z1125⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3341,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u43 Z2095 43) 57),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u7 Z341 7)⟩,⟨Z782,(R u121 Z2548 121),Z6172,Z782⟩,⟨(R u71 Z1161 71),(R u121 Z2961 121),Z6652,(R u71 Z1161 71)⟩,⟨(R u98 Z1743 98),Z3519,(R u98 Z1743 98),(R u98 Z1743 98)⟩⟩,⟨⟨Z484,(R u43 Z2247 43),(R (R Z5171 u20 20) u84 84),Z484⟩,⟨(R u65 Z847 65),(R u50 Z2668 50),Z6276,(R u65 Z847 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1885,Z3620,Z1885,Z1885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1905,Z3651,(R u1 Z7 1)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z2256,(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z2718 u84 84) u114 114) u120 120),Z6316,(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u126 (R u121 Z3151 121) 126),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u7 Z1987 7),Z3803,(R u98 (R u65 Z71 65) 98)⟩,⟨Z679,(R u62 Z2356 62),(R (R Z5867 u56 56) u120 120),Z679⟩,⟨(R (R Z1074 u69 69) u93 93),(R u126 Z2807 126),Z6436,(R (R Z1074 u69 69) u93 93)⟩,⟨(R u126 Z1541 126),(R u126 Z3294 126),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2053 u56 56),Z3877,(R u71 Z321 71)⟩,⟨(R u111 (R u71 Z740 71) 111),(R u111 (R Z2453 u107 107) 111),Z6076,(R u111 (R u71 Z740 71) 111)⟩,⟨(R u7 Z1132 7),(R u57 Z2939 57),(R Z6536 u28 28),(R u7 Z1132 7)⟩,⟨Z1649,Z3382,Z1649,Z1649⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2157 u34 34) u58 58),(R (R Z5072 u20 20) u84 84),(R u71 Z364 71)⟩,⟨Z800,(R (R u50 (R Z2581 u34 34) 50) u58 58),Z6200,Z800⟩,⟨(R u71 Z1171 71),(R u57 Z3019 57),Z6700,(R u71 Z1171 71)⟩,⟨(R Z1788 u3 3),Z3564,(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1923 u69 69),Z3690,(R u65 Z21 65)⟩,⟨Z599,(R u12 Z2261 12),(R (R Z5647 u56 56) u120 120),Z599⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R Z2740 u61 61),Z6352,(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨(R u91 Z1375 91),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z2007 71),Z3858,(R Z269 u5 5)⟩,⟨(R Z702 u110 110),(R u62 Z2364 62),(R Z6012 u68 68),(R Z702 u110 110)⟩,⟨Z1079,Z2836,Z6460,Z1079⟩,⟨(R u29 Z1557 29),Z3318,(R u29 Z1557 29),(R u29 Z1557 29)⟩⟩,⟨⟨(R u71 Z332 71),Z2074,Z3882,(R u71 Z332 71)⟩,⟨(R u71 Z748 71),(R u111 Z2485 111),Z6112,(R u71 Z748 71)⟩,⟨(R u7 Z1141 7),(R u121 Z2951 121),Z6576,(R u7 Z1141 7)⟩,⟨Z1658,Z3390,Z1658,Z1658⟩⟩,⟨⟨(R u65 Z415 65),(R u98 Z2177 98),(R (R Z5141 u20 20) u84 84),(R u65 Z415 65)⟩,⟨(R Z810 u76 76),Z2613,Z6244,(R Z810 u76 76)⟩,⟨Z1182,(R u121 (R u91 Z3048 91) 121),(R Z7132 u28 28),Z1182⟩,⟨Z1827,Z3570,Z1827,Z1827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u98 Z1951 98),Z3733,(R u65 Z33 65)⟩,⟨(R Z621 u5 5),Z2282,Z5725,(R Z621 u5 5)⟩,⟨Z1023,Z2772,Z6380,Z1023⟩,⟨(R u91 Z1391 91),(R u126 Z3208 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩⟩,⟨⟨Z293,(R u71 Z2016 71),Z3863,Z293⟩,⟨(R u7 Z707 7),(R u111 Z2430 111),Z6040,(R u7 Z707 7)⟩,⟨Z1108,Z2865,Z6488,Z1108⟩,⟨(R Z1603 u93 93),Z3326,(R Z1603 u93 93),(R Z1603 u93 93)⟩⟩,⟨⟨(R u7 Z337 7),Z2083,(R (R Z4911 u20 20) u84 84),(R u7 Z337 7)⟩,⟨(R u12 Z770 12),(R u57 (R u50 Z2509 50) 57),Z6136,(R u12 Z770 12)⟩,⟨(R u7 Z1148 7),(R u121 Z2958 121),Z6600,(R u7 Z1148 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3498,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R u43 Z2244 43),(R (R Z5167 u20 20) u84 84),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u65 Z840 65),Z2661,Z6260,(R u65 Z840 65)⟩,⟨Z1210,Z3071,Z1210,Z1210⟩,⟨Z1871,Z3615,Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u98 Z1963 98),Z3763,(R u1 Z41 1)⟩,⟨Z652,(R (R Z2318 u47 47) u61 61),Z5772,Z652⟩,⟨(R Z1046 u5 5),(R u62 (R u50 Z2789 50) 62),Z6416,(R Z1046 u5 5)⟩,⟨(R u29 Z1461 29),(R (R (R Z3235 u47 47) u61 61) u64 64),(R u29 Z1461 29),(R u29 Z1461 29)⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z2022 71),Z3873,(R u7 Z314 7)⟩,⟨(R u7 Z722 7),(R u111 (R Z2448 u107 107) 111),Z6056,(R u7 Z722 7)⟩,⟨Z1126,(R Z2873 u120 120),Z6508,Z1126⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3351,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z2115 121),(R (R Z5065 u20 20) u84 84),(R u7 Z342 7)⟩,⟨Z787,(R u121 Z2550 121),Z6176,Z787⟩,⟨(R u71 Z1163 71),(R u121 Z2963 121),Z6656,(R u71 Z1163 71)⟩,⟨(R u98 Z1749 98),Z3545,(R u98 Z1749 98),(R u98 Z1749 98)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u43 Z2248 43),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z849 65),(R u50 Z2669 50),Z6292,(R u65 Z849 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z3097 u28 28) u58 58) u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z1893 u5 5),Z3642,(R Z1893 u5 5),(R Z1893 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1919 u69 69),Z3663,(R u1 Z16 1)⟩,⟨(R u12 Z548 12),(R u12 Z2257 12),(R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120),(R u12 Z548 12)⟩,⟨(R (R Z913 u84 84) u114 114),Z2723,Z6328,(R (R Z913 u84 84) u114 114)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u126 (R u121 Z3155 121) 126),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u7 Z1990 7),Z3830,(R (R Z164 u3 3) u20 20)⟩,⟨Z680,(R u62 Z2358 62),(R Z5984 u68 68),Z680⟩,⟨(R (R Z1075 u69 69) u93 93),(R u126 Z2818 126),Z6448,(R (R Z1075 u69 69) u93 93)⟩,⟨(R u126 Z1542 126),(R u126 Z3302 126),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z2055 u56 56),Z3878,(R u71 Z322 71)⟩,⟨(R u71 Z742 71),Z2454,Z6084,(R u71 Z742 71)⟩,⟨(R u7 Z1135 7),(R u57 Z2940 57),(R Z6544 u28 28),(R u7 Z1135 7)⟩,⟨Z1654,Z3384,Z1654,Z1654⟩⟩,⟨⟨(R u71 Z368 71),(R Z2159 u58 58),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u71 Z368 71)⟩,⟨Z804,(R (R u50 Z2582 50) u58 58),Z6212,Z804⟩,⟨(R u71 Z1172 71),(R u57 (R u43 Z3021 43) 57),(R Z6879 u68 68),(R u71 Z1172 71)⟩,⟨(R Z1814 u67 67),Z3566,(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1924,Z3708,(R u65 Z22 65)⟩,⟨Z606,(R u12 Z2262 12),(R (R Z5651 u56 56) u120 120),Z606⟩,⟨(R (R Z940 u3 3) u20 20),Z2766,Z6356,(R (R Z940 u3 3) u20 20)⟩,⟨(R u91 Z1384 91),(R u126 Z3195 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z2010 71),Z3859,(R Z270 u5 5)⟩,⟨(R Z703 u110 110),(R u62 Z2365 62),(R Z6024 u68 68),(R Z703 u110 110)⟩,⟨Z1088,Z2837,Z6468,Z1088⟩,⟨(R u29 Z1569 29),Z3319,(R u29 Z1569 29),(R u29 Z1569 29)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z2077 u120 120),Z3883,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u111 (R u71 Z749 71) 111),(R u111 Z2487 111),Z6120,(R u111 (R u71 Z749 71) 111)⟩,⟨(R u7 Z1143 7),(R u121 Z2952 121),Z6580,(R u7 Z1143 7)⟩,⟨(R u1 Z1672 1),Z3443,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u65 Z418 65),(R Z2185 u110 110),(R (R Z5144 u20 20) u84 84),(R u65 Z418 65)⟩,⟨Z811,Z2632,Z6248,Z811⟩,⟨(R Z1203 u20 20),(R u121 Z3055 121),Z7288,(R Z1203 u20 20)⟩,⟨Z1828,Z3589,Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1954,Z3756,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z632,Z2285,(R (R Z5747 u56 56) u120 120),Z632⟩,⟨(R u29 Z1032 29),(R u62 (R u50 Z2777 50) 62),Z6400,(R u29 Z1032 29)⟩,⟨(R u91 Z1393 91),(R u126 (R Z3210 u110 110) 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨(R Z294 u69 69),(R u111 (R u71 Z2018 71) 111),Z3864,(R Z294 u69 69)⟩,⟨(R u7 Z710 7),(R u111 Z2435 111),Z6044,(R u7 Z710 7)⟩,⟨Z1118,Z2866,Z6492,Z1118⟩,⟨Z1606,Z3328,Z1606,Z1606⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u43 Z2086 43) 57),(R (R Z4914 u20 20) u84 84),(R u7 Z339 7)⟩,⟨(R u12 Z771 12),(R u57 (R u50 Z2512 50) 57),Z6148,(R u12 Z771 12)⟩,⟨(R u7 Z1149 7),(R u121 Z2959 121),Z6632,(R u7 Z1149 7)⟩,⟨(R u65 Z1698 65),Z3501,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R u43 Z2245 43),(R (R Z5168 u20 20) u84 84),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z843 65),Z2665,Z6268,(R u65 Z843 65)⟩,⟨Z1222,(R (R Z3092 u58 58) u64 64),Z1222,Z1222⟩,⟨Z1876,Z3616,Z1876,Z1876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1977,Z3776,(R u65 Z66 65)⟩,⟨Z653,(R Z2346 u110 110),(R (R Z5829 u56 56) u120 120),Z653⟩,⟨Z1056,(R u62 (R u50 Z2790 50) 62),Z6424,Z1056⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z3259,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R u111 (R u71 Z2023 71) 111),Z3874,(R u7 Z315 7)⟩,⟨(R u71 Z733 71),(R u111 (R Z2449 u107 107) 111),Z6060,(R u71 Z733 71)⟩,⟨Z1127,(R Z2874 u120 120),Z6512,Z1127⟩,⟨Z1637,Z3353,Z1637,Z1637⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z2117 121),(R (R Z5068 u20 20) u84 84),(R u7 Z344 7)⟩,⟨Z788,(R u121 Z2551 121),Z6188,Z788⟩,⟨(R u71 Z1165 71),(R u121 Z2964 121),Z6672,(R u71 Z1165 71)⟩,⟨(R u98 Z1753 98),Z3546,(R u98 Z1753 98),(R u98 Z1753 98)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u43 (R u12 Z2249 12) 43),(R (R Z5176 u20 20) u84 84),(R (R Z489 u76 76) u90 90)⟩,⟨Z864,(R u50 Z2680 50),Z6304,Z864⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3118,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z1895 u5 5),Z3644,(R Z1895 u5 5),(R Z1895 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1920 u69 69),Z3675,(R u1 Z17 1)⟩,⟨(R u12 Z551 12),(R u12 Z2258 12),(R (R Z5265 u56 56) u120 120),(R u12 Z551 12)⟩,⟨(R (R Z915 u90 90) u114 114),Z2732,Z6332,(R (R Z915 u90 90) u114 114)⟩,⟨(R u91 Z1372 91),(R u126 (R u121 Z3156 121) 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩⟩,⟨⟨Z247,(R u7 Z1993 7),Z3833,Z247⟩,⟨Z689,(R u62 Z2360 62),(R (R Z5992 u28 28) u68 68),Z689⟩,⟨Z1076,(R (R Z2821 u114 114) u120 120),Z6452,Z1076⟩,⟨(R u126 Z1546 126),(R u126 Z3303 126),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u71 Z330 71),Z2067,Z3880,(R u71 Z330 71)⟩,⟨(R u71 Z745 71),(R (R Z2477 u47 47) u64 64),Z6100,(R u71 Z745 71)⟩,⟨(R u7 Z1137 7),(R u57 Z2945 57),(R Z6552 u28 28),(R u7 Z1137 7)⟩,⟨Z1655,Z3385,Z1655,Z1655⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2160 u34 34) u58 58),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),(R u71 Z370 71)⟩,⟨(R Z805 u76 76),(R (R u50 (R Z2585 u34 34) 50) u58 58),Z6232,(R Z805 u76 76)⟩,⟨(R u71 Z1174 71),(R u57 (R u43 Z3030 43) 57),Z7077,(R u71 Z1174 71)⟩,⟨Z1818,Z3568,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1928,Z3713,(R u65 Z31 65)⟩,⟨(R u29 Z609 29),Z2279,Z5709,(R u29 Z609 29)⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z2767,(R Z6364 u28 28),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,⟨(R u91 Z1389 91),(R u126 Z3197 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩⟩,⟨⟨Z287,(R u111 (R u71 Z2012 71) 111),Z3860,Z287⟩,⟨(R Z704 u110 110),(R u62 Z2367 62),(R Z6028 u68 68),(R Z704 u110 110)⟩,⟨Z1103,Z2839,Z6472,Z1103⟩,⟨(R u91 Z1586 91),Z3322,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z334,(R Z2079 u120 120),Z3886,Z334⟩,⟨(R u111 (R u71 Z751 71) 111),(R u111 Z2489 111),Z6124,(R u111 (R u71 Z751 71) 111)⟩,⟨(R u7 Z1145 7),(R u121 Z2953 121),Z6584,(R u7 Z1145 7)⟩,⟨(R u1 Z1674 1),Z3454,(R u1 Z1674 1),(R u1 Z1674 1)⟩⟩,⟨⟨(R u65 Z424 65),Z2242,(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),(R u65 Z424 65)⟩,⟨(R u1 Z814 1),Z2646,Z6252,(R u1 Z814 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 (R u91 Z3057 91) 121),Z7484,(R (R Z1205 u20 20) u56 56)⟩,⟨(R u98 Z1845 98),Z3591,(R u98 Z1845 98),(R u98 Z1845 98)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u98 Z1957 98),Z3759,(R u1 Z36 1)⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z2291 u76 76) u107 107),Z5761,(R (R Z649 u69 69) u93 93)⟩,⟨(R u29 Z1038 29),(R u62 Z2780 62),Z6404,(R u29 Z1038 29)⟩,⟨(R u91 Z1427 91),(R (R (R Z3232 u47 47) u61 61) u64 64),(R u91 Z1427 91),(R u91 Z1427 91)⟩⟩,⟨⟨(R Z297 u69 69),(R u71 Z2019 71),Z3866,(R Z297 u69 69)⟩,⟨(R u7 Z716 7),(R u111 Z2437 111),Z6048,(R u7 Z716 7)⟩,⟨Z1123,Z2869,(R Z6496 u28 28),Z1123⟩,⟨Z1614,Z3337,Z1614,Z1614⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z2089 57),(R (R Z4917 u20 20) u84 84),(R u7 Z340 7)⟩,⟨(R u12 Z777 12),(R u121 Z2544 121),Z6168,(R u12 Z777 12)⟩,⟨(R u71 Z1158 71),(R u121 Z2960 121),Z6636,(R u71 Z1158 71)⟩,⟨(R u98 Z1740 98),Z3505,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z473,(R u43 (R u12 Z2246 12) 43),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),Z473⟩,⟨(R u65 Z845 65),Z2666,Z6272,(R u65 Z845 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1879,Z3619,Z1879,Z1879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u7 Z1981 7),Z3780,(R u65 Z67 65)⟩,⟨Z654,(R u62 Z2351 62),(R (R Z5832 u56 56) u120 120),Z654⟩,⟨(R (R Z1070 u69 69) u93 93),(R u62 Z2792 62),Z6428,(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u126 Z3291 126),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2041,Z3875,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z736 71),(R u111 (R Z2450 u107 107) 111),(R Z6064 u28 28),(R u71 Z736 71)⟩,⟨Z1128,(R Z2875 u120 120),Z6516,Z1128⟩,⟨Z1638,Z3372,Z1638,Z1638⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z2119 121),(R (R Z5069 u20 20) u84 84),(R u71 Z362 71)⟩,⟨Z798,(R u50 Z2564 50),Z6192,Z798⟩,⟨(R u71 Z1167 71),(R u126 (R u121 Z2992 121) 126),Z6688,(R u71 Z1167 71)⟩,⟨(R u98 Z1756 98),Z3548,(R u98 Z1756 98),(R u98 Z1756 98)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R u43 Z2250 43),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R (R Z490 u76 76) u90 90)⟩,⟨(R u50 (R u26 Z882 26) 50),(R (R (R Z2714 u84 84) u114 114) u120 120),Z6308,(R u50 (R u26 Z882 26) 50)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3119,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z1897 u5 5),Z3645,(R Z1897 u5 5),(R Z1897 u5 5)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11924 ok11924)
