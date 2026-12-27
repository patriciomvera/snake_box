import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28925 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918833285130780679) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 837768494790950964) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291179273090748661770) (lf 7453250299084138692628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 909419)) (node (node (lf 647185) (lf 963862685005709336) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 981902372551442504) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465225) (lf 1044946174559731738) (lf 5436465225) (lf 5436465225)) (lf 3211535)) (node (node (lf 83418980840614172431630340) (lf 756690504137375772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 5903588682303826657288) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1044942877098541098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227975)) (node (node (lf 87971467575436) (lf 954855485617012776) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564833) (lf 8781587002582412951560) (lf 1564833) (lf 1564833)) (node (lf 15772442787) (lf 999917878088810570) (lf 15772442787) (lf 15772442787)) (lf 3408249))) (node (node (node (lf 106663500726406) (lf 116557292929096) (lf 106663500726406) (lf 106663500726406)) (node (lf 1035920284480454790) (lf 918833288083767348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053962173398212802) (lf 6272586621870053474326) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 202317522141232)) (node (node (lf 1695919) (lf 918833285130780696) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 128650914381896) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 8781559994178788212768) (lf 6107603027) (lf 6107603027)) (lf 3326235)) (node (node (lf 117658348609670) (lf 8043591149838238384156) (lf 117658348609670) (lf 117658348609670)) (node (lf 516119) (lf 7305586267904576503816) (lf 516119) (lf 516119)) (node (lf 1558295504352788506) (lf 7453376415266868084784) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 12819112095) (lf 981877085797302312) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 7674512144379207122956) (lf 15235342531) (lf 15235342531)) (lf 56631493189671) (lf 3408255))) (node (node (node (lf 1630343) (lf 117656804851798) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 981883682867068980) (lf 128104447402149) (lf 128104447402149)) (node (lf 936861435992506508) (lf 7453340372176197894166) (lf 936861435992506508) (lf 936861435992506508)) (lf 958549)) (node (node (lf 10805715081) (lf 119852807815192) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 981901275053113428) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1044949473765752868) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 85769960620060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 7305658325498614562824) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 7674737351848366751806) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408225)) (node (node (lf 10805829789) (lf 837764096744439852) (lf 10805829789) (lf 10805829789)) (node (lf 116561924366530) (lf 972867688861040652) (lf 116561924366530) (lf 116561924366530)) (lf 135805726941351) (lf 9060679704))) (node (node (node (lf 42334217707533) (lf 128651921129578) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831894059) (lf 918836585008037946) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 999917874599149590) (lf 14027448523) (lf 14027448523)) (lf 3318163)) (node (node (lf 10403111059) (lf 117655797940248) (lf 10403111059) (lf 10403111059)) (node (lf 3288670225) (lf 1026940569861783642) (lf 3288670225) (lf 3288670225)) (node (lf 52232641372183) (lf 7674737338654227218470) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 981886983952621714) (lf 7895981175048344272936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124061) (lf 7674701293364533772296) (lf 4094124061) (lf 4094124061)) (node (lf 6913040483) (lf 1044949475913236548) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 8338730055520019054755) (lf 963864886311043116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1044949472155140108) (lf 127008023044291) (lf 127008023044291)) (lf 61030076801099) (lf 1053934678895296523)))) (node (node (node (node (lf 286731) (lf 981883680853491723) (lf 286731) (lf 286731)) (node (lf 1026919682362613922) (lf 98962489540660) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 120410416455883) (lf 7674728321559367811092) (lf 120410416455883) (lf 120410416455883)) (lf 909359)) (node (node (lf 647199) (lf 1053934678895296536) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 1026940568519524424) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223437) (lf 999917874867585050) (lf 6510223437) (lf 6510223437)) (lf 3326223)) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074901) (lf 972854494452875272) (lf 4094074901) (lf 4094074901)) (node (lf 14564376788) (lf 972888581595545642) (lf 14564376788) (lf 14564376788)) (lf 3424585)) (node (node (lf 2214846491) (lf 92367030386728) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1071984263790706696) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105700) (lf 1071975472529522768) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 126450682888203) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 8486457135990288580660) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 972865490508840982) (lf 42336231399437) (lf 42336231399437)) (lf 811059)) (node (node (lf 2214731789) (lf 1026919677798285336) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470564) (lf 954875279242330188) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586579) (lf 127557845647392) (lf 6107586579) (lf 6107586579)) (lf 3178785)) (node (node (lf 18143619768329) (lf 837755297430192156) (lf 18143619768329) (lf 18143619768329)) (node (lf 434201) (lf 1044917586049024008) (lf 434201) (lf 434201)) (node (lf 122060489244826) (lf 1044946176036126768) (lf 122060489244826) (lf 122060489244826)) (lf 3359063)) (node (node (lf 14966579355) (lf 1053934679835361320) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8781316788803793485836) (lf 1613893) (lf 1613893)) (lf 128108608643271) (lf 85770966892568))) (node (node (node (lf 79791760605864921497911300) (lf 119854821228555) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 1026919679140855860) (lf 97318121808009) (lf 97318121808009)) (node (lf 114362968211596) (lf 7453367393773962166294) (lf 114362968211596) (lf 114362968211596)) (lf 25233924212)) (node (node (lf 14027071633) (lf 128649974579224) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8634103163766457532500) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650685190164) (lf 7453277330577507614758) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195179)) (node (node (lf 87421711769747) (lf 8486457122796149047324) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834533905444192282) (lf 1044926382142177288) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1004422578034032798) (lf 1044946176975650878) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3514795)) (node (node (lf 2617548835) (lf 1026915279751938092) (lf 2617548835) (lf 2617548835)) (node (lf 125358554316997) (lf 7453250294686092181516) (lf 125358554316997) (lf 125358554316997)) (lf 9076870068535266394278) (lf 837755296490422279))) (node (node (node (lf 95118293082253) (lf 810733698323546136) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 954875276826345544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 7453205266386399789082) (lf 13893198023) (lf 13893198023)) (lf 3178761)) (node (node (lf 14161240211) (lf 1053962166686400536) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 126451891093600) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881991) (lf 972888581327110182) (lf 122610110881991) (lf 122610110881991)) (lf 3359035)) (node (node (lf 15944730714125) (lf 810740296735686696) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 972885280778911752) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7181492323) (lf 1071984267817238596) (lf 7181492323) (lf 7181492323)) (lf 3375473)) (node (node (lf 55528894341157) (lf 1026915279752134700) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 7305586274501646270484) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1630363545428901930) (lf 837764092583575563)))) (node (node (node (node (lf 548899) (lf 98964099989511) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 98964100153396) (lf 6912598055) (lf 6912598055)) (node (lf 129207314784459) (lf 972888580119150612) (lf 129207314784459) (lf 129207314784459)) (lf 131407344877774)) (node (node (lf 1302673) (lf 94562832187416) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 125351037239368) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027440332) (lf 7453250305681208459296) (lf 14027440332) (lf 14027440332)) (lf 3162391)) (node (node (lf 954862087519248530) (lf 8043555121041219354652) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12148162724) (lf 5903624711100845686792) (lf 12148162724) (lf 12148162724)) (node (lf 1777878) (lf 8191291210914331230250) (lf 1777878) (lf 1777878)) (lf 3244363)) (node (node (lf 2080595991) (lf 8412634124301227360296) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 6051198665889813790732) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 130857454731374) (lf 128108474425509) (lf 128108474425509)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 1053954470104891403) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 963869282746941492) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 7453232285785140805654) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023635)) (node (node (lf 5435957257) (lf 102259413696536) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 981896877006602316) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 972870989006585892) (lf 14295916691) (lf 14295916691)) (lf 3293473)) (node (node (lf 2214797333) (lf 8412553052910864777244) (lf 2214797333) (lf 2214797333)) (node (lf 991257) (lf 7453205256490795139080) (lf 991257) (lf 991257)) (node (lf 1826911) (lf 999917876343980080) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 1318945) (lf 7822230229749414133804) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 972859992279531532) (lf 55530505183301) (lf 55530505183301)) (lf 131407277777063) (lf 98965106622488))) (node (node (node (lf 9664798854) (lf 9060679776) (lf 9664798854) (lf 9664798854)) (node (lf 792726454291169416) (lf 918836583665827898) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 7674737329858134196246) (lf 6376005711) (lf 6376005711)) (lf 25636487230)) (node (node (lf 1543675923) (lf 116554675683352) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 8412697199984778100822) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708356) (lf 7453340380972290916390) (lf 118761551708356) (lf 118761551708356)) (lf 3391789)) (node (node (lf 120407060603027) (lf 1026906483659112476) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1044928581165465608) (lf 102816351084699) (lf 102816351084699)) (node (lf 1004422578034032798) (lf 972886384317087812) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424613)) (node (node (lf 11476967587) (lf 8633995055385167888428) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 972874285930905612) (lf 56630687899719) (lf 56630687899719)) (lf 9076870067985174806694) (lf 1035913683047514123))) (node (node (node (lf 94568470151309) (lf 85768349646872) (lf 94568470151309) (lf 94568470151309)) (node (lf 129204227498147) (lf 1035940071326974024) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7453250302382673575962) (lf 16040714439) (lf 16040714439)) (lf 3293449)) (node (node (lf 46732801122323) (lf 8053850136) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 909801899371872264) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 999917875672891430) (lf 119311441649815) (lf 119311441649815)) (lf 3522875)) (node (node (lf 10478020867438799962132) (lf 8412526037910170271784) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228341791) (lf 1044943974328483848) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 1044946177512521798) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 1035922480349102124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1044917586854330388) (lf 40136939708425) (lf 40136939708425)) (lf 129207851638955) (lf 94564442800139)))) (node (node (node (node (lf 1597575) (lf 1035930175722176523) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 918833286473154612) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982156300482) (lf 1044949472692011028) (lf 981897982156300482) (lf 981897982156300482)) (lf 131407076245678)) (node (node (lf 1433735) (lf 1053936877918584856) (lf 1433735) (lf 1433735)) (node (lf 33538393350157) (lf 1053967664244621384) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027440272) (lf 1044942876427452448) (lf 14027440272) (lf 14027440272)) (lf 3162395)) (node (node (lf 84023517438318590189256710) (lf 6862999529118679597084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 1044916486537379848) (lf 516147) (lf 516147)) (node (lf 50033349713947) (lf 7453340386469849055280) (lf 50033349713947) (lf 50033349713947)) (lf 3457357)) (node (node (lf 6375596055) (lf 954855488033030184) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 7010429357724455305228) (lf 14161584323) (lf 14161584323)) (lf 1044961022799544484) (lf 3506557))) (node (node (node (lf 581639) (lf 1053958870097805396) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 981883681256456244) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082829) (lf 1044926383081701398) (lf 114912724082829) (lf 114912724082829)) (lf 1728691)) (node (node (lf 9731940489) (lf 102262634922008) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8634112166567665778764) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7453367401470543560740) (lf 14698569923) (lf 14698569923)) (lf 3309861)) (node (node (lf 32437673631771) (lf 981870486714122268) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405189057927249944) (lf 972867688592605192) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6510338135) (lf 7305793463174249873470) (lf 6510338135) (lf 6510338135)) (lf 3539291)) (node (node (lf 53328528744465) (lf 810742498980167724) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111747289283) (lf 8781343810401557757964) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526599) (lf 125353386082328))) (node (node (node (lf 221195) (lf 1053968763756265483) (lf 221195) (lf 221195)) (node (lf 1044931881915941000) (lf 102261024423994) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 972888580253368342) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 10134659219) (lf 981902372551442456) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1053959968602800214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551593620) (lf 7305793449980110340134) (lf 118761551593620) (lf 118761551593620)) (lf 3211569)) (node (node (lf 837756402579759250) (lf 6641602578033813061672) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816283967642) (lf 1044931879700398088) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457250336) (lf 1044946177378304068) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408231)) (node (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 972886380558991372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 128108541542568) (lf 810740295393411079))) (node (node (node (lf 112161730035853) (lf 837761893560287256) (lf 112161730035853) (lf 112161730035853)) (node (lf 129205167055019) (lf 116554675683400) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523156041) (lf 7453376403172240179226) (lf 44535523156041) (lf 44535523156041)) (lf 3244301)) (node (node (lf 29139004465157) (lf 128650914381848) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 909823889604427824) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 7453277332776530870314) (lf 135804653068439) (lf 135804653068439)) (lf 3457347)) (node (node (lf 86322065875085) (lf 7527109343968265453608) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1044946173351772168) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 127557845958726) (lf 15772475619) (lf 15772475619)) (lf 3424627)) (node (node (lf 125905692565667) (lf 7822257255745224917044) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477224663142137864) (lf 7674566191972782178324) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 129207784521898) (lf 94567060668460))))) (node (node (node (node (node (lf 155653) (lf 918833285130780683) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 918833285130944564) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 7453277320681902964756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 909415)) (node (node (lf 385035) (lf 981877083783626776) (lf 385035) (lf 385035)) (node (lf 1053944578930204834) (lf 117654187327560) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223439) (lf 8781559990880253329434) (lf 6510223439) (lf 6510223439)) (lf 3244303)) (node (node (lf 99516339626131) (lf 7527028272577902870556) (lf 99516339626131) (lf 99516339626131)) (node (lf 837768498751226002) (lf 7231754255613330292744) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 7453376411968333201450) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260743)) (node (node (lf 86321998758028) (lf 981877083783888936) (lf 86321998758028) (lf 86321998758028)) (node (lf 1450145) (lf 999917873659625480) (lf 1450145) (lf 1450145)) (node (lf 8634112179769926238370) (lf 127557845991498) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424633))) (node (node (node (lf 872488965) (lf 117656804573256) (lf 872488965) (lf 872488965)) (node (lf 1035923583082487942) (lf 8043735278220454035508) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 7453178242589612261398) (lf 1679437) (lf 1679437)) (lf 24696717360)) (node (node (lf 927837191354318982) (lf 963869282075574296) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95119232770189) (lf 954875277631717452) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 972891879459389472) (lf 5704933443) (lf 5704933443)) (lf 3391773)) (node (node (lf 18143619768341) (lf 810733701276532764) (lf 18143619768341) (lf 18143619768341)) (node (lf 319511) (lf 7453160220494521352200) (lf 319511) (lf 319511)) (node (lf 122610245066907) (lf 972886382974910512) (lf 122610245066907) (lf 122610245066907)) (lf 3424597)) (node (node (lf 14966595743) (lf 1053934678895755304) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 972858892767887372) (lf 14161633475) (lf 14161633475)) (lf 61029808136231) (lf 3441023))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 1035926877187604532) (lf 97318121824393) (lf 97318121824393)) (node (lf 936861435992506508) (lf 972881983183503382) (lf 936861435992506508) (lf 936861435992506508)) (lf 958517)) (node (node (lf 11879456905) (lf 6443040792) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1035944469373648980) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 127557845680164) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 8412634117704157593628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834534455804051498) (lf 7453232278088559411208) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245099727) (lf 7674755366246876266558) (lf 122610245099727) (lf 122610245099727)) (lf 3440993)) (node (node (lf 10805813393) (lf 954857684640268332) (lf 10805813393) (lf 10805813393)) (node (lf 125358017388738) (lf 7231871351402665394188) (lf 125358017388738) (lf 125358017388738)) (lf 131407143297191) (lf 774704900767711239))) (node (node (node (lf 42334217805837) (lf 128650914381835) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 918836586618650682) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 127557845565462) (lf 14027448519) (lf 14027448519)) (lf 3350935)) (node (node (lf 12013723795) (lf 119853210615832) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 1035947769116541018) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540282755446358086) (lf 972886382303821862) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3473717)) (node (node (lf 1286173) (lf 8633850937998068514856) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1044939576281907208) (lf 4094074925) (lf 4094074925)) (node (lf 7181475939) (lf 999917877686157380) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 1351717) (lf 981879283209945132) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 999917873928060940) (lf 127008023109831) (lf 127008023109831)) (lf 61030076604459) (lf 92368037412904)))) (node (node (node (node (lf 548875) (lf 1026919677798285319) (lf 548875) (lf 548875)) (node (lf 1026919682631049378) (lf 1026919677798449204) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129206509478091) (lf 7453376399873705295892) (lf 129206509478091) (lf 129206509478091)) (lf 7449960551)) (node (node (lf 647215) (lf 92367030124568) (lf 647215) (lf 647215)) (node (lf 33538393350187) (lf 1035947767908483144) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223433) (lf 127557845598234) (lf 6510223433) (lf 6510223433)) (lf 3178773)) (node (node (lf 98966516703378) (lf 774704902646890524) (lf 98966516703378) (lf 98966516703378)) (node (lf 3557072917) (lf 1044912088490803208) (lf 3557072917) (lf 3557072917)) (node (lf 14564376788) (lf 8191264189316566958122) (lf 14564376788) (lf 14564376788)) (lf 3457353)) (node (node (lf 2214846487) (lf 7822338313941447966760) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 1071984268622544976) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 128651921014856) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 8634031088580233429044) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 8191075027137100775446) (lf 44535388872717) (lf 44535388872717)) (lf 679987)) (node (node (lf 3288473613) (lf 1035926877187244056) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 963882476886474828) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 7453232293481722200100) (lf 14430150867) (lf 14430150867)) (lf 3211553)) (node (node (lf 2214797335) (lf 7527109337371195686940) (lf 2214797335) (lf 2214797335)) (node (lf 991285) (lf 5903651732698609958920) (lf 991285) (lf 991285)) (node (lf 122060489179290) (lf 8781560002974881234992) (lf 122060489179290) (lf 122060489179290)) (lf 3408215)) (node (node (lf 12819095703) (lf 6862999537914772619308) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 7231799293808627335180) (lf 55530236715075) (lf 55530236715075)) (lf 128108608643239) (lf 92368036757528))) (node (node (node (lf 79791760605869319544422404) (lf 126450683084811) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 8634112153373526245428) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 7674728322658879438870) (lf 1695823) (lf 1695823)) (lf 25502318652)) (node (node (lf 14027202705) (lf 8053653528) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1026937271326900308) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 7674638259462424887334) (lf 119311307530437) (lf 119311307530437)) (lf 3244331)) (node (node (lf 102815008792731) (lf 8634031075386093895708) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 8781397851398063046664) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177982622) (lf 8781560010671462629438) (lf 122610177982622) (lf 122610177982622)) (lf 3539297)) (node (node (lf 2885984291) (lf 1053936877918814252) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 972870987395973132) (lf 1630279) (lf 1630279)) (lf 8781695141208057757862) (lf 837755296490422283))) (node (node (node (lf 112710479126669) (lf 837755296490422296) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 963882476215304264) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 972865490777276442) (lf 14966972619) (lf 14966972619)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 119854821228568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 128650914381920) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 1044946175365038118) (lf 135804653084887) (lf 135804653084887)) (lf 3391803)) (node (node (lf 18143888187405) (lf 7527082322370501181480) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1044942874816839688) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 7674755370644922777670) (lf 6913024067) (lf 6913024067)) (lf 3408241)) (node (node (lf 55528894275589) (lf 94566053838892) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575865442438) (lf 7453160227091591118868) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1630361895557480490) (lf 918828887084204043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107179572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7822338320538517733428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 8191264177221939052564) (lf 120410416439491) (lf 120410416439491)) (lf 131407344877742)) (node (node (lf 1433745) (lf 954857684640038936) (lf 1433745) (lf 1433745)) (node (lf 33538124898317) (lf 126450683084872) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912791199888) (lf 7453277327278972731424) (lf 114912791199888) (lf 114912791199888)) (lf 3211543)) (node (node (lf 116560313417877) (lf 8412490002516081475612) (lf 116560313417877) (lf 116560313417877)) (node (lf 12148162708) (lf 7453151213295266594824) (lf 12148162708) (lf 12148162708)) (node (lf 1777876) (lf 1044949474168406058) (lf 1777876) (lf 1777876)) (lf 3342667)) (node (node (lf 4228112411) (lf 8633995053186144632872) (lf 4228112411) (lf 4228112411)) (node (lf 97322144410151951708749891) (lf 6124985642184786214924) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 128108474179749) (lf 3416479))) (node (node (node (lf 73735) (lf 112159246712908) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 8412679166894570913844) (lf 2751782921) (lf 2751782921)) (node (lf 1495237412451287052) (lf 7674593214670058078230) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603)) (node (node (lf 3288604689) (lf 954865381221548056) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 112158239883340) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 7453277329477995986980) (lf 14698602707) (lf 14698602707)) (lf 3195173)) (node (node (lf 1677893641) (lf 8633913981795782049820) (lf 1677893641) (lf 1677893641)) (node (lf 8120606761) (lf 7674566185375712411656) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 127557845778480) (lf 53332690034775) (lf 53332690034775)) (lf 3391835)) (node (node (lf 53328528793629) (lf 8043591158634331406380) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 1044917586317459468) (lf 55531042054213) (lf 55531042054213)) (lf 135805324288199) (lf 9060286488))) (node (node (node (lf 92368641532038) (lf 8053850123) (lf 92368641532038) (lf 92368641532038)) (node (lf 1044931881915957412) (lf 954865381221662778) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 972886381230080022) (lf 7449747535) (lf 7449747535)) (lf 25636356158)) (node (node (lf 1812111379) (lf 1026937269984591896) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 981902374564741206) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708308) (lf 7674701309857208188966) (lf 118761551708308) (lf 118761551708308)) (lf 3457325)) (node (node (lf 120409073885339) (lf 85769960816668) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 7453277314084833198088) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332689952801) (lf 1044943978355015748) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 12013838499) (lf 918828890037256236) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 7453340366678639755276) (lf 56630151012419) (lf 56630151012419)) (lf 128108608659625) (lf 1053928081825431559))) (node (node (node (lf 112160656195725) (lf 1026906483658555416) (lf 112160656195725) (lf 112160656195725)) (node (lf 129205167038635) (lf 1053954470104891464) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 7453277323980437848090) (lf 16040845519) (lf 16040845519)) (lf 3326217)) (node (node (lf 29139004497941) (lf 1053967664244621336) (lf 29139004497941) (lf 29139004497941)) (node (lf 434227) (lf 118756383563784) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 127557845696550) (lf 122609976631495) (lf 122609976631495)) (lf 3277117)) (node (node (lf 10478020865789331144716) (lf 8633886966795087544360) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516143) (lf 7674755336560062316552) (lf 516143) (lf 516143)) (node (lf 15772459235) (lf 972891882009526342) (lf 15772459235) (lf 15772459235)) (lf 3506545)) (node (node (lf 99517145063587) (lf 1053936878858616876) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535120453641) (lf 7453178241490100633620) (lf 44535120453641) (lf 44535120453641)) (lf 130857656139978) (lf 1026915279751708683)))) (node (node (node (node (lf 1335443) (lf 1053944574500093963) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 8412634130898297126964) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053955576194228418) (lf 999917874464931860) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7449747505)) (node (node (lf 1695879) (lf 94566053412888) (lf 1695879) (lf 1695879)) (node (lf 33538124849165) (lf 125352379449416) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027423888) (lf 7453376406470775062560) (lf 14027423888) (lf 14027423888)) (lf 3195163)) (node (node (lf 86871553228934) (lf 810733699665920028) (lf 86871553228934) (lf 86871553228934)) (node (lf 417831) (lf 5903633718300100444168) (lf 417831) (lf 417831)) (node (lf 1558297154224275530) (lf 972881984928333872) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490125)) (node (node (lf 6375858207) (lf 963862687287787560) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 7231790286609372577804) (lf 15235326147) (lf 15235326147)) (lf 125909249589412) (lf 3539325))) (node (node (node (lf 1122439) (lf 1053958868151468043) (lf 1122439) (lf 1122439)) (node (lf 3288670217) (lf 8412697181293080428596) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 7453250300183650320406) (lf 112713566560397) (lf 112713566560397)) (lf 135255098540210)) (node (node (lf 10805715085) (lf 112155286896664) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1053954471044661324) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7453376408669798318116) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 50031738724379) (lf 85768350007324) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1044925282630533128) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 7453367415764194721854) (lf 6510338127) (lf 6510338127)) (lf 3318163)) (node (node (lf 10625473221738958618640) (lf 837764093523214380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311491) (lf 7453205258689818394636) (lf 125907840311491) (lf 125907840311491)) (lf 131407143526567) (lf 126452897726488))) (node (node (node (lf 352267) (lf 126452897874022) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1026922976333332538) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1044946174291296278) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 10403094675) (lf 117654187327512) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1035947767908532314) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7453367402570055188518) (lf 1761367) (lf 1761367)) (lf 3244337)) (node (node (lf 981871590655615122) (lf 6862963506918730334248) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855786745484361882) (lf 7231979435594699227144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 8781560013969997512772) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457383)) (node (node (lf 15235080355) (lf 8486457131592242069548) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 972888579582279692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15638249640) (lf 810740295393411083))) (node (node (node (lf 139275) (lf 92363808899096) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 1026937269984591944) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750412365) (lf 7674755346455666966554) (lf 53331750412365) (lf 53331750412365)) (lf 3260685)) (node (node (lf 46732801187861) (lf 6346436651858344083484) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 909831586185822270) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 972874287944171562) (lf 135804116066455) (lf 135804116066455)) (lf 3178821)) (node (node (lf 88521223348365) (lf 8412553059507934543912) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844126878) (lf 8781559980984648679432) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007363) (lf 1071975471858434118) (lf 15504007363) (lf 15504007363)) (lf 3473779)) (node (node (lf 125906229436579) (lf 8043618184630142189620) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 972865490374623252) (lf 1663051) (lf 1663051)) (lf 1071985919098699946) (lf 94566053412875))))) (node (node (node (node (node (lf 286725) (lf 954862082686615563) (lf 286725) (lf 286725)) (node (lf 810742502202319010) (lf 954862082686779444) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291233317385788735498) (lf 7453340371076686266388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449927759)) (node (node (lf 385031) (lf 92365419511832) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 117655797940296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750395977) (lf 972891879056736282) (lf 53331750395977) (lf 53331750395977)) (lf 3260687)) (node (node (lf 117108525670547) (lf 8412471988117571960860) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 7453115184498247565320) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1044943976610185258) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293511)) (node (node (lf 87971467526284) (lf 1026913080728682536) (lf 87971467526284) (lf 87971467526284)) (node (lf 12752126112) (lf 127557845450760) (lf 12752126112) (lf 12752126112)) (node (lf 1876069) (lf 999917878491463760) (lf 1876069) (lf 1876069)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 119855827861576) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 954862083492184116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 7453205264187376533526) (lf 44535388921925) (lf 44535388921925)) (lf 958547)) (node (node (lf 1187857) (lf 981883680853491736) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 8486457149184428113996) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1044949473497317408) (lf 6107619411) (lf 6107619411)) (lf 3490077)) (node (node (lf 13745439023113) (lf 8412526031313100505116) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228177943) (lf 7674521149379438624776) (lf 4228177943) (lf 4228177943)) (node (lf 122610245001371) (lf 7674755358550294872112) (lf 122610245001371) (lf 122610245001371)) (lf 3473749)) (node (node (lf 10671579287) (lf 92367030583336) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8191020978444014092300) (lf 15235375299) (lf 15235375299)) (lf 1612349146651181094) (lf 3473791))) (node (node (node (lf 79790579942186610048679940) (lf 1053962166686400523) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 1053941275965521972) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362968260748) (lf 1044939577221431318) (lf 114362968260748) (lf 114362968260748)) (lf 16577781975)) (node (node (lf 14026940553) (lf 125351037042712) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1053958868151566420) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685304852) (lf 7453250308979743342630) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326247)) (node (node (lf 85232590957989897477251082) (lf 8633995046589074866204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11584834534455804051482) (lf 7674593206973476683784) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245099679) (lf 972888582937722942) (lf 122610245099679) (lf 122610245099679)) (lf 3473761)) (node (node (lf 88521290514576) (lf 981879282807144492) (lf 88521290514576) (lf 88521290514576)) (node (lf 125358554259650) (lf 7453232280287582666764) (lf 125358554259650) (lf 125358554259650)) (lf 135805189808295) (lf 774704900767711243))) (node (node (node (lf 80999653353768227677749252) (lf 756690501989793816) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1026922976333529146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1071975468637208598) (lf 14966989007) (lf 14966989007)) (lf 3482023)) (node (node (lf 14161207443) (lf 1026940568519524376) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 1053962167626055770) (lf 11879702701) (lf 11879702701)) (node (lf 1540282755446358038) (lf 1044943976341749798) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3522869)) (node (node (lf 18143888236565) (lf 774711502937882664) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 7453367386077380771848) (lf 4094074909) (lf 4094074909)) (node (lf 6778806339) (lf 127557845942340) (lf 6778806339) (lf 6778806339)) (lf 3506539)) (node (node (lf 29140078370853) (lf 8634058105779951190060) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 127557845483532) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630363545429098570) (lf 810742494416699399)))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 286739) (lf 286739)) (node (lf 1026919682631073957) (lf 1035926877187407924) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410282221763) (lf 1044943975133790228) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994831)) (node (node (lf 81605370723245044590002182) (lf 810742494416699416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1053962166686400584) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416017) (lf 7453223284083444187168) (lf 5436416017) (lf 5436416017)) (lf 3195157)) (node (node (lf 116558702747794) (lf 7527046286976412385308) (lf 116558702747794) (lf 116558702747794)) (node (lf 93091568025196665124454420) (lf 5534689829625983565832) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564376788) (lf 8781559999676346351658) (lf 14564376788) (lf 14564376788)) (lf 3162443)) (node (node (lf 4228128799) (lf 8043699242826365239336) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245796859940) (lf 127558248759390) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 9060679752) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 954862085102796852) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 1044923084546768918) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1666395640378834994)) (node (node (lf 2214731785) (lf 1053941275965161496) (lf 2214731785) (lf 2214731785)) (node (lf 95119165653132) (lf 981896875395989580) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 1044926384021225508) (lf 14698586323) (lf 14698586323)) (lf 3244321)) (node (node (lf 1677910025) (lf 7822257242551085383708) (lf 1677910025) (lf 1677910025)) (node (lf 335897) (lf 7453178234893030866952) (lf 335897) (lf 335897)) (node (lf 120410617757850) (lf 972891880533131312) (lf 120410617757850) (lf 120410617757850)) (lf 3424599)) (node (node (lf 14966579351) (lf 810742495758942252) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128323) (lf 7453160222693544607756) (lf 46734412128323) (lf 46734412128323)) (lf 135805726957799) (lf 94567060045848))) (node (node (node (lf 79791760605869320014209030) (lf 128649974775819) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 1035926878395613236) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 1044942875756363798) (lf 5436465227) (lf 5436465227)) (lf 7449862207)) (node (node (lf 7674638256168252833928) (lf 112156629106712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1035944470581657684) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 972874287675736102) (lf 117112149942421) (lf 117112149942421)) (lf 3260715)) (node (node (lf 120407194837147) (lf 954848890963263516) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 7453250292487068925960) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610177917086) (lf 1044949475510583358) (lf 122610177917086) (lf 122610177917086)) (lf 3375461)) (node (node (lf 2886000675) (lf 94566053642284) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 7453277316283856453644) (lf 56629748359235) (lf 56629748359235)) (lf 9076843046387410583718) (lf 918820090991050759))) (node (node (node (lf 112711552868493) (lf 85766739034136) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 981896874993221704) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 7453223280784909303834) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 1220629) (lf 125351037239320) (lf 1220629) (lf 1220629)) (node (lf 11879653521) (lf 1053967665184194660) (lf 11879653521) (lf 11879653521)) (node (lf 122610110881943) (lf 972891879862042662) (lf 122610110881943) (lf 122610110881943)) (lf 3473723)) (node (node (lf 33537319477269) (lf 7822230227550390878248) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341791) (lf 7453376393276635529224) (lf 4228341791) (lf 4228341791)) (node (lf 7181459523) (lf 972888583474593862) (lf 7181459523) (lf 7181459523)) (lf 3441009)) (node (node (lf 88253503491431971867082756) (lf 8634103141776224976940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 7674521155976508391444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411962027) (lf 954857684640038923)))) (node (node (node (node (lf 1204359) (lf 98964099989515) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 7896125296833490157620) (lf 96218610196643) (lf 96218610196643)) (node (lf 129207314800843) (lf 8781559987581718446100) (lf 129207314800843) (lf 129207314800843)) (lf 1076488969238724782)) (node (node (lf 1695889) (lf 981879282806915096) (lf 1695889) (lf 1695889)) (node (lf 33538393350181) (lf 128649974775880) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912791199888) (lf 7453340377673756033056) (lf 114912791199888) (lf 114912791199888)) (lf 3227927)) (node (node (lf 5838675991) (lf 8633850931400998748188) (lf 5838675991) (lf 5838675991)) (node (lf 99517749035156) (lf 7674512142180183867400) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 999917875941326890) (lf 1794139) (lf 1794139)) (lf 3375437)) (node (node (lf 6375596059) (lf 954855486422417448) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 6272559594774731063308) (lf 13356277955) (lf 13356277955)) (lf 127558718603460) (lf 3441021))) (node (node (node (lf 188423) (lf 112158239719435) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 8634040095779488186420) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920055308) (lf 972868789043773462) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1859795)) (node (node (lf 5436088337) (lf 1026922976333217816) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 8486529206778466173004) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 972874287541518372) (lf 14430134467) (lf 14430134467)) (lf 3227941)) (node (node (lf 2214797321) (lf 837755300651417628) (lf 2214797321) (lf 2214797321)) (node (lf 8120606745) (lf 972865489569316872) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034767) (lf 1071975470382039088) (lf 53332690034767) (lf 53332690034767)) (lf 3440987)) (node (node (lf 18143888220177) (lf 810742497369554988) (lf 18143888220177) (lf 18143888220177)) (node (lf 55531042086981) (lf 7453178237092054122508) (lf 55531042086981) (lf 55531042086981)) (lf 135805324288167) (lf 117656804573208))) (node (node (node (lf 11275411590) (lf 1035953265466703883) (lf 11275411590) (lf 11275411590)) (node (lf 1044928033423917192) (lf 963872580610621498) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 1044943975268007958) (lf 5302214727) (lf 5302214727)) (lf 210014103650366)) (node (node (lf 1812127763) (lf 1053958868151468056) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 117655798022230) (lf 16040452263) (lf 16040452263)) (node (lf 972894631594852500) (lf 972881984257245222) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522861)) (node (node (lf 120409073901723) (lf 8634103132980131954716) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454618) (lf 7674638242969750470664) (lf 104466155454618) (lf 104466155454618)) (node (lf 193520556818512) (lf 7674755369545411149892) (lf 193520556818512) (lf 193520556818512)) (lf 3506533)) (node (node (lf 15235063971) (lf 7896161321232462676012) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 7453367388276404027404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15638249700) (lf 1053928081825431563))) (node (node (node (lf 112161729937549) (lf 85769960259608) (lf 112161729937549) (lf 112161729937549)) (node (lf 102816082649251) (lf 112158239719496) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 7453340374375221149722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178765)) (node (node (lf 46731190542357) (lf 125352379449368) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 666609718516678668) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 1044957170481479718) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 88521223397525) (lf 810740299956912168) (lf 88521223397525) (lf 88521223397525)) (node (lf 516127) (lf 972888579313844232) (lf 516127) (lf 516127)) (node (lf 15369789635) (lf 1044949476047454278) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 125905424130211) (lf 837768491569725492) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120437257) (lf 972862191839690772) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139946) (lf 1035922479140667403)))) (node (node (node (node (lf 1597587) (lf 102262634921995) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 8486421107193269551156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1053962173398221003) (lf 127557845549076) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 24696963152)) (node (node (lf 1433759) (lf 837768490630152216) (lf 1433759) (lf 1433759)) (node (lf 11068316684945203691532) (lf 1053968763756265544) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1044943975939096608) (lf 1728595) (lf 1728595)) (lf 3244315)) (node (node (lf 963857191810515078) (lf 7527082315773431414812) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417815) (lf 7010438362724686807048) (lf 417815) (lf 417815)) (node (lf 1558297154224275482) (lf 7453367408067613327408) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244369)) (node (node (lf 10805829787) (lf 981877084186689576) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 7305577262904345001996) (lf 13624729795) (lf 13624729795)) (lf 127558718357668) (lf 3359103))) (node (node (node (lf 1237127) (lf 116556286296075) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 8486484157588052852788) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 7453277321781414592534) (lf 114912724033677) (lf 114912724033677)) (lf 991349)) (node (node (lf 11879456909) (lf 116553870278680) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 963886876543598676) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 972886382169604132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211559)) (node (node (lf 32437673615379) (lf 1026906483658915868) (lf 32437673615379) (lf 32437673615379)) (node (lf 33539064422427) (lf 7010510420318724866056) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338079) (lf 7674728344649111994430) (lf 6510338079) (lf 6510338079)) (lf 3342687)) (node (node (lf 87046200935750735069642768) (lf 7822257251347178405932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 972865489837752332) (lf 125908377182403) (lf 125908377182403)) (lf 127008828350631) (lf 126450682494987))) (node (node (node (lf 614411) (lf 126451891093515) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 1053944574500208698) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 972891878788300822) (lf 7449731143) (lf 7449731143)) (lf 3227907)) (node (node (lf 12013707411) (lf 1026938369496236056) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 1053962166686449754) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470535) (lf 7674728331454972461094) (lf 52232641470535) (lf 52232641470535)) (lf 3309873)) (node (node (lf 981886983952629915) (lf 774711499716657192) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124085) (lf 7305766411889671651336) (lf 4094124085) (lf 4094124085)) (node (lf 193520556703776) (lf 972891881875308612) (lf 193520556703776) (lf 193520556703776)) (lf 3359083)) (node (node (lf 12013887651) (lf 8634031084182186917932) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 8781559983183671934988) (lf 118211393151171) (lf 118211393151171)) (lf 15638233256) (lf 92368037019688))) (node (node (node (lf 253969) (lf 918826688060915736) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 1053958868151468104) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465229) (lf 972888580521803802) (lf 5436465229) (lf 5436465229)) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 6641584557038233780252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 5460866824533992112136) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7453340383171314171946) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162439)) (node (node (lf 720662262378037388) (lf 8633913988392851816488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819243169) (lf 972891877848776712) (lf 12819243169) (lf 12819243169)) (node (lf 15504007331) (lf 1071984267951456326) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 99517413531813) (lf 837768493180338228) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979623499) (lf 1044923084412551188) (lf 58829979623499) (lf 58829979623499)) (lf 1957999) (lf 837768490630152203))))) (node (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 1026915284316102818) (lf 981883680853655604) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 113813212455107) (lf 7453367392674450538516) (lf 113813212455107) (lf 113813212455107)) (lf 909391)) (node (node (lf 385055) (lf 1035920280117379096) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 119853210615880) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 1044949473094664218) (lf 5436448841) (lf 5436448841)) (lf 3293455)) (node (node (lf 117110136283283) (lf 8633832917002489233436) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 7674476113383164837896) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 7674755355251759988778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342663)) (node (node (lf 1302559) (lf 1053934678895558696) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1071975467697684488) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105732) (lf 127557846040656) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 125353386082376) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 8412670159695316156468) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 7674566193072293806102) (lf 44535388921869) (lf 44535388921869)) (lf 811091)) (node (node (lf 1140957193) (lf 98962489376792) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8634031101774372962380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 999917875270238240) (lf 6107586627) (lf 6107586627)) (lf 3522845)) (node (node (lf 1677910037) (lf 810733702887145500) (lf 1677910037) (lf 1677910037)) (node (lf 434217) (lf 972859992011096072) (lf 434217) (lf 434217)) (node (lf 122060489244874) (lf 8191264192615101841456) (lf 122060489244874) (lf 122060489244874)) (lf 3490133)) (node (node (lf 12819095707) (lf 1026913082071089192) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1044916486805815308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407277777123) (lf 3506559))) (node (node (node (lf 79791760533807327459983364) (lf 119855828107354) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 98964100350004) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713499443340) (lf 7305793441184017317910) (lf 112713499443340) (lf 112713499443340)) (lf 16577773782)) (node (node (lf 11879587985) (lf 126450682888216) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 116556286394452) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 1044928583178731558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162411)) (node (node (lf 85232590957989897410068490) (lf 918820093944234012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584825526706189451290) (lf 972868788104249352) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610177982670) (lf 8191264200311683235902) (lf 122610177982670) (lf 122610177982670)) (lf 3490145)) (node (node (lf 1335331) (lf 94564443029548) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 7674593209172499939340) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9076870068535266394310) (lf 810733698323546123))) (node (node (node (lf 81000833945388945089052676) (lf 774704900767711256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 102262635233338) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1071984264730230806) (lf 16040730831) (lf 16040730831)) (lf 3514795)) (node (node (lf 12013756563) (lf 1035947767908483096) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 125352379449440) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 7674755353052736733222) (lf 119311441748167) (lf 119311441748167)) (lf 3277113)) (node (node (lf 18143888236557) (lf 6862999535715749363752) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 7674728314962298044424) (lf 4094009373) (lf 4094009373)) (node (lf 6778806307) (lf 1071975471724216388) (lf 6778806307) (lf 6778806307)) (lf 3285391)) (node (node (lf 55528894308389) (lf 981879284820557868) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 5903633724897170210836) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1630363545429098538) (lf 810742494416699403)))) (node (node (node (node (lf 548883) (lf 1035926877187244043) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 1053941275965325364) (lf 6912548903) (lf 6912548903)) (node (lf 129206375243971) (lf 7674755343157132083220) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994799)) (node (node (lf 1187975) (lf 837764092583575576) (lf 1187975) (lf 1187975)) (node (lf 33538124898341) (lf 119854821228616) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553310987325458780586000) (lf 7453232291282698944544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227925)) (node (node (lf 116560313360530) (lf 7822194192156302082076) (lf 116560313360530) (lf 116560313360530)) (node (lf 99517816152213) (lf 5682263782215928414216) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564376788) (lf 972891880130478122) (lf 14564376788) (lf 14564376788)) (lf 3195211)) (node (node (lf 6375612447) (lf 918826689403387944) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 5903624713299868942348) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 1071978771601277022) (lf 128108474425541) (lf 128108474425541)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 1035940071326973963) (lf 4630618117) (lf 4630618117)) (node (lf 3288670247) (lf 8043744285419708792884) (lf 3288670247) (lf 3288670247)) (node (lf 12248998395249496195084) (lf 7453223278585886048278) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023651)) (node (node (lf 3288473609) (lf 98964099989528) (lf 3288473609) (lf 3288473609)) (node (lf 96768634421388) (lf 8486484170782192386124) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 7453250307880231714852) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 18143619751945) (lf 837755299040804892) (lf 18143619751945) (lf 18143619751945)) (node (lf 991273) (lf 972862191034384392) (lf 991273) (lf 991273)) (node (lf 999919527894007962) (lf 1044949474571059248) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490135)) (node (node (lf 14966841503) (lf 7527082324569524437036) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 7674521151578461880332) (lf 46734412161093) (lf 46734412161093)) (lf 131407277777095) (lf 98959536357383))) (node (node (node (lf 92368641532038) (lf 8053850119) (lf 92368641532038) (lf 92368641532038)) (node (lf 128104984289417) (lf 1053941276905127988) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 7453376400973216923670) (lf 5436465223) (lf 5436465223)) (lf 25636487262)) (node (node (lf 1204243) (lf 112158239719448) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1053958869091172436) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1044931881713664038) (lf 119311307415701) (lf 119311307415701)) (lf 3309867)) (node (node (lf 102814874558611) (lf 8486484144393913319452) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 972870987127537672) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 127557845893182) (lf 122609909481630) (lf 122609909481630)) (lf 3391845)) (node (node (lf 11208532131) (lf 918828888426643500) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 7674638245168773726220) (lf 56630151028807) (lf 56630151028807)) (lf 9076870068535266164902) (lf 918820090991050763))) (node (node (node (lf 112711552966797) (lf 954848888546885656) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 112156629106760) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7453232287984164061210) (lf 14966972615) (lf 14966972615)) (lf 3260681)) (node (node (lf 29139004465171) (lf 128649974775832) (lf 29139004465171) (lf 29139004465171)) (node (lf 797232803100295312) (lf 1053968764695822438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 1044949473899970598) (lf 135804250415303) (lf 135804250415303)) (lf 3506491)) (node (node (lf 10477894764999764770828) (lf 810740298346299432) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 972886380290555912) (lf 516155) (lf 516155)) (node (lf 7181459491) (lf 8191264204709729747014) (lf 7181459491) (lf 7181459491)) (lf 3457393)) (node (node (lf 88255274414894044227608610) (lf 1026915281094344748) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453701) (lf 972859992816402452) (lf 44535120453701) (lf 44535120453701)) (lf 131407411765419) (lf 981879282806915083)))) (node (node (node (node (lf 1335431) (lf 918836583665713163) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 8043699249423435006004) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314768067) (lf 972891878654083092) (lf 129207314768067) (lf 129207314768067)) (lf 131407344681134)) (node (node (lf 1302663) (lf 1026915279751708696) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 8053850184) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 7453367399271520305184) (lf 114912791199888) (lf 114912791199888)) (lf 3277079)) (node (node (lf 47830836371475) (lf 774704905868115996) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148048020) (lf 972858892499451912) (lf 12148048020) (lf 12148048020)) (node (lf 52232909840411) (lf 127557845729322) (lf 52232909840411) (lf 52232909840411)) (lf 3391821)) (node (node (lf 4228112407) (lf 8412670153098246389800) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 6493920523659648335884) (lf 13624713411) (lf 13624713411)) (lf 127558718603428) (lf 3473789))) (node (node (node (lf 319495) (lf 1035944469373550603) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 963869284357554228) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 8191102048734865047574) (lf 114912724082885) (lf 114912724082885)) (lf 1859763)) (node (node (lf 5436219409) (lf 1053944574500093976) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 1026932873280389196) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 7453340379872779288612) (lf 14430134419) (lf 14430134419)) (lf 3260709)) (node (node (lf 1269787) (lf 954848888547246108) (lf 1269787) (lf 1269787)) (node (lf 8120508441) (lf 1044923083607244808) (lf 8120508441) (lf 8120508441)) (node (lf 6510338139) (lf 1071984266475061296) (lf 6510338139) (lf 6510338139)) (lf 3490139)) (node (node (lf 53328528777241) (lf 8412526040109193527340) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 972862191302819852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608413863) (lf 9060483096))) (node (node (node (lf 106507) (lf 125352379449355) (lf 106507) (lf 106507)) (node (lf 1044931881915957384) (lf 981886979388538938) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 7674755344256643710998) (lf 6375989323) (lf 6375989323)) (lf 3162371)) (node (node (lf 5570256915) (lf 116556286296088) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 1026938370838528086) (lf 16040583343) (lf 16040583343)) (node (lf 117112082825364) (lf 1044939578295173158) (lf 117112082825364) (lf 117112082825364)) (lf 3178801)) (node (node (lf 120409073868947) (lf 1053928082765594652) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 972874285662470152) (lf 104466155389082) (lf 104466155389082)) (node (lf 193520556818464) (lf 972888583340376132) (lf 193520556818464) (lf 193520556818464)) (lf 3359079)) (node (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 7453376395475658784780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108541542568) (lf 85769960259595))) (node (node (node (lf 918828892453732493) (lf 810740295393411096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361715875) (lf 981901273039798344) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 7453367395972985421850) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 46732801155093) (lf 126451891093528) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 909820591069544490) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 1071984265803972646) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 88521223397517) (lf 837761894499958824) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325103) (lf 8191264170624869285896) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 999917877820375110) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 99517413499043) (lf 7527109350565335220276) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477224663142154308) (lf 7453205263087864905748) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 130857655943338) (lf 1053936879865249836)))) (node (node (node (node (lf 1597603) (lf 112159246352456) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 8633995059783214399540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173263995074) (lf 1071975468502990868) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 24696963120)) (node (node (lf 1695903) (lf 98960878764056) (lf 1695903) (lf 1695903)) (node (lf 11068316686594672459788) (lf 126451891093576) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839167571) (lf 7674755349754201849888) (lf 5839167571) (lf 5839167571)) (lf 3277083)) (node (node (lf 117657878806662) (lf 7822230220953321111580) (lf 117657878806662) (lf 117657878806662)) (node (lf 516135) (lf 7231799291609604079624) (lf 516135) (lf 516135)) (node (lf 1558297154224209946) (lf 972885283463266352) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375445)) (node (node (lf 10805829783) (lf 8634058103580927934504) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 7453151215494289850380) (lf 14161600707) (lf 14161600707)) (lf 1892455) (lf 3383707))) (node (node (node (lf 1368199) (lf 1035945568885194763) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 8634058110177997701172) (lf 92919941079177) (lf 92919941079177)) (node (lf 114362968260804) (lf 8781442895090918227990) (lf 114362968260804) (lf 114362968260804)) (lf 958565)) (node (node (lf 14026940557) (lf 117653516124184) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8634058127770183745620) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 972891879727824932) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 50031738740763) (lf 1053928081825792028) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 7231871349203642138632) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 7453376422963449479230) (lf 6376087639) (lf 6376087639)) (lf 3375457)) (node (node (lf 10625756950164884619280) (lf 8633913990591875072044) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 7453223273088327909388) (lf 125908377247941) (lf 125908377247941)) (lf 135805726941383) (lf 8053260295))) (node (node (node (lf 1155085) (lf 128650914381831) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 102262635036730) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1044949472826228758) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 14161191059) (lf 1053959967663112216) (lf 14161191059) (lf 14161191059)) (node (lf 3288702993) (lf 119854821277786) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 7453376409769309945894) (lf 47834326425623) (lf 47834326425623)) (lf 3375413)) (node (node (lf 981886983818403986) (lf 7822194198753371848744) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124077) (lf 7453340364479616499720) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 8191291225207982391364) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 15235113123) (lf 954857687056285740) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 972891878117212172) (lf 127007486173379) (lf 127007486173379)) (lf 1925227) (lf 954855489039663144))) (node (node (node (lf 385041) (lf 954855485616750616) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 116556286296136) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 53331750412361) (lf 8191264180520473935898) (lf 53331750412361) (lf 53331750412361)) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 6862945485923151052828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 5682227753418909384712) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 7453367404769078444074) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211591)) (node (node (lf 87971467575444) (lf 918826688061177896) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564849) (lf 1044949471886704648) (lf 1564849) (lf 1564849)) (node (lf 15772442819) (lf 1044949476315889738) (lf 15772442819) (lf 15772442819)) (lf 3375481)) (node (node (lf 125905692598437) (lf 8412553066105004310580) (lf 125905692598437) (lf 125905692598437)) (node (lf 99739700883462732043010058) (lf 7453232284685629177876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960551) (lf 98960878764043))))))
set_option maxRecDepth 524288 in
private def p28925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc17146c78d8e0992769c05b03260cfc78181409d77016c35786ab0ece1e34366869b1da539ae73586c89d4b3a941334deb807a37aa739c05b01721ab436581bb04ca058c783447f815e013473982650d921e3434086ab011a06f4225847f0932350a739c0af008a00a469d804d050e01d421e8d431c960fcc6a38d3f1a8a010423784e91d750fb601b8ebb07da19a42cf878b1ce53aee02280291d7634ea725ceed0aa6392a783c28700e13c1602083ec9e071a7c1344f018a9a153c754c4b30a591a7e754869e9dff032424a4efd98623bf277cc22f1df13bf66688efb8646310277cc23316a530c618f832118611c4e37a87129def109c4a246998f161a6277ac0db00413bce0cf80a29de3073c10345198a321dd2777c29701561b5a776c0b708a20232342c68501193bae0658ee988c6028a773c0cb1dcb11940514051807a0142771c033011a00cc33f878b0cd20114113821c9dc31bf43344661806601743308eca9dbf0a1c1714ec5871a3b1276ec0cb1db13b6e37f870f8f1a1c3a76cc2c501453b5e1198e678066023433f878b0cd201240028e3e8e03023473381188d07023433f86830f161df43348701008e001c1ea4ed5807e0b1c0514ed384d200340a04ed18bc21dd2767ce7f0d953b2e2268033071a3b2a766c0331d970fcc1eb4ec9811a1a0c73f80488d131a240464ec7806604a408c4ec58bc6101238ece7f0e393b0e14482e29d8319fc0464e3f9c7e084a3bbc7930eee18b275fc033045a009c0224ebd9cfe1b6a75dc39507c93ae62a9808d1c97392c0df46958d2a1a72729c013011a394c32d4eb7807a06b4276811c9d6b074415547078dea1c1a759c1d104093ac6340808c9cab0cfc0468e5502813a0674081ba9d5f39fc33c4263867e098a756c4a50a66147271ac03f1c693aae02d82628dd71e4c3754ea98ece1b32753c2651d4b0194751c6cf0e7619f2750c53709353a7e05e82a500e13a76163821c9d37192c3c087930f21199e33387269c6b0b1c71a4e99854a061274bc7a10e671e4c39947838f0a1e0a343c687011937d639787490f4d1c863c987208d8f1b1c6fa82e29d2b14e43294e93834e0dea748c0b91ba13a3e17b836f0689398e05d8e628f3b1e7c3ce86529d1b119c0514e8b88e61532744c0b900e13a1e04880709d0b1e2c3634e838bba172235fc77d0d7d3a063568e7f8efa19b273dc037046239ea374c79f0dd139f604f837a9cf700940224daf8f1a19da3bac62d0c9636bc3ba4e798ca639c63258daf0f3939966cf874c9c8f18b4723874c8d87016c01b81cd1ce2099435e86bb8f1a1b22331c0371ce11986383808d0cc61a2232cc6bb0d86196433086690e0a399273bc6830119399673280489ceb1df43804e738d7639c60e682129cdf0e3427083da9cdb019417186771cd71e3436c4e6988c2028a34ac77d0d29399e34a877d0d051b7633086dc9ccb001c1eb4e6382f601c2348c78b0d21398601a8027015a04a471ec045011a38f43344e5f8ece1a7a72ec78b0d75396e01d804e9cb31e3434d46fd8f161bf272bc08d1cab1a6c729c78d0d01394602d82b31c9f02cc0dd8e4d811a392e71e86a89c93036408d468d8f1a1a32723c79f0ee9391605986d69c8719843614e418f421d7e3c9875e9c7f1b0c04686610d0d1b5e171808d0dae38f63c5867e9c77024471cc09306f538de01f82d31c6b073c10e4055807601523b7c7a50c3e1996332876e9c671944718cda10c9138be23b843e9c5b0804188449b8916126a715c1d903b618ea333c6670f1138a60db85569c4f01ac2244d898c023622712cddd0041388e2ab8641093e1d0c39184c49bbf0be41894d7b8aaa1c843c987408dc3192c6ef86e087a30f446bd47798ef218b2391c7850e45388638f87318f3e1cc270fc7310f3e1dfa70ec71f0e531e7c3944e1b86aa0d5c17f827e9c331e143704e17838601ac0c04e15822a1392709c2cf04f93846166827e9c1f0efc21f4e0d882210fa705c64f0c3a1e743cf8768893719242aa87830f0a1d0a248c491012a126a704c641093e130a703c01d078138160e981d106b1380e1aa83591c0307446ffc2cf04fd37f627b84f301d537ee01d824d00a937e6234839d084137de2d4863a9beb1e2c36b4df3812202542a64df188de06b427b85489bdf025404f81c49bdb01041f3864507c937ae06080508d2f1d9c34b4de98b5216cc31d4de785f20c426f2c09b0041378e31f858d1bc3192c3a88ddf8f0a1e526eec1d303aa18ea6edc04108d20f926ecc46b0841375e23980a29bab18bc31a85008ab314dc2ac4dd38182374601d80509b9f0364086424988ca1262029c03b018609240294dcd8076093402945058596186227fc5050c6213fa6e5c465093202442a64dc9834607126e3c50109fe19146e24dbd872e36f26e2c4630a9701041ca83e68a8f152c04f85469b87118c24c4dc1834611942a64dbf807603140284dbd886e118420c4dbb88c60f926dcc4b5096e18e41888db783f600826dac3fd1b67146c6d8c64b0e6236be3cf878e9b5b075c13e4dab87fa17a26d4c7810e9f1e4c3a74da78c961b4c3b887969b4b0ff42904da381be03a40bf4da18efe367e3cf879c9b3b03a40ad4d9b895e12c40104d9983ae0b341124d978a66129428d46498c7a19226cac48709162aca6c9c3d107ed) (q (ReplayFast.packedGroup 6 0x2c1278dc1cd00b6374c582828d0d8d3bf67258efc9e2f0e241eb42df85be1b0a789c3231e233094783c1ab1c913bfe1918bac977f016c73786c7051a2efa77ece9116613bbe1918c249dc737842c54ec18036038c189820a9d0f0b5c0514e6d9d0e3b047364ed38b260f12760c23519d637ec655467b8cf61abc0dd4e9d8e6214d428d4e879c96323c0598e9d16863a1c01980b303120acc02d81351cde32ac7668bff1da60a1c771802919b63b040b18071017e339c66f804d1dd719a4337870d0d5e120c0df4ec1826a00cc0598e510376112c3568ec11cfe0132760ccdf1d813b8e01980b30566016c0228d990cd219bc0b1870d0d5e01c40df80bf0906339a769c2b300b60b8c36386db000a3b3e73f80449d9b06240b280251b3133a621e807499bf0fcc6748ceb19be3b1e26785931d8b0e541e24ec199ce02fc7894ea38396009c1328ecf00893a767258c8f01663a44743cbc502ce0a34159805b0f2600143634e81805a072c0328ea304c939be02d82891cdd39ee09980449cdf072c3634e6d84762d0a730c39b073218ea725c38101191e660b487989c7f1e3c6edc7470aa93736055802d052e1e4a6ddc71b0f1d1e7e7868c010f3705ec785479981a61e123cbc03f1dc51e5605b8e4a8d8f0acc363467d857a19f23c9c0571cd91e4602b8eee8f1b00dc71f466188aa198232cc0390cb11e2e0c58e608f0b0af4769426380b6098a3bec05d1d891dee22b8e6e8ef30104775477183163b1a3b3c44f1d991b0e15d86c2809300cc024404580660112025c0330095011e0198046809b00cc026458b8c7e162a0a0c0590281099602d8264828701640a1414780b2051a1ebc03907ad019602b80648803017420043d580720f521edc03907b50f6601c83d8828b01640a24213806e084a08cc03502310ffe02e83fe88070174201406780ae019a3b1c48908590c36321830c8993190426444c78c82131a262c641098909a602d8268880b017420244c38c82130a133c05b04cd163631f858c8b0f18fc2c345898c7e1622027c03d009d1d763c287788e5b1e1439647098f0a1c223a8c7850ea11d263c9877a8e2f1e4c38b46d18f261b42351c7930d4519763be865c8d6b1df435a468f8efa1a3a386c78b1d81195e3c586568def1e2c38646f18dee1bc2372c6f70dc91b5637b86d48d4f1bdc35347478e921d1a39bc7490e6d1cbe3a4872e8e4f1d24393471b8e921c6a352c7490d490e4e3b883928eb71dc43b147578ee21d6a38cc7710e311c2e3b8870a8ea71dc43a9473d8f3e1d7239dc79f0ead1bd637a873c8d731cec35c43698ece0da2373c7670dcd1abe3b386ae8cb71e3432d46b38f1a1aca325c79b0c951e3e3cc864a8ef71e4432546f98f1e192a379c7970c95197e3ca864a8c5b1dec31643938df20e4a1b4c6f306d1004e32f80128cbb1974009465b8cb6004a32bc6570025366605680331cf5340e0c48d029a3302e472d46c9807e3a72340c0411b7519fe0648248843b00fc10e4225807e0892110c03f0441087e01f821e844700fc11143e780820f9a08dc03d0235048601e8120823f00f408f411d807a04721f4c04107d10fae02083ea87cb01041f24677873a376a336c0c51b9911fe01f8d9888fb0b5c746408d9dfa11f46688d1918ea33f415a8059039a19b464a80b3011a2f4c146822f0d8d023668c866d192a31d40c48cfd00b23a045af8ea7180a036411880b3039a0ad401b803d0236047c04881ad1a8e19dc1438e8702c604d4059847f0cd21e2c33f808c8cef073415a803704ca1b243c68681011b023422d86769d4f06247884ea582fe01c2740c0b900a119de6a284f11a7d19b667e81cd18ea016468c82b51e3230143368bd301560a3401581691d4d19b678c8c0518ea19b45af8d19033e33f401e81210cee06546a384ed1a8919de0128231015e034c0e68059056a00dc6a284f109da34fc78f8d468cdb02ec028447d9dfa3c1c3368f17056e11f433b8c6f165a2ed46388c690462015c14681cd04ca39ac7764677863e19da73dce81008919de02c82b7198a2d0c6478bc5067e02bc0b38023051a3a9223ecf1b18e22f245a68f19180204cc0b48cc5169a02bc01b819300b2009415b8e7b0cd219ac3c5878d0cfe19dc04680670846112c23e8eff1a0d3c7e22d808d1c7e19fc340878b0f1a19a432d8049079a004a78dc2b700b63c6c6378b2d176a073405782311e3b0a343634f1b9e320adc0c9833f063e016c5e28bff051a034c0b482670d3e050278cc19f1c9300f4724466d8cda3c5e18f8cc89a0701640698165028119b67838efd0cda31c45a68d0307093c562bf80209e2710f424a4f11815e04bc0b28e811cf5340e662819f007a046c06c8c01004a048405d8231006e064c02c82b71a1202bc27884ed1a06342c22d808d0dae19fc143878b00ea19a402483f307e2341c21e8cfe8da71dc4369466d8cda0e12787cebb037519b618f866c9e1b02bc73d469b8ae617e2336cf071dfa2d0c637819f007a046c06c8bff04760094067833f032602bc01980bb00b60adc785816302821a7434d877d0f1a19b43408049011a112c240849919cd3c2e05d81c49e1300f40cf811a9e0f3bf46f583849e07033c06c8ed30d9f1b3c0b38165173d1b3e5dd816917ed19f602d833f04d21b3c39d867d1da6000c0324eed856e) (ReplayFast.packedGroup 6 0x186430b85790bf10e3e0c48f0e860f030c6e8408d854a0c14102405180a231cc046830716a604d40968133192630f478c8c02860f2d346648cf905763a445e68dd30d62324a046c05118e63324046830716a63be41918c3d071e324c0d58ecd1c92300a1c7ccf9064630f40e68059057600dc57c86ef014a02c40538d25179a11f4695879f1a42168c3618663050e1af473186bb180609a406980250682196c1c8838f0c461994316479f88c63cca377c1cd00b200dc3778bcd00460114334866b1b5e1a3478c8c0301a605a432b80ff00ce0e1c25f8423075a0f0468e46ef835600f40e682bb006e02ec3cf859f176a349c38e86ef1a56168c6904bb5817601640ca8bb50896117c7924bb59d621c3435d866904ca011414380251cc6300a3cfc2bb0d86198c1438e431cc619c46018025008911f60d5803d08f90c1e028830719f21e7c5a6c0a51ba12bde2cf83e68f3f33246398c9305763a445e686b182ce3a046598055049a34a2241c11d003a0f92183c05119920c8c6f58c3c80a302342418051060e2d3409a812d0266324461d8f1918010c6e73083c4860f374c6488131025630047838c3a80a339b4241822f18e202340288c9103120c1c5a6831b17921a3e01181671b310c6e01b82b500b208bc0598189064630ec7538c010d1e0c6c683468f81b2342475b8d0b08a23ae218dc0b3017e0c6c0b181bb1b321ac401486dd19fe0b8c21e8ec0863702fc0388073050e10f41718cff0db600a4767430786d60c8c61d81ab060e31c464880b3056a08bc1918c3b0312059c0dd86ab1cb21ac436e82e305320c6c6388c9102ce062457b811b019e0504302cf1f06850c1e7488bc880a339b42418307015e01445a64307811a39b42418c710c0a0c1c3478bc88f3711cc78e4795872a0f92347c2b5045e0c8c61d81a1169a008c02286710dba19ac346811b1e32033c600816901fa0c2c3478cae860f120c7368c710c0a2d341918c3b007a02340d080bb060e0654685871d1a1a186c6098d0687270e4c316471d85ae375a377c46f17b91a3e182832b1dbe3c8a183c0bb056a0c8c61d803d0342016401b836b0f3e1e6c78586690cd630040b186990e1a1a3406980250286050422580fd01fe12841ae80a3060e0b5c1a18d0d0dde117c798467980ca03f434786788d8f0c140e382048c0b39b4241805181820c8c0288c3a890739b40e68483051a02ac02d822f0d8d120e736808d0f2a2ed411784830c0a2efc09a8e91165918160d080bb0f362fcc0998dd11659120e7368795176a023460a84830316063c6118c7f1d222cb46058604891f1c742474c1388ca3c02605c0d91d6e31f2302c483030e08bc0e680b300b61b1c14382b517e63c343348e8504d20cec71c81b11d49120e059822f1cde31b40e6805b0d8e0a1c3028b2d09062fcc60980bf18f6302c6408045009a31f401483f318ee3b1c63c448381660ad401b80251e1a3664334866f02c61c343578071037e02fc2418c7a8c0b08bc0e680b300b61b1c14382b5006e00ec05c8e891ce6058c35f8e510cc6112c1918c230356028c30282d7190530563ca8e4b18d12fae232854e97bb13dc1f547959cda023477e879517ba04ac0988bad1e0e2e7a5eeceff035606240d88bdd1c921b3a5eec22f01660ad401b8e510376112c35686bf0cc6167c3028f1d17b91e5677e8e6d011a3a4479c81350462062405981cd00b63c6c5f583230d8e0a1c6098091012a02fc60a8c0b0f2a0114026802907e6313c06c8c59023a3adc2788d6e98b3355c6c08d6d072a3cda627cc2f1892313c62d8ec718b130567248c56982708c405982b5006e01c403a81631ca206ec6cc844b0d5a00a473f86bf009a198c1e7859f09021814609843d1e3a356a609cd550a9635aa605c0b300b60ad401b8eea97d708c40c480b3039a016c15a803706463a9c3638beb050e00f460a80bf181e30443ca8c131dd6302a3cac05b056a00dc3ca4c1580e201d40b18e511b323054014843d180d3ce679c812b02622c8c7838b129e7306241918b2303563ce40b28e4916253cee2cf8f1c9e7308bc05982b5006e39440dd844b0d5a1afc331859f0c0a3c745bd4e8185223a02736cc6f1cda331279bc4f707c93cd623184929e6702ec24c4f318e6e146a78fc6e90df1302e0528095009a3c7c1f98c0b1e5f0e5427483e49e5b0e541e04f2b803e0f0a5dfcbbf18d13c9605182d71a553c7616b86189e2738141024e8789b6152260ac44b181e11442298c13182a06bc7434efd9cda08bc5df4ec1850e01d25dfce6d039a0acc0468efd015e3c4c5df8bbb051a008c13286cb1cfe3c440224bbf9e263bf47368bbf039a3c7478c8efe977f39b40e68efd1e3a3c4c7608bbe9e3b02bc159805b1e393b060998b9e977f023473681a1015e010c0e6805b0d8e2efc143828d1dfe046c00d80e31d820c4c1028f2304ae0cac2c885f911593c4e77e808d1c963c4c788c13317ee04b47884f139c9639b40468f131e493ca619d837a9e4f06ac08d469f82821a7c1344f259c963bf473681cd056602345fb8f0d0cd23a141328269050e0cec1918c25035638e47524f238236006c105820504ae16442fc88f89e4311c42a54f1f815e3c340228029180d3c6e05782b305123a8a77ece6d039a016c77e8f1b17760a3405586c69e373c6c05280ab1ba2))) (q (q (ReplayFast.packedGroup 6 0x3c1c591408d966204c4589405180fe0144046837d01f902360638dd080ff012c38e8b43177e04d4647407b87420e7c31d404f80b60af472a404b80960234028831f06fe33f2025c04f00a2050c056804b070631a2025c04f0286029c056808d00a2012c5dd831f06fa2f4a025c05106fe012c0278143015a023403d807d863e325203dcf1918623bea025c04f02860234028804b04660b2405880ad039a01ec03f80a5006e0df45fb8c9f01a6009477781ab08fa1de46508c9b0b46198c36186bd050e196c1c48ce9192d012e0278143016202b404681cd00f601f403f803700a22efc64a8bf7193e0cfc069802504d21a7c36581631cfe1afc32e8e9f070e3234116804b0cc60f342cf8c9b0727118c1f3438f88ce18620a1c05106fe050a12ec24f1cb5050e046804f169a03f209ec1890d1d013e028837f009d04e623883e6809f013c046831f19f9013e028837f009d035e370830c80cf092c177404f809e035c046404f809e023415d805b006e014403380bd018e032c1c7813917a632546a1802304660c8c7668045188230146a2866901b23adc38684511a8d04e61c782bb039a0cfc1348233079d019e027808d0466019a07fc1ad0235019e027808d0576073402d803700a211e40a18193071e09745e98023008a19a43358e851b5e1a341348265027204f41488f1900ce195c65b8c0508460e1c07f84bf075a34ec1e385931a9109760c98afb071e065415d81cd00b600dc12e8e63180a034c01280450cd219ac72e8e850cae1a3433182690ad60d0409c80ff094606f63bb87a10ca5050e028808d009e11e415d81cd00b600dc1c983cf04d20cfc1a08afb17a6008c02286690cd619bc72e870d1b5e1a3435786630896050c6028f19192a059c03381bd084611ec24b8d4282871a640a143cf8576016c01b86cb0d7639fc35f8eb1008a0134331844b0052008c1e7859f17aa152c5eb439380a20234027839308f20aec12e83d3192a01c40b182bb00b600dc0dd8d990d5a1aa40148e7f0d7e1c3469d804d0cc6112c1e7859f0a9634fa1e9c03d0576073402d8037033e398c60280d3004a01143348e5d0e1a195c331844b070e0f4c0518d3f05960fb46a584f708be351a1c9c2bb039a016c01b833f17ba09a40b186cb0d763a7c73f86bf1d623afc022804d0cc6112c01483cf0b3e32e42a58cba8287034c0b486570286019c07f856b07a6129c1d6839288f30aec0e6832318820cfc5ee826902c61b2c73f8ebf008a30bc0118e9f1759097614382a51d4632da027c05106fe013a0a2c5730b29013e04682bb039a016c01b8051009e030c05e80c701962cb45af8b31160a0e3c5b9833f02ce3aec34f8269179206f400186bb0cea3ac423d8066809f023402780d7863e31d2027c08d0576073402d803700a2097429a838f009e11e45788b5f16620cfc3c2867d1d7609a406b8293037a1b3435d8e5f1d621be474e814488f30aec740847905763a040298bb51919013e02f82bb039a058c0b386cf1662325419f82690d961ad41928c251e06013c029810b044e3234182802d052207b229ac1cd0a6a1aac5af87990d8d1aae15d8e810d5611e2377c2cb05dd1aae0e68785019e3c24618453582d20c7c60283231e32310212ec08d0576073402d803700a20974355838f1ba22d7c598833f064a3aec1348b23037a1b3435d803d1cbe3ac40a2844b0a2a14d45bb81ad1be2028c5b682cb08ba2dea355c25d011a07343558b5f0f0a034c363c6ef16251aae028808d063e01541278d4888f3014c65b425d811a0aec0e6805b006e097423c838f1ba22d7c19f82690d763ac4192844b164600f405181ad16ee117c1c88b7a88f309740b1808d0576073402d803708f22d7c19f819304d21aec758832508962c8c345c03d1de511e604682bb039a016c01b8051007611e45e9833f032609a435d8eb1064a112c7798bac88f33a241748d1884bb058c12e808c871f064c0c48c9484bb0144172825d063e2f4a12ece8901fb0c7c5af408d998a0144637871d168602345e280fd0d8e323c0c4838f0592029c011803300b236640dd82270d5a1aac35782391cfe36bc72c8cab008e0194033828708f21a1412e8d0317fe0bbc34580cb19cd11e6211844b08f2339c06584948d8f01441be80fc871f059c1be8c8e81fb1c745a1808d178a029c6628c6f19a20af419f8b5301fa0e3c64740fd8e3a2d0c6628cd1057a02345e280a716a63a04655802318de2f245ee82270cea019414380fd0dde2ffa345c3f519be336a07ecbc90d16034c3cc86c701f92d4e0468c6f16a62f125e6c28705dd2d4e0b38c8f02d22ffc66886ef9e3230c2046c05106fe31bc662808d191e33445e6871d168602b45da408d979a1bbc11380510e3a2d0c6628c6f17e605ec5ff802516a6034c5e487850d16071c0e580fd011a32aa5e6c6ef00a21c745a1816317992fce38e8b430dde01445e6ce9f047232aa377c0510e3a2d0c6378cc5177e323c0568bcd0dde2f765e48669008a000c002878497930cfc15e86991d0a2f240068268979b02b405e81631d3e32ac03882871d460af43774bc9867e064c0a04bbf870601425dac2bd067e0e3a5a9c37d19a12be61bc80a28f3f17e431b81d50ae60c4c104467b8cf6019238ec30700a11bbe1bf8cd08d6306bc38e462d821a044c06e83108723) (ReplayFast.packedGroup 6 0x4dc1a24ec1807e028a75dc3b31d73158c2c34eb78966149c59885069d5f0ec42c34eab83423242752c5371d4a189c753c5e51c82193a752c53718e639aa751c3b317fd130631384c10b153a4e1b38e929d3b01d40c04e9b8822111a74bc71b0ea93a4e0318e818de61c6421a4e738816111242ec6010ac621742f24e6d85fa041c18a4e6b8a6e146a72ccdbb0ec539562ff85690bc9394609a855c9c9701bc1554df185b6187a6f5c7510ed9375e0fe82a69b5f1c7c39484e49b4315a43ba4d558c8235525d7c4870c392eae6d08baf084a2eaa6d0c4270852312a6b7c5310a5535b664985569ad704b45b34d5b9b3e19426abc7270985355617b8d4b86de18126a4c3c309ad351e31b83109a8b03b46a1c4c51a7f1c9c3c486489a7703b40c14d2b8c961a9c0b94d298ac61622693c4a109893496256852c9a43008c02245a78b4e18ea68ec6f31a1b199430e4d0b8eb6179a302c35f0c09342609d8f1f0689341e29b851c95f72bec32f47d18fa2130a5dec1691779340e16681d7043d265e16381cf047a087a4c5c99713160ec44c04cff8c1633f63a487a10ca1181612f860499f307740ef863a99d318ec0ef835899cf073c120821e99bf11541c683db1db6101266dc459071a168c1ed40d581aa1c02668c05d08ae1c32667c1a7069e0562664c0c70342028a662c47107d532ee16282a1196f074413e4b59996e2d641198cce9973030472d4cb7845e08ec5a44c97807a325a659c4b30e9532be2b1858a9957109c2128b9a9943187c64fc6650f0d0f361e683d499373a5c28e4c97808213fa64ac0c901762e8223cc44f07e611e41ec40659d5e0192649c7470f1d324616780a2991f034406a8b8c8e0300d43804c8d812a024c30b4c8385d601b41554c8185660b8c7358eaa98ff0acc0e5828904c931f60d28c7b81c2047263cc4e908de0faa598c469166131de1a78e1298eb0dac12d835298e71cdc3d38c718c02193a637c0bd00e931b66d0865298d301bc0c24c5b9b3e193a62cc48b1c15313e2448e0a98830c8461a4c3d8ac2162261dc49f098930c62d2873b0e99308e24f8c22985f14e474a8557184b1d1c3d34c239d2a131439187a2982b12cc2944c1381b60562605c6010ca1301625684d096630e741f3485d8b0e21663a8876090ab01bc157484b8fa21322421c1e3062120fe21c8490906f1bcc417c6650c4520a621d8397078105b60b6885c8feb18dc2cd47d18e4e1e3a367c5370aad19ae25684d282db05b4217c7810c9105be0f1831682db10bc42a875f02da19ac42c416d885e215439987170e9e05bc02e8057109605b441b8b3109ae0ea43b185870c9220bc2af87870cca20a42ea848b0c3a17f42f9843b086e2f820b6c42f10aa1ccc38b816f0c7a016402e85350e9219d43248843180a20bc3c484110fea1d1c5ff83a91c1a1b3c23b87d10aaa1574298816d107e149a5ffc7210e9e161c31384c2903312b426b442f885e212a407c203062910be32487810e661c5c0b78bff106e10bc407882f075e20a2407c42f075219240b787890e8e300c60287f50d9e1f441b28361101e206410182f906291b3e03786ce980b0d8c1af880f1bbe2062601c64918031e0434fc63d0e9110be02e86490f021ccc02c816f0e2e2ffc41b853510861dfc6cf875f0e42016c261849d0c4e10bc417869f0bd621625e9c06f02a6060a34fc5730822149c5e985f2885f19243c0871700ba015c34f842e97ff017402b8b3109ae0ea41df8829105e12142174bf7895a2fce1df84d697bb1c5c3a045e98df21cf42f44bd7895613525eac201062d2f4e2fe8bcf8a62193a5e4c6f30eb617aa5e2c4ab09a52efe0a98bbb882214b25dac5310ca52dee1df859a96ef09cc1ac4b6d8c0217a20b7c16f10952cb62b985f282df05bc3a18af18f0619220b7c0ed15e205bc41b883f165a210c02e805700b6155429886490f021c5c390875f098a189c21885eb105e21645afc4110a4d2d3639e8714907f2cb4421849d0966131441f87210a721ef63a0855482df05bc5a687d1036e1ef23a5c1530a5105be57880ed00b2015c0b786a70e9615720b7c16f169a1f425a9c57700412d36084880f066a1ef25a1c5370a3d2cc602c805d093a12b42908842965b016402e8b238a6a2c4e250873515f71c8c2624af1891620a23ccc5770aea00823c2c73d0df11c7623b85548dc3131426180ed07521b3e0c28449036211dc2ae46cd895a149a363c10906291afe07d81728d6b09cc2fa46ad8ae6165a1a3c6f905ea1ba41a346ab9d361922354c27306a51a7e24288288d330be41a9468f85ea0d1a33ec1d104fd19d602e80570b7d19ae02e805b0b71195e08483168b7f122421845b98ac617aa2b5c2f706de0d2229ac4a10a41129e167834f1d25002601b87051cea390c73b80090425128e05d80a2892f02c405380af179d11ee1eb84799dc201221f6c1a301923b921e9c5790be50f3e01483f107ae0f367708046878f038478443ad8a860e1e259852684d30694070815884bb02540498f1d0af2185a106c0c304b903f62c983c280ff036c0ce817502b101f6106820705f60c4a028c15902ba03a4293404b977e014402580fd009601fc0288bbf026a01f20a1c5811e2903f609a8f10811b007406e80df1e0a16e42df863a80a301fc02580510e3a2cc404680fd0256)) (q (ReplayFast.packedGroup 6 0x127c29c84e29d57408c20481531f0a14a431a86391c060d542cd82cf087609fc0c0902f002e3aaa819c6410d551f4632087d0a05f01ac81750318c16293274bc4331d2e162a7ccc3b50c821e3c32f8f990e361d44219829118d53f967f2830c9f17018c2194f7f9f163dfc0a9902f821e060a816c75118d5035e17980d6a057369c14e4f8b803600747c5502983fe0aa2813c727099110be5ff842ea04b04dc60a50238976055c294502183ce30f280fc05f055d407629c8d6ca0370e74234841aa03318e41aa5017833a06841ab50158ac6404e6f085889d9f158c767501188c21262807c6450ba140361748252a01704140104a4b949e3fa45254fbb9f7628fa804c42108c21122803c6010a7e38c277ac4d109a60e5c77a4ad18a722b42802c63d0c7e2922801c09f0235400600d801d050a02842104fff8e661ef27fec01d021d3fee00d81609ff30ca44754ff180323fc27fbc2e9055d3fd625a80209fe73f7c5234ff181361082370c7810f121c843a386e09fdf126406481809fdb1c9c3aa4feb83be07442cb4d35944634d4515430989423f3418487349fd3180c7194fe7834a03840ad4fbb8a6e3eea7f2c62b09893f8e06484989fc311b430b43098e460c242624fdb9fb62b927efcea514813f761b5813706a92c4e5898fcc9fb736c47e64fd9836e2ff27ebc75f1fab1dac30e4fd3891618727e8c2e903fe0aba7e7c6030c9d34d67528a249a3734c469a864d1a353f362508e6a9c3f12847358e1f0c91138e26184e307de15527e5c02106023f2625b863a957b128455e85349c4339ac55ece2109850f4653f8acd07a22af27e3cadf15aa2ba429f860b1b1d3f16398873e8d1f0d743474fc385d60aba7e0c6011c613efe0e8859a9c130ecc7044fbd8e3e367c7d74fbb8936283a7dcc6011c653ede74a8a349f6b2db43008fb38eb61e943284fb18c7a19045164faf8c0619427d6c19d014524be1ae8365125d3eae1958aea90b321642c44fa981f6255a7d3c7210ebe130c31385ea9f4b18fc7cc4fa38916188a7d0c1d7059a0a121e8c60b07a13e7e1958ace9f3b0cbc4324f9b8e7a2db21a3c35d068d3e662b18bc89a5719041b280fb1a553e5e168861692e7293c19789729f2b1d1c3b247858f0a2db216fc2b305bd013e0c9804e8f2702ac3c9470381621c0a23cc0b108f10236238808c8cc302c43304d5388ee354a73dc0251cf53e4e79e8d789d4b18047524eef832a3bba79ac0cb1e6933261648cc89f23068c2a740678196019a766c12f1d99098e15e82628efb11543be477b80721dea7a8c1a91ea13bf60d58efc9f030d747c045238352148a35ec5ab0d7936b61668dac9eff3dfc03a4f8f883a106c256839709ad3e361e184d09f1709fc050841a9f13168c7864f8782a614aa7c2c1531f0714a431c83589f03016402d868e9eff024c04a827f003e106a7bec47305a2028a797c46f1e5d3dee24485549ef318cc1a94f7783d20a727bac1531ebd1a0e37987190861002e163822280031a0c000800b07993dce0e782209ee318dc2e64f6f85f20d5271ac23d1c693bb61448eec9edb11b416885ef0c293c367928f0c9ed711cc0d7854c98d70ed46574bbd86ca0d9c4dc416582ca2ef46354b1797ce2c9c0938b169aa70fcc6a94a9d8c06180454e4f6986b20a847014f67970a3ce679c8d789ecb0ed41d9897e80cb008c032452381d2148a7b1c0b900e53d860e882069ebf12b42944f5d8352304a7adc63b1cc23d662be80209c6338c43274f57872a1a027aac35906f504e62d781389c23075c7084065814e01940224f53826a02b40224f5188d614942a64f4f8afe103c2f94613839e0892308c6110142184a7a6c273055130c62b08c3d0c0630c235ec62f0c6a091471582c7043d1a5634a81468d671acc35e4bef962e04b45f74f098b463c22649c5311e7d2ede25084c296e707245b9467b99261572054c0a90cf505ae25e863a82cb05ac0b28bb69e97138408c4d539aa60fd46ba4f498c6a135a7a3c5130a223d1625584d69e87010401d8b7116d60fbc5bf4f4187de2c9264fcc9f0c393cfe020803d0c6a18bc2834f3d87e2359279cc3f31b0d3cde0e6878c8cc70aec3314f338d661b625b9c2291e1d2c1e5b98429160d3cc63c0872109913b4e31a862f0a052fce2ee85db0ae2166a2e7c5610b0d172e2e7862f0b952cae00c8ed2962312ac5f94b0f882217ca580c06f089103560c880d495ff2bfc5888afd02ce2c3a57fcaff160205a45954aff82d6059457f4f258022001423d4b0d807a00ec5864b1b89161eda1e7c389079d2c365f38b1b026204ac5864b1b807a2f9c01d8b1b024e2c425f3c135026604b45f34f2398b61cfa78acf151c293c7e10187f58fea0c42599c03d00763c7c592812b16653c7e09a812d184d3c6e020803f0ae2173278ac7290e7d3c4604d808f0931387624f8f111c3a3852788c0f718751c0e337870307e60f5400380469e1f0ad43c64f0d8cb2084a785c1c91e130b0c1094f0389a2043a77fcde507cd339e2db8ce69dfb0b4c1bd4efb88763be61cb84188a47148c0b04ef39c560872777c517028d3bae05d817700e13b9625a83a50c753b8606e82fb02153b7e0478edb872e0082170c40907590b7e01c85a300ba178c0e682e105be1e32170c2dd04ca1aec1708eb09d9f1bcc3ad85e49d8f) (ReplayFast.packedGroup 6 0x211c56986451eb5376e29b8f7e9a771e3c29c8dda9a1b18042458f8497bb0ff4752471d885a2f742aa406180c20cac7fc43a589123432030c32b1a760e9429b8fe506c6018438e8ea507fa274a38ece0f0e3a11dc3a286650c0218727f2c5370c861be43c78d9f0e8e1c7463886430f1e1d1c29b8f7b15751c7638e8e0e9f530cd44744f9f8c06382a7bfc6f91b3e31c269dcd3b1efd3e1630e8af195e21db27bfc32b15bd357e31a85770aea402c26b4d3b9f560cac1d28d3b1abe190c37986f90eb6367c3988ab31b5718041fe8dab1816179412d836b0c4e0d5c09b8da49a77190c69d8d5f86c627aa69dce0f08ee34463008d1c96a7119c24c41b387fa1e1437c825b1b3e06cc1a94ac9860218ea55fc6030c392a9e23883e4874b0e942358f510a9a27b604e81af1c350e9618283a493bb013c1fd83a520c627744eb8ea513b1277602783a50c520d8c32183fb1296255e1958ac08c530cac56343a5874a1aac7ba804f0c520cac4f3462987f63a921d2c04f0d563dd41b1864307f61bcc325875b0cca1b944a586010f0a0e942f2841f0c520e8c1cb84d701da0c34144861e92971be439886f30eb614dc5a18e6b026e189c2f58e7904b641721d2c601077e0e942cd81e312963d1407682f306560c345478d110dc5252e300832b15a614e4705848b151d20e619589ea8d570cac290c32911e10e9631a83a4861304dc29041b386d6302a027cb53009e06cc1848f9f20e6190c35581e90cbe1c8c70c9073107203ec7f248399806255a355c6430d562bb23fbc6430cbe1bcc70c86d3061a0a7402f8d3a8f2303b4341c1b102fd0c260d9804f1f5620e4184868307460e5c3a5841d129611841b189ed13a2279424483b50a6e357a184c04f1f5627741b187f70612054c7c284090a52385c31c879106a90c261fd830893bb013c4ee81531f0a408c20485290c720d546ff82cf002e40bc57c49dd809e06cc7d5883912970fec32186f90e623f3482348398c862774564836303d2252c7c288391efd252e1fd8abf0cbe1be429b87510e62146c3138588907320e40a98f850812408c294863906aa40bc3c8c379192106ce81e81b3009e1e44839907b0c86197c39183a91f5213223c8d0730c861aac5674683883e3dfc7c241b3a07a41cc027864307f641f40d9868320f641cc32183fb0f1e1c6c3c88945210e0ebc49f479193e62aec352c48900c610c2341c9dd154e252c24480630d0506ce027903d20e63f6c83e907b159e190c32f878f0e461a944ab89f301f630ec56c8c15026e34ac0b8805f0366112423b87910ae2166c42fc1e301ad1e4642f86430e921dac37c8d9f15de180c7e78faf01ae188429d837303ca1e4283ed03d20e6013c562903315d53f6e81e804f1f5641cc32183fb20f63f6c567503d809e40f4831cf851d563dfa81ec04f20c63eac1fd8acf207a2b92831c04f1f560fec834830986c6277418489e4a0a3380c2cd4f5b80420bfc7ad404f809e3dd483e908320c64142843ce591289418e1d4907313e6418c5765083a0fa013c7ba90730c860fec575905107520efc72c8abaa0a3013c7ba84ad0a5241f483981370c860fec841878f0d4a1c6c4ab8abb20a227ca841c04f095a3dd4294907d2105421629c8e28a10712b426b80ed20e604dc321878f0d4a255c0b9805f089227cc23b84ad09ae03b4321865f1c3220dc14b908185e60c3283fc7870c9141f60278f7520f741cc834c6430d5534462458d0c809f34441d4832b009e27cc576836320c707a46f14d118656013c7d58d1109ae2b9407683fb0c8627cc576836303d2197c37c8e190e62418c1864d1187f62b9424e864300c241a2254c7350e5a3852027c04f077e0e5c20f404f87f62bac83d841d083e02842258461003e2b9413f8643009e01861b189f2809f1e3c38d86f90e6227cc42f8abb091214dc7358b4308623444254806100c6013c73c507b95d62b9483d84d701da27cc1b186430df21cc432f8e1907f639ac315830d03c60e945bd507b9fe237e41fd849d0c6218d431c84af0b361084050846d1f7e366c0e78e0506a6174409b836b0a421cdc3d38faf15dd41e615c86d6a0cf0d8c35543a5877e135c7f886370aee0e946ff842101b6027c230906702b541de08d850691330cc444c5075866a2262839c36520e30d8c48a504386c607a48214ad18a6e2b42837c363122d395672a8ae2a0db02f40384ad58a7e14dc56a506b8c8a1442834cdb11cd5419e0108397089205e426b4dff86b237fc1aa491386ca0d8c4895065890a1552831c62b1cd541866d48648a0bf18ac2c5505d86d60d5a82dc63706a5410e32f858b9c321d4418690430b1541461b39050a0a712b482950598aee07d42cb50579cc61122657c3a9195d4156322863aa0a713441cb83c2a0a3018c219817320870ea407684d69fbb3f743294e558c163ecc72a4fbf9f7e09fa6abce551c82410a3aac3b31d76355c3aa504f863a1392826c3630f1d412e19888a8a0930ed41d98a729f7f15dc7df504793ca28fc5728363180541161d984c2a087182c327504189421f4281fc3b517fd25c61978970a07b19047e683091b6140ee2608774a0730d8c7cc5027a04e1d52635c3b50ec21d943a8871b18d60a6c21950378a72193a5a9c32b13e51cbe5a9859689c71d1c397872709c540d629c8e7889c7)))) (q (q (q (ReplayFast.packedGroup 6 0x37fa755c35506ae0bfc8494c1b959e33fc566479d95be128456343d1898e2b1a027c04f02a6018475589ed0a62153c050840908de11cc7bc8e1b0a5a0ea41b5849d0c6218d431c83591c22174460d80ed07a20cac84b43d187a2131c3ce871e87a314241e88ace9ef31194204843e9d573aac7c34c1b80c2013c0a9817f0306306c414852d0c723d6e1c0835498db31b43244c1b809e054c0c1806b02fe0e047dd8357081a3efa55ec46b0a9d12f60358829087a11d405142d9802a043a027c06105b214241dd804f097a401c6af8547157a07041c081211eb63f1a55ecc1b030a329c21e81311b0a122c44f404f80c2013c25ec4bd157a37fc0a7810e957b0c0408744bd8036043a027c2d90776013c68d8abd07023de425e4abd85b2013c0bf8c7d0a8e018428483bb097a18cc3178abd0b2d346e7f59092957b0eec0c2843d1d222c5c55e908b00823d9c3d94abd83a20d4c1b5905d1b0e32a42a98d8c897b01847d3908b002a3c6c25e8d1a809f0b642c9858f00c20eec55e81b10706070c1c08dd11eb609442ed8fe50c6616b41aa8353026e053c0bb825b009d3f967d3908b002a12f470e4fa7803612f48054f5b807e38446d1d08306a52af603085930b1e151c1dd817f1b4606140a5814f00d620a421e8d1b1c3a18cc2d685b30b6a11d455e8275802e078413a80a29c3b402c7ad8de5007e010404c86170ba1346e323900b157b422c195907c809f018428486430a8e346c027844508ee15743a087430e661e0c324908706c619ea027c06105b20eec25e854707520fec4ee804f157a3e9c7f288eb0a7238727d3c6491f4e1e0268dc32b1a3627ac16e89a4a127424c845482f905e1e1a7ffc75b16d93fc61f285ca97cf032471342d980c2142416c8be7003e00742ba85950b360814120811f1f8f151c8038d5f1e0733c41918c6097cf151c030850905b240247df84e31e06420c7488d5f06b22e0c0bc817718fa2f9c4568fc1115d138e0478ff087473eec84f844885b3151c1d1801d0aea166c2ca801f040a047c126824b00c2043c16c850909c6070c1c08fbb07f62774027832b1f8e03dc5f74fc79d4a23aa7ddc447087e05dc24c80a11c35138e00e811f003206140bf8385162e01ac09b814b06d60ddc051840709c50e8e804806b1fe2422c7df908306b204dc1a9838106d6018400d811f021e3a4416c8509162e0e8c271c43f08ee138c4758fff11c1138e32487891f72232446f84e311a90e8e2a383fb13ba013c7dc88eb11c214d42998c7285b3151c03085091e06007c00e8575021e16542cd82050ba60904125824d0c220e8c323863b05b205fc1c08e1b01420fac1d3804f0656151c7e342d98032052c1a68351070a0b640e181770146101c22343a3803a007c2848639074637fc223814b02ee04741c2836b20b93c0e0308509201201ac7488fbb1f7e3fc4781908a9fe3026c7f88499087d3c0e00d82ff023e3c0c1a9836b0702417658b88f11f7223ba7dfcfbf013209d48454fbb8c6a18e425e859b029e380a6d1cda3097913ae01d803f04ad018684e84eb00c212b47ba81530a5a11ac82e406180c213ac1df8fbaa16312242458a02a15f14dc51f4fff9d5a14cc7ff50ad86622292855c4a51c29429e19888a6a14315a42ff85e6942b15547e2851e89d7018450a84ad1eea054c26884d70a6214b44f68105021211ac2a784eb201642848538e62a15317342e382190c2d429e8538a111f82283a853c48b214642963008e0aa147126c5274e639cc6291a850cdff081a420c8398812a13b0be4847c1090625357e29c8537145d28560308a150956135c0848d5f1f77423c7318fbb213718043248e310f0e14dc3328a1720f7122430e4e63943229145048601193f19242438c9e9abf285425584d70212018483d8d5f149e2904508853718b3180462c4d5f942a12ac26b8e631abe16545bd80610212427417f82050ba6426a731ce630386111c2249009213f101c24c509d8956135c0848b7b0c76380c32281750bb6426e125838506d6425e7dc8a4aa0f7018450a84ab09ae04247dbc8a70662291a6afc4ab09ae04142bb85751abe379404b8f3f8a9a3cfa50ad09b2122018484b810920f6285409b835506d63eda84dc639212142661fe894aa127026413f4fb7a11e401c324877f1b3e3ee47db4a15a12e1274030810920f628527efc17f0306070c03a4a15a00e3f7c32487810f0e1e2484987330cca1d1c1b58a150912157431181b1143f0b6c1c24a15943e285450b50978a22136284ac1a102fd424e3bf8d9f0f021ccc7db8a151d2a28ba50acead1b4a28527efca4f148228841fe8fdea11f293c5208a2107fa3fca83dd07b211e424628884d0a11f18d431c84af16f6380c0bc9008a00f28e45188a45200e291a846d08306a9422e8418021029e37fa844c0950a91421e4f38ead13c1420e17f83010041400e6fc841d2006141a83dcf4709b140268048446a07b111c05f84988d57096c1ab406180c212b40a9852d1eea11ac82e84d713da153c26884eb2016041429886ab065641f4010840d205f40bc83d903ca05f190c817507d86521f0283dc601189d41ce20680210132192470d877f06d61e7282ec3bf208f0e5c20d503d8c86274c53a83631b2a38fa817cabb13e612241b18e3ea0170bfc2bb863a9b2f14cc7ff8d969fcb) (ReplayFast.packedGroup 6 0xfec56485931bcd2b2629b8bf3087e380c23b81370aaa3f1425e482990b62c4a392c9cd13121c5630082dd0e4906ce00982f900c220a455989eb152e2b1c1d7864107fa121c30081b30a3210b4310871505163e6a414c06110522f74554482985f22b244148740959314dc564848b0aa92b265ee8a7489c70be4271814f074616542cb83bb1b6d286629b84a105f2277439a87a3141f12f4329813706d63dba4eec7230989273e1fd83a9087d25ce29b82f909c604dc25e87350e661c8c3a08bb70aaa0ea41fa84770b2a3d0c1d1483990722aea414c4a10e421ccc26188290979131642d84c492af0be4430ce031bcd216e0768312909f043c7ef4839875e12146bd8bb68fa31d1c3b947bd939e0b744c747258c3e199e62d87688a331dac3b4875f1b3e2db463a8c0a809f1c940308013009e199c28c85310f7a31c43d38747216215523ded0a3141d1c960278e630ccf013c03080130a3214c4195902f0c8627ac57583631efd18a63a487a10c9d15be235841a8adb03b40bf451982a6418c29543d195e22afa0a0c4770a621552078c5710b31004e027801300c20f440788a21142228b45208141149d03c6009804f00c20f4428c80f1213628fa078c56d01e22f7450740f189420ebc24280f1176e0ff439090af0f7915b67508a028a33004c02787d087a328645048a47144a28e41d78d3f176d004e027801281e30ebc24284c3085a1c64392401380c218a400980f106c60cac4f389f313a627340a0c4a107fa0ebc71040f18c8641a43c7872701e22a3c55883af090a132433d8e8101da06c402f818481e3190c37c8d9f0f1e1cdc25e80f102820ebc820414190b62a82078c6431576252c29b82f30a321784327401380c218a40b1801306c620e2009c64306761e3c38d87270e6e0cac5598a9710a6213c3ce8adf15d6199c17983af1b6a1dd41fe843307a206542b7856d005603c40a08e5f002518a6314895710c20d8c19589de90c3190c1958acf21322aa242dc3fd1f9920a609b83a91ef241423e8c0611426288c51583fd1a69199e559879d15be369457544eb803e0f02271cf791c06165a25ec4a11a0d0e8e2bb8575211508162bb81f50b35013e1d182051c2e013c25e8cb309660b842a285310a5a0fec2068eab09d60ddc2e980a309c6216c6ab886089c7005400b9072897b0e8c102804f00c213ac2e984bd09c60ea41dd8eab06d60e040bf80ed0a9a33fc5268fbd09911536798864889c713ac70b8f7900c2166c2718e03049618e431990830cce386c1c2809d01423eec2a685131bf213f2333c37706f2028c2038fc6897b174c25e8acc89d73de42ca85970776380c755908306fe13aa25ec32b1fb50e8e1028f79009e01841d184b30a5a10347898eab0b360e0441481808747081470b8f79009e0184789859b0b2e0ea41dd85db1d5619141b5837706f20e040bf818101da0e8c24e863906b237fc708801704ea2c8c1f184bd0bfa199c3e884c70e4a19947138a111fa6291a3e8cc1b1459199e1028f791e26166c1dd85970bb6013c32283a3093a3aac1c0817f01da0ea43e886490cce131a3e8c2051ef23c4c2cd83bb1d560dac030832b1ca90e8e5648e1c840b013c03081530296053c79f83a30b2e16541dd820503ea3794845854d0a26325a102c1530746013c79f85950776346c1d4859700c2081471b836b06ee0dfc4ee86110fa225cc5718975137240c416e8d3695c7368472a47d1809e054c79f83a30b2a0eec68d8597040a38dc1bb89dd06d60ea409b806106562b343e88ae293bb19142e685c91bf20f8c1c843a382a604dc02780611e7e27741d183a91d66174c5748fdb1b4228445238a411f4e293a6d0c6490f021e1c3908665176e28e45038a3d09162afa574c32b159a2ba46d087d189421f426d0c64315ca2a3c4f3860109160d8c68e4ae98c8627ac574879d15d60bcc1b18da0959b2b345638ac1159e29fc3058e0a9d6727740278f3f07460eec1d4814f02a601842ed86451c3a12747598fdb09861c9439386650f1219245088a47149e18047e94fdb944628ac5168a251f7f180429b8e309d67013c0a98f3f077619140a78e1d093a0ea409b80610656306c3e8c4c30fa21c7c1b1873113d6341c4f34c1b8c8626645638a7f13be122c1b182dd106d2c8e322854d09e611cc2e843a382a6166c102824b03ea138c1c2908b02ee2f9c1d142059d660814525c2ff06a527760a9806106d627741d48b230ba6306c5258fb91422291c5208fa7a062382e24585371c15306e1b5815318360cac67fcae30942389a571c64315ca279c571836319fd306e321832b13be0d8c60d4b2393ba0eec1d4836b009e3cfc0a780610bb6191470e849d16463954261871f0e4e367c3c486491816293a72aca2b1f7228b2591c9dd0776013c2ed86451e7e053c70e849d07520dac591832b1c4f130c3e8871f06c6367c60589f2964701841958327133127761bb836b009e3cfc0a581530b363e9c2e981f509c6422c25a8e271b963f1c1fd84391f7e0e040c280ed07f60dac0a981371fb627741958b231ca93f1e7138447074e01ac7744e279c4e10fc20380a29e7f053c0a581530aee15d46f28f3f21153e9e1bb814b02a6013c2cd82051c6e005c00f900900d6028c7d385db07c6403a7dfca4b1f723fca7d3cb531fc210fa7bcc6370aee)) (q (ReplayFast.packedGroup 6 0x2b7225ec62720bd10ce145843304ea3fe4520427582a6380c6ff83591c2209d2219c1b3051632bc4f38ae515a629040f483630a72158c1798c710c7e1e843d1858b0eed0a2e84781b305162864430885b066223a2149c1f300410a2e0d9828b06622352145c1b3037b210c68341b3802606cc57389ef15962bb432081bd0c720bc417c8a4906c61d243d0828b15c212844a58ed116250a2e576874b0a6231c20dec01303662b2c3208aed13de2b9c0de8ae109420a2c52483630cbe252c58985e1192d0a2e29b8aed141e1c7c69380ed062a211c70141bd8366004c5738acb0c8227bc0a9882906aa0d647018dff14920dac708827506c640d456b41b3851606cc0de8aeb13d6291c149836305e2158c31f84330f3a1dd2219c63910a2054c29683fb2072278c5594293837a27ac0d98a4706c62bac2b1863f05261e74685429393d607a431f81530fee0d520dec1b3051618fc14989b913e6158c0de86390866279c2508c9712ad10ce4f9856302a629a43a5852d0a6227b42a183fb0d561fe41b583770ca6028c3d08e1703861c5c4e98181076a017c21941bd8982279c2508537037a04dc39a84bc837b0d541b582f3037913060a9835506b2380c6ff836b1c22130413ac15306b2077c00f835506f232cc25985430a5a09d470b841a89831ef44f080ed0d0630ba149c28b03661c9417886390c7e0a4c1b181e90c961b9418680f711f207a431f83630de61d4c32586e5061a13042b18774852718fc527856305262904250875d12af1e8c5744293949e158c0a98a690e9614b429889ed0a860fec39f8a21076a0a4c7cc473f9026385c05183770d571aac2204725851606cc31f87250e7e293c57283630a6e1d2437c87a10e623f7425e473f8ac618fc39f836303d2192c37986e50ea60bcc81d830c8bcf158c30085e68e7f290429b873f108f04dc63984bc8e7f14dc1aa836b0ca61e8439089cf14211c9631f815306aa0dac39f8a4f03d21c9239fc56302a60d647088dff1c06211c0a9835903be096c1aa83791c2e09d420489571f0d06ce14581b310521e745758755152d06ce17c828b10521cfc4f38a0f0e3e06ca39fc28b10522b1c57288f90a6e283c38f873f1a4e04c42ab4a0f8a6e367c3988a0e9a1b12d42bd9054958f18042f54ac18a6e23aa145cac713be0a2c5168363159e34345788ac09a1b07a42b1863f02a61fdc1aa83570c72096c3a589578a6211023fbc36b0e4b054c17983630fee39e412d85311f050a2e5638829158214dc567856313be255c145836b0d32096c220c60118e239042f3428b826e14dc17c863f0ca639e43d0873316860ff4554860118360a3c1458725088131ae81f878090b7216c68345eb8c7e21643a486f9202a1dac39e861f05122b22149cc6b0bd60a3c149485990b21dac3a7875f1a520a3c5644add8c7e34342b189f315ca0d8c56e4d0d9a160d8c39a90869a17325c32f4735992e1cd22b6c1370ad9234631f88d09a0f19246d48d2899ff1cb42724ce99ab61da2149c2931d2d326e252853f1936194a555c53f155532be2568a688b1712742c54c9785e61d7263ac7510e85316e63e811f00360c046ff4a359cca34a2333c01b106d110629b8ea50c020fec32a86670c421e8423b874f195e1102515ca3514561e4661787911845306e5648e410ca92c8e0f18314962714dc320862895e318fc6ed4ae98a6e31c242cc5630c3e0a2c14a885915912b8e3008f230aad2b766d88eac91b314dc29c88d8959b3ecc564c5630bcd2b166748dfe94d3054c3a5852d13da2af24f2cde11d71278e206908293bb0a5430f49cf87662eda4d0c20f19dd26767518fd4932b1bcc2b18d0a90c3054c4304983841e16924b9c1531a492346816865e90b7078c6f344a9894a14cc2548eac909f3fb42c648478036213a41cc487085920de087817e905f0b54779404f812a153a009c04f002620a60a989568f7b308c4f0472582f20c4a38ac09f092514661b5869889c7039408f44c58fa2155220ecf150aa90cde1fd8e2e85bb20bc32441b390b6349a030c46b0839004e00982f91c5a06cc19b806115ba2a344f2899f0c921e1c33282dc80c30cdc0d9801305f201842718ac509421312271c5371432126c53e4337836601845678aa115ca2bac4148537107106ce0d9833700260be47168519133a138c4f145198026343428c42dd85ba3e8a28cc2f91c5a27144c184e38c92180416e8ca0874718047c243378366004c17c8e2d00c22b044238a8f15be0e8c19b84e30bb618047e986670ed614e43908ad30c8a18ec24e84b7096a130c6db83a917e50cde56f8a8f00c22b0400982f91c5a26844f38ab1090a0ebc320860105ba3f4c41b876b0e2e1c843af843509860a4c31385e68367004c17c8e2d00c206cc28c87150e4a265419b88d08e4b0be425089dd0e6a1db43008e330c3a19241b584770f023dbc3908137176e273c29a44c58c921e0439084c48e2b14dc50c849b13861c544c0451980260be471680610e4a1ef44ec8aa30a3226523dec2f91c5a12844ee87350ec21db43d18dab0c021ef430f451987fa180416e85190c3d1c9629b849b00c228645ee8a688367004c17c8e2d03661c944f58851134a0e8c271860105ba176c30f866715aa19146dc863a8e4b004c17c8e2d0a6e3164392482980260be471689731052) (ReplayFast.packedGroup 6 0xabc15682e5050934de29b86529a6b01a47e14d25813a027c30b4d1b95f20bba685cf93170933ee318863301d532d61df8594996715d4658c3bd0b2917062e0863a995f149c29683ad0352028a650c57703f2165a64dcfeb0509325e0ce816095bf061456ac18101b6043a474cad511d22b7a635c4ef00f5316e010814f2119316625a83a6989f28945db8a389897121469d4c4792ae0612617c3bd095e135a5e8c6451f912f2e7fd827c978306bc1aa4297852e33ec5e8829119690a5e5e08289052e2f2a5e0cbc1051a32c260dcea917d614aa5f7c5750776165258fc10302a2060a414c5cb105219da423c151108d2c4e4148ff095f30b1416585f495e30b1413e471581221c52574c1d105052b765f78133024e2c9a56bc1a501c2046a569c1a702c12b460688118958b178c1324abd8212135c536c639062529a60489088949f190c7d84a45957a14b251dc46f07cd05260a4817f033e03aa519c4e101a928be206843e883712ec0a8841b145715bc296441b8a4e14a420d81511bc9289e0518a198a8a053429449f19b6e252c4f84a0f872a252a4f8c103062527b66a3859693c7165c31b85750aee0c544abc1030041252e17d82fd004123b6232849291d314e456948e582a214b2471cd9b0042041426948db80de11121a3c643068d2366475853f11c122b646c88e30a7e236a000c0390001225606e80df0c7520ce242883290c301a40c04431890e10c2423c4bb0a5120ce1d78d5c803315cc13985f50bfa210c423801902a63e0c1ab85310d6221844198c4f10a1006600c884784e615cc2fc85f508da210c423863300de392c20782ad2106141478d859309321122430c5fd02a63e0c2988e30803309cc2b985f90bea11b442184190032216c1ab814b01460b9415581770709216e1bb8af890b3052c1ab484786b20d4c0a5815306ee028c00c841906fe392a421c06905d60aaa414c6450b911fe633e86988fef312c58f83f3188d1ef619387a38652222a27ec50301fe13f23cec5631d5d1e460a9852c8e7f0a5c032472d872a0fa2395c5630bc91c766e882568bd714fc855458b85260c42219c6011942192213ac3b504e90a2e3a78fd484eb0ecc53a41bd876a0ecc53641b38bfe17aa009c1b3037a004c573833111d906f60d9801304ea06f417c853284eb09d400981bd036614ca13ad08f086609d40de81b300260a2c38e85370656126c50545338656412a145c43304ea0a2a219c1b3002610cc0de853315a2151c2c5471d865628ea2c5c50d18b631841958a33022a22a2299c4330517004c0d981bd05160cc450c88d28867004c0d981bd02a60d541b588290656289c3c88a3285170cc447241bd802606cc0de8a490366004c19488f4837b0be421941b3837a0be414581b31f5629120d9c58b06560a2c0de82f9148e18e40d989eb05e214ca0d9c1b30656162e14581bd05f21cb2145c58b0656162c145832911f1162e0de82f90516150e2c58a4e8a4331ac324428b8a86148414581bd05f22b1c7df89b280c3018480146e38662227a290c153037a18e429683fb0a4232cc29885630c023a9a290c5210a870cac1454521837a0be431c8a691abe3f04145c521051606cc0de82f10c7214cc4f3853718b22732299c5630c7e410a290c1bd05f20a2c52089b915e2180442c428b8a4206cc0de82f906020bfc17886391eea054c29685310a8a150c14580ed0e3a0fec29886e30ff2008420689cd0a66274a371c1e906c60c343ce86e28e3b0fec2b1873f14422844299c3b1090a1c72290c563037a0bc431c863f14d214844f089e70a6612943bb872b1c2a226a290c63f037a0bc417c8563036618e45349043146e290429984a50eee1cac70a88ae8517135c0c1843b1f1d06f6145832b03790a2e145852103791e763a98d288ebb191431d87358af63d62355c57d042e17320dec6ab051606f419888ee837b06f4145872d958e26d2392c15306a906f60de86aa8e3f0ee426b46ab851610cc5234683878618ae00f820689cb37d42724433a11e06ca179c62b0a390a2e14582f3086641d431f90668c170cc444945e1836235b2145c2f3051610cc2c5c331115910ce2198fbf05e510ce2f0843304ea0bcc7d485e1086609d4179858b066222522f0c28b086609d4452833105e5130615b80b70dad10ce179828b086632bc1958d5f1f8228fa219c2f3051610cc19584c08b1707a468344c19abe28fc2b18a23145e127c31f8c710f421e8c3bb872d209d10ce179828b02a60d541ac832b02a6096c1b58a2b0866192225ec381106d10ce3c0877f0ebe367c2dc865307f635ba179c28b036610cc17984ab0c7e14dc260858b026e17840f483630cbe1e3c39b84bd0a39178629b89f30ac6178412d835306d6194c3d087a50e6619945a185e31fa627322f0c5370881162e31f835506b22b141b5825b0c8a194c73c87a106c61d7c4f989f10c162b22260c4ab0a6e293c26081370b16096c1a9836b0ca61e843d287330cca2d0c2f18fd31421162e29b85e08983293c1aa8359158a0dac12d86452062306a179c43303660a2c31f8683026e1aac2608ad913c2158c17981e906c6197c2c587748d5714dc51b8c9b06d60d4c12d85e08d0714dc31f835506b20dac12d86530f421e8c3a485e106c627cc4f08563094a325a2f0ca4f0ac61102260c515094a))) (q (q (ReplayFast.packedGroup 6 0x6640ca818f17162e341e38b8ea13711fc84cc5b1174d424e0d785ef1fe714b42a84fe786462e4a7ddc5df0509003600682129e1f00ec06180a2857b016c15e8e769dbb0ad415d8b971dba2e52668c59f0c3131ee233854e96e739840104711816a1c4437e8ba3174a08345cb8b73030e062c0c48b8b171a13b463d4711816a06c41c68039089a017401d820d172e334478787111cee06340c7818b03122e645d28b8b171a113430d8ba90d6232342ef84050a2a06147f34f3b88e6185a787c44d071a39d41eb859f1ba2186c04980950c322ea26fdc79b17512dce226805d1bf62e4402a82470c362e4c5d4831f16e62e642cf879a8dfb1bf404a8dd099a30ac415982b505722e545c98ba903ae091c7dd46fd9e6e2e3c0c7805d174e08345cb80b5089e01546fd8227048e186c5c88b931752072418f8f0f1e762e6205bcf3700722e5c05b8237004e012433486fd1fe62e4c15a9075175211cc2368ba5173e33441408199032a136c5c58c7d17193fce79b8b97016e08dc01380490cd21bf4849859f20c22ea4239846d174a2e7c14084e11fe62e2a84bc2891729424e7658b9f08da422a847c11d1715422e30d8ba8a113186c5d05087816201227a9c37d17313cde1f983cd9ba62bf20ddc05b1e6d001609a83cd0d5e0c8c0dd8b8b02c60c7c5cc800500b601645ca8b8d01c2333a002c70d0f1a19a40028f52845308a41188ba717222bf430d866d174141d605b82c3046241ce1f98bfa9f5310dc7d4506986462e2a833cb9907022e3a831c2371721418630d8b96a0bf06ac09084ed174541763268b98995713c45d14c298c9a2e922d3c5ad0b4d303e034818489eb13d45b483f31ab913d61f783f116f9139e27784e70c7513ce27984f51c55224e4498222966b2cd40968c289127184c12c40f79126303c48780f71211303e07980f51361224e449886701f62232604ccab181110a682e8c0f08522e8282ec42b084a2e7a828c2330099413e22f878aa0970e5c1e24cad995a08e45a4504783c63d32821c0e702b12dae1f983ef16d541062559054a07708042cb50398cfe11125fac4890ab905960b28bf4990302dc6404ecf8c7e3b3a81ac6330c6e171a7b8c6331ee140c600f801d06053d261df8f4916f53e6600e84b90a5a3e64293502fa0c23ae242ec449088a0ea41fd885ca05b00840ab908ca03309cc7a682ad017b02f403950158aee07e45bd500f86ce1d220dfc553031e06fa803c8f10912233a802c60119f9400e2e885d492db0cbc4b64ffb80de233a723ce470b0d1bee37e86fa9ff322bc0f488f4929b253407b89269fe7046c7f8c01b044933f61b7836119f928d651a8c0a9fdb15e42fa4db185b636c2779cef30ba13fae1698e37043a07641884fe589d219da779c2d31de53f8644a80209ebb14b47ae85269fbb09bc1ac4f3388223e1a5e0c1a9178130ae0c88189032a30aa0f6c0af0566072c0138289046e0b8c79981ec9fb73ec411b8ebc9faf14dc3274fd5a0c23aea1a1c36f05ee0d0a7e9c0db01be14a26abc2d11aad3f26654813118393f1e32286ab1e2600827c4c2d304392fee22e8f8887d7118c1f54bf597462fd40b38bfa9f63009c7d84fc5804e011a7e1c2d70c2d3f060958135164d3efe11883cc84ef183c13b85f49f7b33e413e4051834e0d3c0284c0d98320fcc6064fbb8b62087a7d9c6dd05c53af675e82e29f6308dc0224fab81ca04727d4c461208d3e9e1fd85269f47018c44d4be987e62fa27cdc2f706893e660d481589f2706b40904c8183960a246404f8f972e2e447378b949f0b00741e1493b803e00741818e609147229c29c88a2927324ec29b89389f0711842234f7f83ae0b3410e4f79812237427acc469073a3c122b7c3970add3d0e22f84530aa9165e2b885969e7f0ba41544f319d220942303c6070a76193a791c0d9023d3c6e16a82229e2b06ac0904f138af60f842e64ed18c7218cc2804ec98c020a2c6944ec7890e0ec4759c61d1bd6161a756c3b31d5741842c64ea798623a8618f8e5492a7366c268487192a60cc443844c188a2066c2604e8d863e16922cbc5d30b2d398e20b85269cab3ebc7328c3c9c830d843a44e2f816e114436b4db18ac61d4c3ad8db10b11389e7eb85e4932b18fc4ca4e21836e0d8433d427984f209ac00940c9833a03247344e1d833a056270dc0331d911a4e71582208d1b073c10e41018d261a340804e15859a028a140c455071a0f520efc28104fa077c2f94e118bde3e5a21cc0bf087201ca705c5730be92676245899c966715e435a484189162cca272c51109c9201e0a9901889cb026c04b854f008200fc01e8841100e35dc6788c6109be1392420c7b70a72201e403832b108137e617b8ec69beb0fec2f94c378bfa38c2272cc370ca60c8c2724de187e235823dac5390f6930de01f803d06420c7c61b4ddb987a0d9c6f04db58bfa38ca091c12502462cda428c36718051ede42883310f6d350e24f8d429b632b240f1825b055136ae7a4859a9b531ad4139905a9b4b01bc223479f8c864012381c2a10f3d1b061fa8029008d0f36360866f008a0014109400f82521c0c1f986970ee2003c00183cc81ab016406a4c258aaa30943294da18c7e1d226bdc2eb05ca028a6b7ce07021935b60fe83109ab70bf41894d5781923a326a3c1e30b1934fe0fe8de69a77) (ReplayFast.packedGroup 6 0x1a2438383f30086071a108c039016a1a2438383f30086167c0e3c21707b22e2c0d6c4db024106ae05a837d171e063c72681be827f0b1c12282ef050e17f435e83cb08d606845cf8ecb0dfe1aec38781ad0b6a06ac5ca82bf0bc61df4330826706760dc409f8b99171a148c77941ab88d62e7c76587070ce60fcc05a82a11722009c0d541ad9a06087c0d2cb95038e0afc56241a1816a010c2cf81a115fa0fcc0d28b93058e09144cb8d031d82087c1778b91172a11cc23581c7050e009c5d48b9f057e178c13286cb1cfe06ae11c8048834b010c2d18ba908e60b2c051803d20d106860218dd3171e1c445cf846b1daa3c3c5c982cb0b462ea206acb93008f16dc5d34043879a011c15e8ba1016a06ac5ce80431726027c1fa8ba317362e9c2a587951e5e16bc26d84f1174a2ea45c5835b209e0b0c19280d51732069c5c64047857a2e84023844d173e11445d281ab173a3f945d14047879a010c5c9804700b22e340d281a71f8a2e2a023cba7035a2e3c15e8ba1016a06ac5ce80431726027c0238ba90b5e152c5cd821105820aec5cc8b95035e06847b68ba50d8210a42a9848e84230af45d080b50422010c5c981871dad011e15e8ba1016a08440d58b9d00862e4c01b8187013e413c1618e771cce39fc11686c1008e2e445cd8003072a164c1f28ec509b62f1438084f1171506b60218b93033e41a205ac0b1016a06b2108c211079b3de457e42118b3e06ac5ce80431726061c04f821107ce2cc41ca8b9f1736017401482331c3508460218211172506ae0218b93079a2e2c0d58b9905820af45d0819f171e02d47bc8afd07e6113c36d85a30d1a2ea236dc2331e191a3604f809d19a10f360218fe686b7116c5ce845f08ae2ea45cf839d0271090e1508066834306840d58b8f02522e2a08bccf90509010e08b8043171e374c0cf8c2915f9010e08b804303620d6c57e824302562e2c0d5838486b704d408bc043022e430215ec09f0122126208bc11704c702cc05781ad879a2e3a08bc35b0d2206b436d8e7f04c62bf415e811717390af66e982db0d1a0e1208bc043057a170c5d4811718f50af604f809d044a007c1f341ad85b6010c63f82bd035a2e740ce8b9104b216dc23f8b9505663b0a0d6c2bd06b61a440218c7f0d1a2e6415b82e3033a0b6c0218b9104b20a241908b95171611fc0d685b121722e92346c1870356069c0d78b8b191e3d2c5d2435b8cd2098c57e82bda16e010a131c043174e09141208b97172202bc7d8419d84822e9a08cc245174d010e02190c915f9010e021819f171e04d408c8043033e2e3c05681a5171a06ac5cc8c7f0122027402286690ce23a1436e821d1efe071c0e78b9517223bb41318bcd172d046604e80270d1a2e42021c0911cb62e2c57e811900862e2a08cc12d171e06845cc81a3174a046485990b882332e3c0d08b99033a2e3463f81d903ae2e541ad833f10f1010e57e8c7f015a04a40218ba92166073c0eb8b91172a009c02286690ce21a4436e811917323bb47aa4119830e069c15e8c8f0231010e0218c7f844e024472d8c7ea193024472d50c788ba2ea263dcb8b035606b463d4c7f95fa027410e81cf18fd42ce04e9099043d3d565d38f55172d413e09a8b8f033e30a60968b8a8f1704d45c7421789c20f6208bc227042e06845c78117025242dc57e42179732085c5c781a31851085e0d88ba7048a0e1208bc1a7171a016485b8afd209e085c08b878a842f06bc5d2845f034e2e3402c8187013e027457e80ad209e28cc10b8b9ca09f0ae486040438122027410e8f7f0446073c5ca8b9100b60afc7c8811700862bf27c8c32117313d5604885b10dde340c1564c7b98522e62534c2a105dd1e2e0e78b908cb706c471a8384842f016406a879709b600a43ca8b9a822f06840d78b8f209e2e92021c2171cb5005e0eb8b9500b6073c5c882171716432416984e1174a06bc26d81c70b3e010c15e8ba908ba005c32d8b9f022e2e8464a80cb171e2e5c11b878a8cb7075c0ec82d3035e29a42928f54802f2e445c584e1174a071c00b80a308ca11ac5d08b9f2166045e1c68039004e3b2c33086ff022e196a15ed09903ae2e540e78b9109b6007c00b90c7173a13845d284730d6206bc15e8f9118f60332864c1d7172a073c5c884db003e005c15f8ba9218a1ac45d284e1173a170c863c4711e09431615f8ba905662e5c84c82bca17f265c63fc23917211a2e063868a837f02c40df40b7844e0b5423b8247048a09042d88afd172e125c5c8802718fe2e741f990870cde1abc85f809f016e11cc5c78ba5037f04d40df50bf85aa186263fc0270b6211dc238854b217e2e6c2ef83f5210e19a474286f718fe2e547b68b9f085211341c58400a187186c860cba7048a2e5a85fc2d508e2185285ec24320c142ee1908b8aa17319345d450b7848e2e9a85ac227046242ce72d8afca15f2e4c7e2c32517313d661248ba49bf70a9c144823712b913ce24c8ba08427072c15d822d04250af60658ba101260c8c5c982bd09e6089215ec3231726024c15e8b9d1eb2089215ec0c7171e030c57e81290316016c01980cb174202941f9800f09c23f145d286691cfe1c3415e82bf1bf62e627acc01f012a0f9a279c44d089e11445cf8b9d174a13cc7ac50ab8252428e08d8b8aa13f0acc1448fdaa11f136c270908e878f)) (q (ReplayFast.packedGroup 6 0x3f9c0048b8b015a0b4c7c840ad9fe2006c00882d3043a03845cb813700220b4c06a80091716064402c8037173a00d40419099175202b485b845d04822bf43868b910cd204b47d840e18036046436440d5806e002400d826306e22e5c05682450d9100460088b98815b33ec81a85c70c6a03aa01bc03701aa021e0049068806f00741f380091716006c05082251fcd004685d8009801200445d482d517260b5c0c44011801200445cb82c717260b240c4401181ca038c00d8011172600dc5ce808704ca0882043c037173a00445c980090142007410c83e6806f033c0708b8d001200445c982d317320b345ca833f02fa098c02c8083006e2bf4019845d0d0a397c0a3851505b6186c3268ba1070a37045d24037801200445c982d31ba6287a008c009012642d41318087174a117c0be803701c22e3402c80831cee39d43438e43008602b45ce85a31e1200440d683da815b002405080431956120a043c01d015a114c22e8ba1010e2e72056c03704c605f400480e1171a016407280e3010600743438e43015a062618f8b98815b02841678b95039a3c240568b9c82fb0024050809301c22e3407280e3003a00540ca818903262e945c78b990d62374c66482d317522bf45cb8b93015a2e7483a84f2815b13dc5d38de91e09002600a8043015a028c0048b8f192a06d45d4868b20c100260da8ba9057e0022043c4f70d0100260708b8d031202b40048b9d003a2bdc0438b93006e03845c680590106005402180ad014602943428e5f00122e741068b9f02fa0bac5cc80e501c6033c00e81bb172a0dec19d81470a2a10842f8863b09f62e9c2d98f04801306d45d4817d002a010c05680a3014a0bac5cc8087172600dc0708b8d00b2020c06785a308ba08a45c781890d0a417c004878d1cbe2e9400883db0a7e3ca40a34229814a374c64a8f3717f62bf2106c1b51752116400a8043015a028c05282eb1732021c5c9803701c22e3402c80e30106033c1148b9d041a37f41bd8ba50676065472b8eee841b06d45d4845907f6005402180ad014602941758b99010e2e4c0708b8d01ca020c067820d1fe62e92114c015008602b405180a505d62e640438b9301c22e3404180cf08aa100c106c03700b206543428e5f06f60cec777417d808602b40438b93036a2ea41148b971e1e05f20dac0e301ca02b45d385a70c3102b60568227010e2e4c04a8e5b02fb08cc57e40ad810e2e4c0568243172a112c01b80e1171a0164072808302fa2e74237846908e22e942978b9f1752065428b85e30d120f5c389899f079a2f5451f832b15c905f60be8ba1010e2e4c0568243172a0734225803701c22e3402c8083019e2bd40da8ba908e611b45d28b9f032a076c3428e770f1a397c73a85a11dde0a0419e834109ba1dd20dac1cd089603845c680831e12168c36281bb0e0e065425b8ba5071a11ac5cf417d815a090c5ca844b012a0bac5cc8087172603845c6808308c611f42328b9d17522e942d18195037502b61758b99010e038407280b506e22e8423284610a5e05f457e80af015a2e5c1be8b8e82fb2e3405a8ba108c22e7c2328ba50a2e118c5d48dd3171e05f40598b97036a08342e541b59ba62e3c5c980b51742118c5ce85a3129e06d447342438896021c5c980e1171a020c121819503122e945c7847308de11946e98ba9173a2e8457e85a31e6e1b6a121c44b05d62e640438b93006e03845c6805901061a143438e770d12397c7218e750e26090c5d4848f08d211845ce8ba10b4612dc0088f0904520dfc5cb44b7812a1d9c6e88afc891f03845c680590106112c0438b93006e1a1472f86890e26090c1758b99019e006c5cf83d7050a0cec7778403a0be2e921ebcb9f1752112c02c8083006e1a243898e771cea177c59683cd0a2e2e942378465173a2e842d1838d07ae121c20043cd8896007420284030716108c1e18b9a8487112c067801b08e211cc2368b9d174a2e7c28b8eef071a090a1e5c52908410dc600a8043014a02d4051846717410bae043831f17250afe07180e1003a117c229845d174a2e845ce8dfd0d01099e1aa828484cb16f42e2863a8487101419d8fba810f0394071801b044a010c09086450c7616ac5d3408381060ac400d808717520ae45cb81190439021e04182b10036021c11241db87e61bf457e4087a132020a042c5bb0b81020e1588b9305862ea4041861717260aec5ca82c1173202141a7801d002a420c04182c31752006c02185ed010e2e940ed84b71f9613e407541dba12612ec2a8408797260aec5ca82c3175217bc5cf85df05822e64042834f171a0cec15a8b97010600546648b8f03b62e840458087019e00742a985171dde1a8438986f5080a15041c684db154e2e72042cb93056a2e5c02182b101060b045cc801501460aec5ca801b05d6384a041cb9305822e64158804306f60b0c5d4846d173e11c45ce838d08e62e9400a82bb172a0ad45cb82c11732022c0428083019e007419d9083069e2e3428b8eef0d3a1a8438984050bbe3da45c881c90cba009c57e820d174d076e1618ba90086119c76e41d9848607640ed84e71745090e00f83e8842f0b1412141c788ba00e415f805b038e066c108c1ab1731071e1f980b508ba00e415f805b0e1a19a410881c70b462e4c4cb8b91004e42fc02441c780b60afc22e8039016a) (ReplayFast.packedGroup 6 0x2dc5d440358022422c021847101d500465cb8ba7006a02d45c982c70b6e004205ac0cf15fa08cc05a8b9101aa2e545cb80e1023200d2070c2bb00b603845d08b97006a033c57e8033089611bc18f82111749035606a80fd172d02d60708ba1172e00d402080e5019e2bf402180b481ab03845d08b97006a01040728ba7019e2bf40218227049609145c88b93016b02d43348e5d04263c2c5ca8ba908e23b6205ac0cf15fa02d400380431d7e04b406a8ba281c32e5c6e18035806a126401a8b9d01ca010c5d080e9173e04fc5ca8ed91daa2e4c01e8b8b019e2bf476587070ce60fcc05a80e10cc20b045cc837d161a4142070c18b032e038209fc0e9173e2e745d08035008604fc76a8b92827f03940678afd1d961c1472182330cc503a65d0803500863b545c98b9d01ca03a45d4813f1c222e5209fc44f019e2bf41f980b505761b6a07ec2c514d103a60678afd058608cc0678afd016a41ca01ac035019e2bf411c8233172238d45c9403581ca2e740678afd006a2e8405a83f301d211b45cf8ecb0e0e19cc02683830f1503a65ce80cf15fa039401a8ba101d22ea409f8b9f08d62e940e38b95028e0a845c8802701fa0e0c3378b8f0d5e06fa0a3c0a105dd04fe2258b9d01ca033c57e803517420fcc05a8f250cb22ea47848b93174e0fec09f8474806b0394074844b0142026c5d380cf15fa010c0008ee708c22ea41778ba5173e00d4014802717362e4409cc5930bb900d61438035172604e45c88217172a178c36141399e161acc09c4035871a00d41ed86ff0d761b247bf81a4806b138401a4139850e07240f885850bb903a6050809b174e033c57e8043044e092c1228b911726009c0748ba91e161b1472e87070cd203f45d08ee708c22e945cf877b19b600d601a8b8a81fb0fcc84340e9819e2bf40138007008600042398ba1174a423c23c40e581ca03a45ce40e58b3e03945d08f351b8a2cc422340e5819e2bf45d380fd04962e44013822701ca2e4c2cf8139089611a42388b9f1752051c5cd839507d22e8c2789068828f11dc1fa84290716421c2ff86690dee100209cc0e517260466021831f17320b2407540e981ca2e4c07e82e701d22e840678afd174e092c5c88027044e0fcc0d09087174a19bc357831f037e038206ac0d5171503fe8558b8e81fb03945c9859f174e03f437782ef1752028416285a3173a152c5cd85d716621a6c07f8ba1088e3cd207fc0cf15fa0fd454e40fd81ca2e4c17280e917420a1c2cf8ba7019e2bf42eb858501fa2e742d183f3175203fc5c882a10a0a1844236869a81ff08b40e48027210e07c435c867081fb167c0728b9301d22e840218b3101d611bc07e8471175103f65d28b9f089a01740678afd00660b0c0d5905c81d7010405140e9808600045d485a30ef22e72072c59f174e091416389971a060ab417740cf819e2e9a06ac4f10239033e0568b8b00aa091c7f340c9894e0e12056c0070086046a045c44f07de3c5a044c199214500e65d4846d173e11cc5d281db071a017401c80b50896001c02181d7172a0acc1e38e771cea423c1ea401180222e9a043cc791745020e84f8b94810315cc2cd40058b5e152c09c85d50742166a000c081174e119c23b8b53192a03140418ba3172e2e3c57e8b9306462e2c15a823b006604d41318007008603fc08e8ba509b613c41ad818f173a0014000859f07e2176c2ea8b9b0b260942041c0930b621862040c467006f032c24c4035800e010c26d811c802b10dc2494011848a076410f40098022010c00482cb1dcd004601f8fe680132e3c5cb83231726002457e81290102022c32d8ba7172216c47ed847f212d00265c78afd06462e4c22580091ea22e7c22a8b9d0b863c72004c0430012323c5c68f290112112c2a78f6b09b6145434a877080130b5416b90ae800f00dc5ce80ad171a001c22d8455174a3d445cf400780122e2c7f38011174a001c1668b9505aa2ea402d8083058e2e5c1318009171600d41698b99032e1a2438980870142033c0218015171e3a1c06a4087815a2e3401b8b9d0a2a14943be8b9e802b001c16382d51752024c0088ba5015a2e346e4906102a237045d04007815a2e3407480e700360394003801500222e940438037173a006c0648afd07e603ac2cf83d90e0e19cc10e8037173a0fcc0048b8b044e04b402640eb8036430c10f400780122e2c08a8015015a2e3407480e70036001c57e80c901cb2ea404282248193006c85e821c800f00dc5ce80091716136c00a8011174a021c041801b0192001c0c5819720cd03260088ba5015a2e34021805d173e11ac2928548800f00d434487970e0e001c112859f0ecd00560088ba5010e02b45c68037173a00245c580350106007400a801b00862e841f68465171e028c0c580c515fa04a406484db0a9214542928b9f00ba0e3475887970e1e00a401383ff17362e4421180fd174d03260088ba5015a2e3401b8b9d00122e2c04180cf0e02000402e83f1173e2e6c2928dbc810f005402180a5016a028c2328ba08023006c0438b9300220b4c10e80c904c64302064c0ad171a004400d808717260b4c11280e901ce02142538b9500b62ea42cf821d00122e2c0cc8037173a138401a8083019e0054380868921861c1c5d0877b173e04ac0648b8e81c33d4c5c740d582561c02056c0091716))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb65408539150d0fa61cb843b07850f6e1a7809101262b4c5e580db181d0f6616885ef0cf9035627a80d51aa10686317863703410f5e591858c87ab155419b851a879b14e461243c7822a31721c6c36f1fd10df629c836f1cf10dc629b8c248347180c13140e9834603a21b6c64115f50d6e2508d270ada14721a9c57116f504fe320813e86830d9c32f433f85ee342206ac0d51ae50c36174902885e708a423f835285d7122c6c942c98c02180c57742bf881a0eec223418d831e063463642bb995e1054513429f86ce018c6d3829e8567054c7ef42a78c7e190453d428b81c60c0a144c60105163ae2140c5f90be60b4430c426399d218720e6c4cf0399090e818807a8463140c06c84fc83c309ec0f0422d899e381c087422b85ea0d74186422985a60892111c639095e12c46db8081099a0c5210bc603042d087e29b8e28843712cc5af42178ede1952109c12903163662108c4ed1f2500462b9801501023a6c0e882a3002108362d88f1a83e31e84375873305e60d120edc041141d0766320884a82b305640af81a90a4d075e5b3842716c906fe5d58c48836b06d40df8990839b3ff41e241c980f60f920e3c01b021906fe4c581b5075e26120ddc1030e6906d67b2898a835b31c47328eb88357037c7fa41a581b6056a05dc0bb00e5068603d83e8833b30dc2e841998bf20ab42368efa832f32b4119822b1675065600f827d05060b447a741938b0200520c8c01b040d06263cc859882fb166431b8314828f15ec1f085c6827f03d457d4119803a042a07fc9eb0912274a07ec0fd17da04cc59240fd824e04b458a40eb8a2202b2074cdef0a9d0396056817515b903860cd8e2e81ab13d41fa8b6e819f15e42b985d4819b224419889cc816f158475940b581960922056cfc11669022617e8103101d021e1b380632055020e2ff861c809b0ea41fd8da4809318cc318810909ae0c54023c3a91a8d011612f8d1680870d7c4fe4039893e0ed42614035835e153a019c2730bf100a674d83b9002f00842c0827b002b10442fc401180e2024c05f8e0d04fd003e0108d9b0e3d003621f8447017e01c2004c1ff0b2d001e308861908da17e2001c40b07a500060218b93015a2e2c0018011000238d45c890c5172a0bb47bf4001819e001c0018011172e033415c8000800f000c00880c7172e0acc5ca82b917520ad484d8b92800702b45c58011000e00240018017192900260148b97019e2bf4118800f1725000e00380cf005200440668009173e2e3c00a8b9d015a2e2c57e80331726000c33486911cba19dc59884db0b3e00343b84009815a2e2c067845908ae0022001cb8f00662e4c0568b8b019e2bf40948029002203345cb8007002a2e740528045006a000c5cd8dc51eae167c26d8fbf0d2e1dc2019c007002a2e74008809300662e446738ba6806702b45c580cf15fa04a40148b97002202940418007002a2e74023847e801f00a45cb8007019e2bf400790628053001c0568b8b0022032c5d080179fce00545ce845108a62e945d485c3010d00560568b8b0022033c227845d08b62e8464a8009975200245d2400f839e00440498227043e2e9c67385b1218e2e72003c04900862e4c0038227015a2e2c00880a50126033c57e821d044638dc5c88237172e2e9c06580c70b6e2e845c78b9d002e003a003c0ad1716033c57e812d015a2e2c0198015002200cc0568b8b03222e340248043172601340148b97014a033c57e800700722e5484f8b91033a38da01cc1c3199d00ce02480431726013400880a5019e2bf401980391c790136008800700b601645ca8b8d03ae333c63b8381181d010e0569068805302b45c58011018e2e3c0c580cb1742029404a80cf15fa00cc3868e3d0cd2000c014804d0e022e6c1f984db0f2a2e7201cc0271722073c0088093007100d60678afd0052004405280cf15fa001c0218035008a325407f4049973202b485d4039833a087201ac02907ea421a00ac18b171d00460038043214600447f3400180022ea2008c03505aa2ea40089089174e00d41668b9505aa2ea40088015173a16dc5988b9f0bc600e41208f7280732e5413180cf15fa2e4411b8e6e802b00d416682d5009200545cf8fa9072e10dc70583c2802b00d41668b9505aa2ea4008826305b6178c00a822704823e3a00ac035059a2e5416a8ba90bc60054008826305b600e47b98f8e809300d41668b95056200440678afd173600a41f8808904c6033c57e8227048201245c8867105123eca044c0cf15fa2e6c1f88015006a0b345ca801105b63dcc6fd8b90802b00d416a8ba908ba0b341698b990562028401f801104c6033c57e859f0b6a16ac10c821b01122e7c00a8b9b00520e241f8803908f502265d4845d172a016c16d80cf15fa0fec2f185fb0072261c1f88b9b01122e44153828912c5022613180cf15fa00cc003859316e6082410382f9050e25f41b686d68073033c11d8afc806b00fc0218035174239a45cf808900722e72044c035174200fc0218ee8807300d45d08f59006a2e840088007008600045d4808905720e3422a805d04c6033c57e8033000e010c73b8e750072423c1ed40398572098c02e80cf15fa00cc34487130bfe12442118400806b2e9c00880350b62422a01ac035173a004416d804320c202d410f80391d8102d600882db20c2) (ReplayFast.packedGroup 6 0x1502111c03b04450aee01d82ba831300ec0c441ab807606aa39ac03b0e691d7601d875c837700ec0dd47ab807639a23d4c03b16e5003e01d800e8f3700ec816479980761e623cbc03b12a51e5601d8fc68f1b00ec6ab478b8076368a3bec03b1af51dee01d8c5a889700ec22547758076278a3b8c03b1db51dbe01d8c468ecf00ec4f8472f8076216a389c03b11c51c4601d894a852700ec149470d8076420a383c03b21191c1601d872e8e0300ec77a46ff80763242251c03b09451bf601d8db68df700ec6dc40a38076028a010c03b00411bde01d8d9a81973ae469483a903c6032a37ac49107921bbe53a82750dde2a5a370c411207a3832204c06f0f021b843a78bff093a189c1d485270b122c0420481e3006e0aba377c4891ab91b7619586e2861301bc6d2818307f60c22156c06f05591b6e3328db10c3d032e5808da510aa032c80840178772005a361c27320b600ca014c03b00511afe40387908d1718e43c8434f8d160d3c5dd46b988e63c02345c411002a17dc2bc879a80a32d7c799863508220054028852a84eb29fc13a8a9a8b1700ec32a8e630041005e01d83c31776055c00b41438076050a2a6c03b0b15139619589f489271f4483d42dd992e061216cc3b909a105761a7815c83af00ec4ab40eb83ae2c0a04dc3f119b900f65948135185900ee01d803d05b6026c3d98b1b05b9026e198803b8d8600ec3e0803d07061afa01dc82d01d600f404d8109006e00ea075c03d013603ac3e082d9105a1edc01b884081d703ac198803d05d21eb442887a885b30e0c01e413d825604f2161c12d02562cda053c2c3014d03ae35c80eb0fc502660769080812f080c4f6403d9e2200f2020c203055d00fe1bd8384807b00fc35c8041007a025c25582d9013203ae19887aa81330c5c10081e309ae0ea41988eab0f71025e020803f0a2213943458312811f0d84601403d808220b401dc7b7007a00ec3e0848b01f901063db803f012e023c020882d0f821b0c08481c51081010601f804101d6026416cc33106561ec204cc099012e023c08481c5070a0dac1bd82f90f6e0cc458d86db184a324c82040eb86621eca020c03f0082139404b808f007a00ec08481c501d61eca020c7b7007e026c04b808f007a00ec2728109038a144405687b50a9e2c6c6c2403f8d72010401f803b0dba1bbc07682d90a12124c06a8f6707522cac128854d0fbd124e4108d4310450b6636e86ef01da1ae401f803b05b2124c3ee882104ae094410081e31656209c32485211a0e1e0440f882b0e423834693882489271bbc16c8041007a00ec28980d51ece2cac188863909251bbe35c8041007e00f401d851315ba1eac3d9825704a22cac06a46dd808200ec416803f0d721f8c128825716561aee28980d48d731edc197882d0136023c24c848b0d720dfc36e8233063e1aea36ec03f007a30cc1908cd28d731ae401f803b199608cc5aa444f8bb616521e7c44f079d1b6e3e08fe90f751b1e084868b0d8d1b2e29b835a8d7300fc01d823b0d711b1624f87548d8741f440946c18212135a26cc10909b11afe01e803b0a2602b235ec20104a11aee01f803d00762cf41918b1c8d7308bc5a246b39ad61fda358c321063e30e22a9c55319ad1abe587863516bd1a860e188608d3b18e432a827b06b11a5e195891a8d2b244c4db8367124919c63388b7f1bc235d2348ccc704662d422e6c6370c6618e42e6882f20691a362ee85cc8d1718e426946898482400a343c35f06c2242a342c5f30bf20b447de4679859e123a339c3b11d5519c66a98b6b16e119a6245848914a1198e19789768b5716ac30e40f581ea30ea330d00b1f9516d644a84cd1c4915b609d8346876f357c2da8a3887132b6c5db8ac2847f073c11f856c811735946bc83ef1b0d00be215802f07de0e2404586fb076d197631f86411595196e6cd84d6889b0164226465995ce2bb47528ae08cab12ec25c8020837f2eac0df8bad0856315a326c57309e60a022ffc03308da1ad22f8c2db208d17be1b0835d124d17b623f82508bcb144482945c98b0209c42fa45c784e60aaa2e2c1fd062d17060d3834d208516ee5388aa507662ad2053c0a717f516d629f8a308b5710942f241419c1a05045af45a19ad234042f18d5889eb13d46ea456d9cb6024c10e4553864631122a8c03b1fc1152e62f828d864633ba0b4c3671379034e4dc8329113500ae01580ab051a034c0b486788a9309cc70545418c7212bc25882930d8d14be31986370b91149603884448a471584757451d88220f4a28dc5db0d59145631f89e48a03122c50844f98912188a27bc55f0eed1066236841889eb28ec76944f38c1e0f4a088ce07022103ee0538d2081e703ec4a680f501e628b207dc8d710ea03ec45744ed97fa048c61644dd826e3a3a261ce911b7e111225bc47f044a0b5470544938c66140a134c4ed04d23052234c4ff0a020e742348dec891f18cc31c8116890724bc491892f06c227f223ec0e702bd11ee1b78e9488f30dbc329447586ba1d22235c32b0a85117e2448d9688bb122c2438aac88b710347cc441b8036106a22cc3631eed051e322814688af0a8c7b042778afa09da22ac6451e25114e2368e1088a300fc70a40bb82f602ea226c45b1465112e2598cae88070d9435f42df88ba0b7a200c32b0f790ffe1ca839f09ad)) (q (ReplayFast.packedGroup 6 0x242e692837a91cf044c00048e38d3a242c1b1891a8ff302741bc87f883e3268c4be890703e2267a430c36106be23ea42dc3672039212e04982190e3921061de8712905f2254086482b896207d2412ce71206d20860378fd083eb07d401047298a623e9a382c0df021d1bd62ba857706811b8e43d87dd12fd1b866468b5282cf2f8c6448167194d0b7e45682de8dbb01cc15546db8b3a0eec38242df991235dc6c08cf11a6234546c78c2b05bd13d62ba84f48d2f0e4c2214171826e0d9c0b8466999f20aa2331c36b1769194e2558506829b07040a68e9c8be312cc50c41df83be17da1dbc4ad1eb90cd64568335076d013e048804e8bd712b431d45c981b6057a1a0c107004104fe24f813e8377041401040e59bbe0be418881f31a7e06ac072875d037615e408384e481cb06ac82a40cd8dba03942e486490c7a1e0c06683411049172632480491bbe04242e48de703c620843c0874f0b12189c6a28dde8b930cc445e4555896a1d72272c2f90622380c6ef84c381b60432072c8210092039441080490aaa01242f585df09ca18f437986650656280c504848920f62afc2fe84c289cb208402484e501cb172423580e520fd172669f8de703c6341c197898689cb208427280488aab19242f585550b9220aa272c4e50bd61a5c1b286e289cb13942f5882b0aaa19222f5cd3f104517261398c831666183430783910e5e103c3c545558f0e19943c0874f0c0630f42f8861e8a7f180483d45218e5e1e2a272c2731666210c306860f0e5e216405144c3941a11ee59985428813150426941f186c20dbc69b8537027607c21c3c35f1b4105be60a84b302de0e1a1f6c4170be50f5e1f685370a7e2a0a0b7c51315ae11a2065c06f0301012606580491536297c31f816f12820d840a08a8f037a1be20b7c04902de0f5650883498652232a0dec36f1b3e1ba43298531037a3e6a0b7c0cb0092297c0b78a9b06de0424465832d157a0c5c18989890752078c0f982fd0b8a1634007874d1fbe1ba46fc433f8a6e39e20dec1371ebd05be1af835d139a284408488cb0b8a0cb44c441418276198a024cc03009205041b0882482830cc44584049819601240a0835d06de0bdc1c68e3318da3ee43248a0d0bfa14c42a187810efe3fb43758d9f04b60d2450481371a6e3d7c503414189ca0126065882102de0d7c1b78109071a19247198fb90f021dfc2fe874f1b3e012419f8141138a2a2c0de8a8c867f042469b89c715262a540decfed0af217147bf8e8282df032c41081090c9205bc3c08a570e9e050625684d7075205020b7c1090c921e043bf87890e9e1ca43a388b10bd6295425584d714b20ea429b83d70aaa0bf417d800f0cd105060b7858c8197032c0a08a5f14220d741b782a7037a2a3c32586f11d1e0d0c09b825b054e1d2473c87a10a62194460585290bfa2a8431a85f4837b0d741ea41419806032c0a0835d140a282c1b78521071a38cc7dc81bd140628342fe85430a3a281a0decc6d0a6e28220a0c4e501970a9c0de80cb02822a6c52f8a7f0c961bc41b78e8f068604dc12d8e790df21e3c2988d9f0e4e30542948c0b150a18d45508039002a29d20a0cc030197032c0a08a5f06c225020a0c0cb037a05041b08937127a0dbc324838d0a423ee47198c6d0f021dfc49f85fd0a621bac6cf847a8283296c52989290a420d9c3248a5113761e043c3878917fe1d1c1d48a5902822974072c6010db5032e0de80cb14be0d7c4e6836f1536232c28986f500de2c7c0728aa10c02302c36d87a481cb104446d84c3057a046c0728c1a861307f417482591a6a3742065c1bd01960d7c19f840913860dbc7dc8e3318da0c2453e440986de31b42988e330bfa19243c08bff0a421dfc6cf86eb06be0e347dc847b2092272c2048a9488f71abc1b782f714e229bc7f6847b04b629ac8128348867f27241b78fb91c6631b454c83098bfa14c42e488470b15032e52d8a530c9214843c0878914a21d3c5ff8747075229640a08a5d158e032c4dd41419c1a0504370863508ce2c3a0dec1bd0612297c4a0836f06c20cfa184c3091805198e37c86e91d1d0c260de830906de0d8449c8c6c861306f432487810e421e0c1538a531252295c1a08d27137603b42e28662837b0a9c0de830914be2a3c1eac36f1cf214dc54b4309980606f60de8a5f151e0dbc1af89cd10960c243d041bd8c921e043bf87891b3e1d1c41783d5104621040de484b9a6e2a5a184ca7f09422a6c390873317fe349c1d4830904e921061b783d58e66294c52b8bff207e12841d48a5114b214dc1ea41bd86be210453b89c517fe0ba40fe8855037921064208d3714f121063908d2701da171469b89c6861303b4184482f94b62a241b78d3715210cfe1538a5f151e0cfc4a0482d8c1a183c051482b86562832413c13b09512096198886c90470cc4197887a8e7b1d3439e8ac890430cc4462481f820e204e255875c901f04b40938b18900f067c09047e382961df23efc1430bf51f760df812d01d703ac583842508562c1216ec2dd03051f465c2812d18c51f0682989728f7b101c01b47bb92760f0a3dccc751d711ede12a830704a51ed60d39094862b071c18a469d86ca0d9c4d6403b80761a722dac03b0b69196e01d865a8f6700ec7be47b180763eb232ac03b0ca9198601d86608f5b00ec71245418076) (ReplayFast.packedGroup 6 0x353a4efc3bb0fe9225645984908cdb175401685dc808b01144df452f98c60c8c67940c38a5e3dc41ef8616808b030c28789330cda025c100865d00aa2ba43e8889b008a22e2336c50f018619b46e88053018a323430d466d8cda24cc28780c30fa119b633688ca8d8b1b842e543e588c600da061c0c3137d0db66f789c707c9030e061824b040209340fe84e50d8a24cc0d8850f067a28ec6f7836d0cda2b74086801d078a0f961f280d48d8b143c0248933015a19b636288d686db2a144a089cd10b62a5a07fc9df13e227ba061c89501fe379c6e9803f9cb6024c04880c3007d03fe2ee88951a3232e472d80530cda164c1018385012602441b5844906f6377c07680ff147e2a144a0836d14fd28fe6ca8a0e81ff03fc5074895912a26fa519c0c7038a027417748958bba080c519865d0bba24cc51d82030b26225251dc477138e0e141b58a0e86db127c1b3836c839316cc03d8de5039128ce2ee82030b26019c32e8933112b143c2ed85dd0ae2225456e89cb91ae22e46aa889a912b143c076810d112a16cc06a8a85128229fc4e58a5e944f25041eb816680cf17741018067014200da348c691144d28c63b8839703f60f12515c23319ca0fcc677469184661a4467b85e319d51b9e3738b4492170b5c48546e7967e0fbc5a0409b81360fd41f98cd88137026c6704023978e0fd45e14001804a008c000466f969e2e1c2f18b7486730fd41f88c5081f703ec33786e7067203f4099812d17d103ee24b80fb1cf604b45f480fc944f2de45a885e3171103ee24b80fb1cf6000250fc3f31b1528666be8d710bc63412507c60104c528362678a05877221aa501c491123312c426884d30772041c48c49f589622f544e484d08c373644699861b1b0d266e71a86c906223b8418b457d8c6e15ec2be48b5822a266a362c8e10d8a23d20d9c8c7112206cc4624755893e19043aa8873200a22d24f8c3b3204e3aea4f6c0a11cf927960d7803501420dea262c4c50c45278e6e7831285970b2c30a49cb893e0d841b6484f8766213c70449c98b2624dc18849c79bde3f8a4e2c203137f18b418b465b89163882038c3bf185e402432d901500e2025405f84211c1d26f62568767072e14b2162c855055a0b1408b4425884a10ac5ed418f891241ec5fa8f7b0c463d0c15c818f1c9d26ee1df90150cb526de1dd895292b7080c188863705fa0bec2cd894f8776008249ec601175d24b62b18e46916f0ec481748b397de1bf436d489983ea165a44bc36f1f7121ae38883128ecf12b45158f5e8e3f256c1894705877628ba023c0470cad1c062b890408deb2fcc2ce46b7957a0ef40e54679929e254a32ec31505f2377c2618dfe8c173d245bd81050f31159671b8f7f0d311506580877111b513d632b810900f9133600481ff08e1130630084331f7231c4260861c8107122c0414267823e048463e8f1501c6006c04e8266858f0b1c112420583fe166c6d582050aea06ea238c2a9055e11fc7984149823e0484071814888372dec37a8f48875715c427a41a7899a1c120aec1a702b90da600e841a867b18f432e42bb869619e2147c4af0e3d06660cc85f4800b11c400241ef89660aea0e5c76712a506762e9893c83170eac2b28586805b21ac4bb801d033a00b432284b501530f8403fc51309f900b6380848f10d625dc00f8283033a300c499850f0a82182c496802d0ba601fa016c2271a2e318c016820100ff0cc444b402d82c60c1418b8cc3051e072c0f786b706d20cf4645807f02f232a45f2812b031600b4054460b8c160d7c19888b28a8322641af8331116d06764358701091e042455e86570a822f5418984b112ee134c1ff83971f0a3f7c319863715ae14443298531035206740b04985840218b45ea492d8b0a3f540244169925a0d840b4492d925a0d7c48749339e46356c08f486b9806123c380886a922b24541b3835f126521ae4c2836706be21aa4c2c98506c20cc444749858662219a48ac9bf06c22452380c48f0026300c07286490f021d3c24784e51bbe0be46f38e030ff2069425881f303c638b4066851109a21c041d486cd0b1a14c424d8984891f34fc24740f18ba603c2435c33110d5123e174848e9357191431b89ab0e21123e0fe82a91f4235b40fe82511d2237446eb8093091d26b66ae8d1f0c36359a2a0c5410e3e25da2bec57d1235011e0238abc903f0be440f8dde93570f842e849a389661d724cfc601159906761d690a9048206724adc6390e3e1c42204c109081123fe1a08293062d00ae0158d32896318e425884af0a99218643088ff06ce256a4c5c2e904b126164a8836713d125f669f8012912f225c1af88b4927f349479d9076862b07ec18a414d81220532152c2a518dd2466388854c921324fc484835f1231258e076881882830d840a0494f83ee253a0aac15512c614ac31c8bc092c7055429648939126095a483c90712c6018c4c948fb86ca0d8c47d45c18b82069c609831292ef254c0f9894e92e706bc28347258e1a1c924abc63905fa13f24a9c7110621253e38881d7062525361da8e9292970c441898191021909fe04e827f12950c5617d831492970de434c493f86ce0d844d546c7821230bc36384d309621bf249ec571196924de1de82fb068121de195833110ed24be388891b86820c4a489c4ab0a4e14b42f585452085))) (q (q (ReplayFast.packedGroup 6 0xbec4978637091e0b9436480bd01862dec2ee413f827e07dc101802b091e175c28882670e5a0f2c7b382df09210f2e3088a9d1b210b7e1dc892e84cf301413382a6827f0b7c0fb82030056123c28885dd027e0f2c18983d983b617321e5c1f704060db41e1839512663d9c3e8864086db0ee41a0413f89223d5c370813e85bf07dc0d0c02b0a221e5a09fc3b9206a246a047ca6d09a9023622e848b155500ae4df813f011e00ac029823f049a08040f981fd1d1237446e983eb0126024404a80c5070a143c224808d0cee068430c8cf317ca361c6b28d7906da36420d0c57910523dc41bd83d90626130c1ac408d827e023c6e880c503fa3a24015820103e60fac224824d0a1e0254049823f011a068430c8cf31b0e35946bc8d91084a0b7a046c13f1ba2023c0298dd3009e09342878385018a0244049802b03fa08040f983eb1d1215e41e985f906f631dc6ef852b021a023404580cd144d0a9e1eb81678a8e363209fc9bf027e078c047820103fa00ac0f983eb02ce0a9c285850f0baa0f2a285c8c710da23146ed889089e70c8c59340a789e604b46298c65014e2ec2279c12d18690fae1e483c5072e3d3c00e857f0bf20b442dd4167805604fc0d081670a1e03520d0c677198a06842f94167811e080409f83eb0a161754685413f937e023c015898503e607f42798167019a232c4a08a8514fe27341b3813e89e715e41e283970bf2007427985bb84fa04346ef416782ce023c287802b0cde035433b85c30b76095a2e1c5af07a516ee06a82410b86186a21cca9b128229fc4e6894d14e9059e04781fd03c6143c0158579130a19bc49989c709220e140568a330c8216ec6ef882f021a18c400e80db078a2eec00684390a8e059a337c66f137d1a0633b8aa70bf519be0478933047a092c287852e8c8303344654167915a059a215cc5f189a10ac5d945cb8ee217e224bc6770bf1125624a84670f561f7a226c4950e2a1de423385ca815702ac1eb8f028157037c24b8121165e2dbc5848b57164e2e0c05582b5089904861f98120892f34b45be8c5d1ae632146c282b5092e1132047c055011d04861918c52811f26fc04781211bbe043406d83811edd0486047850f0aca377c49980ed021a02b406d8f6f06d6048214fc901130225744bf8641053d170600385f4805f2da45be8b6f005e2c2211dc6770b5e2cb2090c37f045e220443f8c231109031e0638d1a811f04842848b850796023c11d82331a6638d4679408f911621e404788648b7721cc43a8ead10dd16b60a185f4862b19c40244121824214242ee820303f600ac06785db070624cc18a85f502ca09f218ac5b10b5a08bc417886115ba222c819887e824304842ee859304060c54287802b12660e140568e131c6e28cc34d822f0cee035443d4121805632ec28785dd0bb6033c03382030b261a6c7058af905de19dc2d6809101aa20bc0908b1709c916ce59c8cbf07e632f228cc96512c2350c4af44e590f60cbc465443d9bba18ec3d68575040d0db621582df8b4616ea117c2df045e08cc5ab42df968e08ec66642c385860c8c18f8c428587310466a40df968e338c1f98cec805700ac16189330a1e037a161c055005500f6161803c80570b7c499802b06da142c1e58c631192237c47788f90916126c0168d8709c2099c7ab8d788137026c373436d937e0b7c100866d03c600ac5768ad9159e213c55042df937e00ac28482df087a080c32e891507960db221ec50905be078c0158325079724cc3e8432591f2232446a8ead11e50b7e01585dd0406142416f89330cba24541928add06db300c47c43258bb617742c88593021a20bc00e85b306da0354033831d94660e1216fc98703670cbc550415f91121f744c940f58c560f12022c2030bb900ae287802b008a24cc06fc9bf047e0934297404580aa00ae022850f060a037c07a802d1266318c3e882df0e5a26fc10081f303fa0f241e284e50366116c00e82831ece04340af8d170a5e10f460e8c8b132e00ac5f242df8a1e18f413388c7117e22f42b48649093e1e0418e877684cf35945c28d0b07ea0fac6c3421d878212440b4c3951ecd03d64df8169008a037c101821d0a1e19243c087830e42099c68b82df1f72146407a42679efe099c7008cf318c60c946a742df85be3d9c33b8d830bc60e545538d9085bf3ea43708d830bc6364210ec04502d2143c06f88231aca2e1468583f51b0e12445f7868082d326fc06f80450a1e05a417c821d078a0c6c1ca80cd0aca191c3628f66843b011428780df1aca2e14189810d019a007468583f50d02361a0b4c1e301be011428789330fa2033468388d30eaa237206fc0450cda261406f40f58c7a197c34381691252295407a88b0838b21b4807889081bf26fc06f888f008a19b42c98315138a197414185db0ae2143c49989c71bde03a40b2821d0c2e07141898add0c7218cc17e88230ba238744d686770a5219bc45683f51b09071641785b313e1059604981c481bf223c022866d0b260c544e2865d0506176c2b8850f126602b41c28e370b82242c4f689e51f3a037c18981650c6601e42e886770019037e086882f003a037c7e985b307960b7a519c9ed057a38e424c488f808a19b44e2865d111d27c606a8822911f28cc44741c5813a0712447c50f126602b47ce8c0306ce0d8444749ef863e) (ReplayFast.packedGroup 6 0x16cc0be80b11b9a025c584404180ce00ac0d286c707820e542c98e07023e124402084e50b66023c5be8c5d1ae608e405388851102138424d40418056019c0d28593062218cc18b80ed0d8e0f041ca83991c0e13ac3b8811f1bce163c24880ad01760e0c020868505060a5c28c815b0b6608d40be41a58bba10241e4417d96ae34b41f98d2281632df40f68d0e80cf0694033802b1266072c058801d17de080444a8123104603ee0a088ca816316640be85770aea075a033c02b00ce069449981cb0aea166c10085db0b3e03ec21f8a2f0cee151c06a83d71b0a2e0c6308d631aee02c409683ce81f706940158f1f039615d42cd82010bb6007400f893300ce099c06a8677073e07241ef830f15ba03ec0a6854f0a4d050654280c7078d019e0d2802b092208ec15e8f1f0fea072c100859100ce176c1118013146605041c28447074e05ec53641a5834a00ac26c827f024604fe02480cd027e2c040098e0d054d09fe01584d9034a08ec6858477019a19045428a9714fe127c29c841c8477124433b8463088e01ac24c41a58bba00ac4bb81a5047610fc5808677081e03540098048847706942ea85dd005625dc2bd801d003e24cc26c823b04fe0aee066813e84ff175406a86770b5e07242f9830f0cda2b746ca823d9b1223e211dc1a50baa17744998de7009203542db825106fe0b0a0d2c5d50bba00ac4bb857b1266124415e81a5048207f4111801314660b0a111c40f1e9e111c035882c834b12441888de70c72050422383a700d6370a0a0c2bd09220074206883f080e05847f7413f89221bba091cd651b0e0fd45c240c794ea122454b40c582462ca2055c2f91bfe09fc0d240a7916a222a046c8bb0912230a042cc5f07ea313201acb5d07de2d82017cfb9111100ae015802f00aa12c428884d3020e00d400f82fb0a9900d6015802f1ba2024402a82ed018212c428884d3020e24642688095070a00d40628093125e3b7c1de86cd034a0dec17c8de71a7e0d640f1824d04b6088c6c68d87090e0232022cca90256318a017c02f015600ac05380c7008a021473683111bce0c5c356825905f6076c388804915e2133c17382ed077205047b34085805e029c015804503e6059c09f8257018e02ac258892f0afe04e4425819305f202141e94223819a273454d8a75128218fc0434193996e17e20b3c397125d04fe01782ed05ce08f40f98201008a029c0158933125e00741ca83b9027e059c17c86470f51059e017802b015607cc497857f197617e20a0c715092904fe7b8844d0626133c212413984ae224c11483ea818f07f44c540a7805e02ac0158045019e029c73683111bce0c5c31c863305f624dc3b885d5018e1a1207dc547011e22b46c240c785d20f4c2d88250814f00ac01785110962134c022802f005602ac10081f3125e0e5c25885d5061e169c1e9409787e62f62047c48b090e2332022c02f005612c4848402f805600bc18882fb0c6e18cc31c8de71cda02ac02286ad011e1dc43428317099e0c440a08096811f00bc07d4045862e00ac2ee89c9010100be055802b005e011404782bb027e1a0c0c8862b040e3d840c981430bf21a041ec82a6811f00ac0178045015607dc1e5851105be19ac1898491054e076c7b34045805e00ac4998511180a1f444568166805f04e40158933015601142ee80cf0bb6088c0fd823b125e0e9c207841707f601e410685dd0bb608ec2cf82230b0a033c2888491011e0354017845f061e02b42d380c7045e029a106cf7f041a382a22fc8bb118622fc22f88c087b336f47b343cb8056133c083820303ee0db43b8849107862e140a183951e7200cc1db82a680c7104c0514023867204b41918875119e226c0318022867306fc4a38a6313a62ac412f813b1841099e411898902b7208c19688ca81d31fdc19c80e8824323e43ee8aba81871a44197832d11f102ae01580ab06220bec18b80c31bce24bc14189330242133c1cb8395126e0ee41db8049092201e47b385dd0cda056c14b81a186fe0914161415b9136279c4e089eb13c2209c48b4121815603ee1888639212200aa074cf411641037e06f86910dc5037e53987dd119102ae01580ab0a2206841008a030baa099c5c283cb0e5a3ce2055c0c3005614440d0820103e600b450184c3015624cc49783951ece037a055c0c3034208040168511126602ac06fc6411536250454289cd152e3f0431f885a8157130c01581a103e624bc1ca80c30a22246403c89330752280c1ec8201005a089c18280ab06262b7407d82f111c223d447c8af3164e2dbc26f892c815700ac28881a1005a280c26181f3048224bc1ca8397040224647c280c300f224cc1ec81e301561b340748385015a0dac47a8a3511f102ae06f80c309e602ac2e4827f02b502ae2a380df024202ac0968c5c898700ac28881a1096213421ecc23d04960f62212cf67070602b432041a18056144406181a1057610920d0c511018610940fd81a0884b177477883d9926614ba15dc1fb077a24ba09fc4cf00f9030e015848f027e030c04bc31105f6379c49785110bb6025c13380490e5a0ee40afc4911ecd030e015813f0185050631c84d10bba0f6208bc15f022e1f744c8890312f2263431f8140822f221443e8bdd1105030e18882fb0c6618e46f38d3b01860aa415d811707d705941c240c38622)) (q (ReplayFast.packedGroup 6 0xbf40df804905f618dc0158cbb1d3e266c01384ab092203fc09e877105ca1c0c0ac8383000e02f43488a2b00962dfc57f8ef7161502f605d812f16fe04d465240af80e6176c08380af0f3202f41878937031102f62ed831119621bf2057c0730bb600ac4cd8491004e02bc31982f905f60c3c0248341032e0a9c1ca82b0815f00ac05e810700e6176c4cd8491004e0c440578b3101d20a840fb8eff00f60e541ee83a109de13ec28282810246037a074c1c90c560f9a057c0730bb600ac4cd849101fe04f40eb82a106fe3d9c34c804880e700ac4cd802700e60c5c18982fd052e17340df83131bbe124402481db17ae13c4042880f011e0a32039c027020e01cc187881280e7009c18882fb00e61774163834080e70c4417d802700e60f841a04073820e009c32284ab09fa133c3fa402b805601cc074817b062e2f54057417b89220514187820103e60f242ea825705e6051e11c8048828b0c4412882fb050503a6039802b0922009c07280e906262f541e480490e220f8435d40e98922009c074830f040207cc0d58513034a022a074c02701ca096412885d30b6e0f2435d804880e700ac03983171bbe05142ed8f7316b203a410185db0922144c0be817a828b01cc18982fb05fa18cc31c802b0163009c28984fd07c20082039c02b00e602c2074c491079206d402080bb1ac102c62ed84910a2635bc0e38123044608844e2814516b219740bd4073804e19140158513044615c4417402b8922009c01580e9062e377c5ea81f30092051c0588072828f37bc4f6838481630c5c189871107c20bf40f985c51bbe02c41208dad0432051c3388771072102c618982fd0c6e18cc6ef84ab13563d143b8891301620e1434281650c2d02c638882fd1e4e02c2074c02b04fe0bec187825101d20a0e11483eb044903a6015827f05f20c3c12882590e2218cc0838027095612442e983e10432012427e84cf05060e1401a8f19064203a2141cf070ca606bc016427f820e009c1888e2d102602be0f980738baa04e2015c027015e028404a809f1bde0e144f68feb005a0be46ef80731c92207c2ed8b5904fe080c0fb86dd0682129c1ee802b099e03fa13fc107095610f413f862f07ba139c37e8f8c815f12440138283062e377c18982fb05760a1c10185dd009224bc1638f7316b202ec6978cef16fe306415a80af1d7a39ea163c3e10b990aee18982fd062e0aec2ed81bf0c560f9c09e42bb8626009c25582970b9a076c26b4297862e009c25585dd0b26135a141c283061e0bec17c8633020e12440138341052e176c1108197054e0e540c48049056302ec0918cef09e20c8c04242a78bb6041c25584fd099e062407f42978c6612ac1f084fd0b9a133c5f94283820e124401383110506080c0fb85dd10260d047b98b59008202ec6c384cf18d603fa141c311020e009c2558813087a176c317827f07ce0e542ca862a84ff176c09e81bf99661bf209ecf730d0603fa075cf190a2613fa068c6450e6a1742000c13d037e03ac00080d084773c646ad811a812f025c5ef416982d20f120f6c1ed0473144c09142238bba022a10eca0f154107b625586c080c3018400e841e83af133c6b741c98142025417741a58c8a37dc11841a1994a0fcc64e412f910e21e41c6888a825313b4097812917e105f67b38f2d024500d60be803507e20fd46a0417d9a7a2d6c1f98d3882f726244308c02810b0214594415b91163fa4443414183f615c409f408b89220f24045413f97a2155401041019df20a02068c0d102022b4209ec4291812301a07fc5d9092219c40668041018e268454f40fb8af24102017c02f111502ee2458487131d02c631989ab07c23dac329408b82460aea020c0cd131100ae5c28c6319522f9409e8c8a804f009c015808b020604246e980551b7e01047488dd101260244176838508921114518802c8117009c01580679ba63a440c240418a22009c01581030212374c02a8dbf1d223744049809105da0e140c0802d0402010401580271ba225dc00f8093012200b40fe8c7704020934288837b027e25f40458143092d00b66f3837a804f14440158067005a009c1dd81ca804f02ec033802b005a029c1e28397072a0e64013864101623d9a05dc933004e1f42058c2bd17d6363429388ac814f0424502402d8056019c02086c7004e00b410e8e070402047c41180a6805b019c01580410d8e13ac70380270d5a047c10e80a7104600b43db82c704b1029e24880fa80830f2479581090dee134a013c067004e01042c989b68083009c01580670bba1754499891912ee3b141cc839b072e01040f181fd014e02c41cd8399003a007c7a785cb0b4e0be40ca40b18cda004c4e58324814f17740158067004e24cc48c8ec512ee0e641cd83970082090405683810585010602080ad0bba068418886331bce01242ee8305070a094442a8a331b5a1a142d9817d0cda02c424588f080830c44319831701da379c02485dd12ee24640bd85dd07063fdc34281950cda0a5c07f89f2804f00ac0338491034a1b1c2c98e0707820c5c08f839501da010411385d3014e009c46588bd1a8622fa013c1630b66023c5be8c5d004e084c65180bb07062f7c39f817c814f089c033802b0d8e0f041ca8e07023e0c5c275849102c60c1405680bb07060944112847f0562029c1988140814f) (ReplayFast.packedGroup 6 0x1c01383e110d6009c00383e300160014011806d061e05042ee8ec500ee0af424c8fe3012602fc1c2836b06f638dc5ac80850b8e144c4f187d1005d021632282070322377470289a31b3901de18780230bba01dc0fb81ab0a260994091822f008101de2ee8ef1040e2d640ea804109ce048a036c02707c2254a011c023061e07cc09f85a90b7a095a011c2590b6e0942005c007000a00041f2800b062e377c1898e9f05fa076c221839d05261bf42ee814680170004002800707ca008c598800b0c5a3a7c22183951d8a0f9c10181c880172cc417382e920da002c1008ec508860af43bc400b96620c4400581db0d2d008e00380050002009c32283e307c200dc03689531d3e0c3c011820306361122011c30f0c8a008c4a5406d804e1914002903b01ca012403683110636092c11c406d804e037c0034023861e1bec21e863b01b2144c1d54007800a009c0038023062500d604281f11a0e300c482836112f5001e0028007006a01dc7b985db000201b4459820301b2144c1338f67138e026c056802a80db01dc1878005000e01b204dc1c9006d02164cc89a5134e0b244ce4077800a009c011831080e735f450f8b88806b001400380351c5a01b62ea8313021a144c4f1801d1af22e143e883c51e7a190201ac027004718e401a400b828a277c17385d50185001e0138645000a008c003806d0626002c0fd81d5039e1a32036c005004e19140394023804e1914002800703e6002c0398312801719140d585130461001e0138645013500160008027000a001c00585db1662008c036831303b63d12036c02700162cc408388b300da0f9c77f8393012a07dc292406d877218ac1ee843f088e01b424c4023804e379c18881db0e220f7421f89c7006e0c72005c3e10afa1c448204007800a000401384ab123228342778f47020e001c00587ad061e01ea005c31108360bec2ea813905ce030a003c3e1015d0016000871f00020014003800b1ee6099c08385db004e12ac01189c7057a046c03b8a0d1b8e02b405a802a80ef271c2ed803d00563a7c7c1803680572d641c2836b02b5008e7b38a0d0ce1002e2ed80271bce0c4420d8e6d009218cc17d89570042283422d8671057a046c6e58652800f009c003800b0bba17342be904080172c441878700800f0c4420d85dd0b9900160008027123228347a38107000a001c10081fd03e60a4c2ea813905ce0bb474f800b057a092408d87ab0ca618bc62c400b888619c4207840d01560122003c919141a009c2558de70622106c31b82fb0e2201242ea83a702721ef43384005800224645068f47020e009c255903b01ca1d74057857d00920c3c1d3840f080e123c0028007006e091433840078432191400389c70639001e0038f070ca606bc1bd4007a0ae0e12002c6450956094406882e7127d0006015800705ce002c0588001000a080412585130115001618880c303b61fd42ea4001801602c4598802b000e0ba417682e7004e00140f9892f07ba0e8405180010ff214142f940018056001c17382ed0162009c00281f3125e0f74051818707420e540058201049612fc59882e900ee0b6c24884db060a012409184e709e20c3c042880f01aa00044674005804e12ac00580b1166200ac00382e905da01dc17382db0922379c18b831101860edc31981db0baa0914002847d1f7a134404084f100462a7430f876d0ee61e0c3a38649018e2a5c4658e511701008e06a812105920ce401183231695035631e86490f021e1c33286230916121c4388e4114c102c6005802b000e0ba41738491016203540618201067a0f2433880cd018e10e206ac0b1001600ac00380270496175418886fb006b18cc01a40b1801600ac00382e7092202c406181e31c6a080406a831301d203340638a9f15363a8467740e98ce2075c7b340d5800e00ac173800b0162030c0f9892f003a080471a80270956089c24882f9061e0124338877102b20dfc1c180d5181a06840998ecd011e321a06acb49063e2d8a061c31104aa0bec11240b1804e12ac17682e7049617546f38317062227d44e486330c6e02043888c5900c2104c13480a30a8a194a005c0070056124401380e500160f8405780b112a608041e481468163009c1258245000a26ac18840af8afa410417e82fb11fd002e003802701ca00ac248800b015e40ec1e48314815f009c322824b01370c44039c639006b0bf403f400b800e00ac013857d20820bf40058e3504961e52005c007004e15f4820864512ae03940158491062e133c07880490ce2091404d837f063e00d2003c02b000e01cc2ed80b1062e377c189863705fa002c0ed85950095002e65d8e9f03c6002c2ed82db0186080c0e4844f14621a6c16580af053e1a440d940af8bb612440578a2b0d222dfc5bc8b7116162e245a484270b462ae2057c5db092202ec5f08d131afe02bc6c540b1805601cc00380b1021a012c4e2801d03920f9a061c3c901fd02c624885131ade03541334073800e009c3228073062618e417e82fb016101ce01380730ae2030c18781fb027d037e1f087108187001c31640af8bc6241a039c0070097144c111400780561244013899b00e6176c05783171bbe0c4c74f8cbb0c6618dc17e81bf000e2cc407481db12260b945eb85f90e2213c41ee86150186045a003c0af1bbe01cc18b85db0626)))) (q (q (q (ReplayFast.packedGroup 6 0x27b47de84cb1f560b0a07bc7870e161e0439080f70992040a053c2730331011e02380a681d70bfc075410393b227544e182eb13b503fe31d85eb0dee040413d80a10b8103d63b1907b01e30fec2fe8b2c81d71ab410681e081d309c40cc40e591d60ff446740df956e2b841fe8aec81ab102c05140d18e7a34a2063c25b018b0fec34d407197ee01c2061c49317e902ae055859a817b0b6c80f403f807e09d205ac63f1dc502c601180a1020102be31a857f1a9102b62fe861e811b023c04640ab9cc205aa054c2b91c89014e0a180530041029e0a183ed0041026e2b085a4812f11cc1404093981a2c62045cc810c3d022629885fd0d5d02165988f210be501fe30088f880fb04a40628b1880ef025c584407395ae08447af406da022111a032cdbf0891018e30188f680c3054c25c84170a5901562bf8053832a0072023c093012a186201fc03f008e2b2a025cf630bd9011e1d783b3156d00fe1d883b3155100d66ca80c6805f1754449402d80c20e9a015c63f2025009e56b8f0706a9008e13e85c0803b103c2fc400d948a14a2005c4150759001e4a4836713b500162f8806308950006000800500aa25dc00e8001004e3a446e98dd1012602441768385005a0dec0c081fd002603940a983db02861702002c001000a01540008e2d04022f54319863705f6154441783bd0b350016000800500aa00040fe82e91d220aba002c00100aa00140038ddf0002014c6e98dd11c760e12003c0270002001412681f3047e014c0f18dd303560e14003864506d6374c7448dbf1ba23c1c04a800b09de0f9c00e839509a20432005c00d0016008c222836d2095008e00681d709fe14c42a58c6d1b29002e224800a801b033454f8e551535002e2a5808f001604ac64e83ef1931002e62683ef18a9001e0008005004e07cc0d5830f0c76014c6e9838506d6093411f8e891b7e374478380930122025412e837b01ca001c49783e70a26140a003c07b1cc23b942bf843f0cfa001c06680c70439001e00385a114320fbc2a54007800e251455d885113a1001e2158487051900160008de71ba600fc18880010e220bec31986391ba6379c0138005000e094c1c2822905a63bf41bd83e112e5001e1838000800b0c440008dd31bce009c123824f0baa26ac1c282d71ef20dea000c001004e001c00286b70406022478f86fb0622254c1ca863300fd001600382870002058c0138679003e007400282f9213a377c6f38d3f0046144c0258565170a33cc037854104662f9415e80651c921f42002c0490002001c33c800b000a17740068001038208ec0e18049000e009c00f801d0056392c2a0878d09323d3c0508284805712d42ee8491009604241898633058e1a4c5ac80bb0a9500360008027070a0c7433c801f003a3e242a08b5908aa02f2002c007001600041c1800d000a012c4a9806f03ee1dba002c0270016177400e8001001a012c0028c69005e0c42006c1091d32195a005c001004e25dc0fe8d6d05d20c2400e84b50cae18cc0064007800e00040e5801d004e1adc00582f91c5a155401a400b8002001c0e5801d003e009c37d86b70056070411d851300160e0c01a82011c5a2f5412889df0c663b444ab8175096e11bc80d8f00806b144c13385db112a22cc0be402b8002001c0e5801d004e1bec0158385063a00d40c287b502fe0dec56980930e0a01d201ac36b003e1adc7838513001602b4114822f0d7a056a015c001000e072c00e80270df600ac459801d112a000435b80270a26002c0be826705ce0804061402b8002001c0e58575004e1bec35b85130016176c1258e2d0c66255c0ed859a8017007432280a8800f001c000800b0626042401a8513005605d47ad402b804e0004189810300460c441c28f0706ee02b4023875d0c26224c01540478356073c29740358002002c1898109000e009c01a85130092011c18e8fe30cfe118c075404782d2048a01ac00100160c4c0818027004717742ea855512ed002e17d82f905fa18cc31c8001004e002c011851300fe012404581db03da118c03684991fc60f8405f876e8047177400582fd0c6618e4000802712ee01fc1f085d4801b094403f85b70ba9002e17d82f905fa18dc31982f1000e00040138109157a195c27a816700920ea405381db1fbe078c248813715ae194c29881a902c20eb40058257001a42a41148611070a01cc0d882c90c923aac3c087890dd61d1c011848b0ab500366d6819305aa17ea005c001157a076c17c804905f6059c27a86570c6e18cc34485d50016183c0c9400b80022af405383a90cda3f0c1c281b1001600343a087450e9e19940238ab7127a2bb2006cd950ab5002e57581ad15cd001e003800b0002009c006803501ea026c2ee81ed04cd00d6189824b005f38d42898cf30a5e3c1c4f7400d800e0c3c005800d00f9008e53289e906de0d7c1a2400d85f20bf40008027000a25da005c001004e042455e909d09ea0c4c05383c3072e0b9c17682fd054a112c16e400780020c4401386571bce254c18b8103000b18cc31c80490a2601fc1f281db07c217540914001800e0014000800b00462cc4036802f062e377c18981e30c6e076c221871108b600342ed8f730b2a2d6402084570bf200d2006c5c5001901b659884631b8a40f2017c62d166210fc1ca8ec507ce080c04a85248047) (ReplayFast.packedGroup 6 0x40e2081c411161e005441687b30f1a0a042958eeb1ce504064fe89f90d9627ea075c7330e42161402483c5020210fc1fd8b4301d5007e00f820881ef210c39740bf8f121d1c3c386650f021c5c33a818e817703dc3bd409f86aa0c0441b409d8a6e387c25086491c6231b41fd87810bfa0c6427b85f2805300040148041865602fc2a14029800200a4020858502060cac601809d013e02ec29b849b0199040e1958331020502fe44b8138813b09cc00e8c830a421e2c205836b1b6a17da014c09d000216140208123002e0cac2a1833b0271005e2568b5f1776005c0ab8249017e00a204ec12306760274000846b027319243c386650f021d7c68386010866179c30e8235190104be195896c813b0104091800100a21924601809d0f01048e19583310002040e0838c02811338cc0448c6c820328e44e78a2481ef09ec3c54017895a005c70640eb940e3a8c51140bd9fae012c7354051882200cc361863500a102ee05d836501760d8c48840b384e61aa42ff8c830e5d01062c2800106560104058c3311141010602081e30ce60332023c3fb1cd501060238007008200040914041808e0104198832f10f90106000832f008e300c003832b11fa0d841b3896712b240642a188b7008102a60f4802a80ef0cac8534047808e00040038c0300ee286c1b2894280ef011c000800718061a541748287044e19243c3877f0cca367c03b880d124a202c26083610162150a03bc0f706ca406405e40479806089c32487870efe19946cf804706ba0d941b1887100ee02a43e787cd1256130480c894481530d941b1807706ba089c05986490f121d1c3bf8d9f0f0e19943c087170a7e19d43038bf509f241ec3e980a881670ba432487890e8e1dfc6cf87870cca1e0438b82271e9a19d43038bf509f241ec3e480a9831a02a203bc6490f121d1c3bf8d9f0f0e199411387c30f8a2434303818f17ea13e483d81b9031a41e2023c6490efe367c3c386650f02300c00082270c7a01dc02388011006040414384c12032150a03bc6490f121d1c3bf8d9f0f0e19943c0871718060004113863d00ee0a1c17480eb0bbe3d347fb84830206017c5fa8f7b09f2122430386090b7e10d4059853705c60e2c202870f0db101de32487890e8e1e1c38587810e2e1d3c00080770156238a094c55f0129048e195897082430cbc43b411f84061dd200ec57f0039047625782d8822f1a242ee4051869e0142088c0a10c9904361ed815c80ef01dc438410790d20d8444e41038f021e1c1d28101923a39044fb40ff9e9a34d407a872f0bfe18dc0a1814f16ed03de1b2835d126103d613986c306ae36a423687e281d71d3c2a18eb90ac61d7c30085aa817b254429f895481633d344ff40ab8a46419424283b10f3a14dc29c842d19be0fda006c4ad029a054c006409d813a3a8c4714095975e20e4025c5fd1be900ee09f80210c720f8428340238ade3012003c0010656001c011832f0662058c32487870f1219943a3803b00870ba4266403b92de25ac3ec87db031d008e0118001000e004c1958c030c921e1c33280428047001c0118001012a0cac040832f0752192407b8597015602f402583d11485008e01d800106560cbc04083a90c92008c07b403b8002001c1958081075219243bf80b11b3e00ea04ac081077a0064386809501d5010e2a180430a7e03d2058c7810e42313c05e80b081ef25ac05e896e81d70ef43898021099e053c7ef40238b2e15cc0408e0709d6008c05080f68077054c030872500760dac5da874a812b15cc07581e10b2e025207bc7710c99002e2f88d35001607bc3be826d055103d64d7835f13ed010e02189b4817b1e1c33287810e2e03d205dc9b306ce2482058ca13176e285a003c00701621bd41d4800106560cbc324896912d602ec3c087870e2e199421a80bd0c4502c600380b1066623ec60140b1800e0004058832f12b102c60038001065e214447e404b890e42c45044007800e3fdc186800905d2012a055c9f7071a287204fc0771245027604e836506c6243a04ec9b106ce247a023c0471239023e047836506c6219a047c88d06ce21a203bc3670139001e0038001011e192403b8781008e1a7a047c227000219243c38665011e21c4601853f20e2150a047c7810d3e1dfc6cf87870cca0d9c1b287e70fca023a04ec3651369023e260854280ef0cac48e404786ce0d944d7400780ee1ab42e98047000e020470384eb0ae61ab42e9800b0ee20a02003c0810752000432487810f0e1c5c39086651806001c718808f0d3a24e2003c5fd0c062cb41c4800707f62edc3b18aae811f187464f845d0916041a03bc6ad0ba6023c04a8081077a19243bf8d9f0ae6000460180770e1a0784010879b0cc6408a04ac57308fe12dc10a85c0811f1ab42e980810ae6040405085c108fe02546e8825105b619243c386650f0218f43118331011e071203bc32b1211011e35685d30102191c04f809d0c921e042848e07000204442758573010a0ea403c811f01ee01dc0238dd080ef124431e8add038a16cc03b829b180502762b983bd095a17ac07f80ab013a3ef42e040aba086003204fc6ad0ba6191c2b980810202028404f85c108fe040c2758e0701561424058811d06960b0a083cbb71545040e2e986470ae60ef408180ff8e1a03fa081c1010142170423f809f0c8e)) (q (ReplayFast.packedGroup 6 0x666198800106522844194833106de280418f832106d6059c245819915ae0d5c23f8cf30a2608440398a410a6e33d20cccc670332317a0b3c1c906520cc40b341c991e20cac00088a6838f14e457141bf905a2cca099c0290a65049e099813116fa374c65140c19ba203040df822d038a309c0938bf8838b04ac0988bec837f31740958ca283770ca451641b9865228820c9c0f311cd04861968121032506d619483310002249a0d0c121080222ba0b5c26b06ee0d5a085c0370139036e06d81790215036606c81a082bb18fc37c404d8ac601bc42e84770099044635684110221055e32a88e50041047e0a884bb177504368118573002a09ec2c540cf97de07d436d40a38a26044c0798156806f028c06785931b4a2c042308fe300de033c63480cb01b6064415f80a30b2636940658b0108c200dc7258499021a0e12067c95b10aa182c1c180768147028c037811f19422fbc067860b1a761dec1c08076819f2fbc0ae80cf18d2036c06540cf819e0e0c72540cf904232e40e18bef02ba328408f80a304b60a8406780a1059a0b445ac81b3084205ac4238531036a144c30d41b5886e16542af8121088226a20d9c49911b5033e64d83810ef5028e037857312b6033c65a81b315be0e0c0e181c11c9609b4051840b1ce60e3c59640cf836a31a406580db019e0ab40408271129d033e2c980cf032106d61c181c303822154725859304da36943d58b00836715cc0378bef196a2b7c1c181c30382392c416800308a22c4a0d7c5372149022e60587a50cca2b3451a808b141d012e29b8fcd009618a20d5c001035629320d6c3650e9106ae19488f6834b190c23a4135891641ec061876d026a1c241fc419988ce3c741c782d503310686267810e83331ac42a9413982722ef4493419786560d2205fc0bf0c91026e3018d9f0e763ebc18f809a814f15cc00c82730102029c00a9018832b180c54f41938f4625d20c8c1f90041063e0d08b36831b074c145418986de22e2059c72f06a900761398573003a1c34059418787622ebc6f5858c82231a6c0888cb682fb190c1b286f282f712ac1de866082d701bc15f89bb202a06ea0b4c89b04be22e20b3c001148d05867fc889a81bf037c32c415d994200820adc57703f2166a0acc1b70ab9055e1648611183d040e1d48336801b2ef40068102829b2dec0034147808200420a2c573161d04f604e8a4082732ef48374123893e14e4091412f8ac61804763404d851201347134123824604c40958daf1875048e24f85571c461d0c0938cfe80db01b42484119987a180c72a8c310e9a1d3c1608d9f0ed63f3c30e861f0a7a38ba081d06f124d04063b489dc807f144c01f83c9006a12446ae40478942011a075c119051d03862a388e9092200d42888d8481ab15e41f0840f07720e9a067c40f1b4902f62f78a0106ca24d205dc0bb13720d7c50040bb86c60d744e040a98ac202a2058c48b015b180c68e40ab89163b22027cb5f161e00545dd804f03521eca04fc48b1f3d014e5af841100a5023e0478c02813b0104009409784de292a044c2c101c101de0378ad518d1000e416800280a7025c2f94041977e18d409c40298002006e029801b02420ba403b802900de21540f1804080ab047438940418c92341c3c0877f08d61d3c3998d9f0b1216342af8627075202f474d80408037006c029c0770b0a19243c087870f121d3c38b870b0e8e0cac05880ab0199006e03b8145005219243c48747003606c40e081c30d9e0154020c32b2159006e32487870cca051400d80290b0a010400b805306d60e1405d82db015a3d3a029ce3318da3fa42fe83351e9e1c34195833101f622aa020c01b005219243c3866500ee05142c28041070a0b6c311848b01990106090836b06fe38ec71985fd1ba201043da810500a616b46d681d104a101064f68e3b06f61bfc16985f5019e1c7200dc0290036070c0e08145008201560918102808300a400d81450382070c31f8041011202742bc8140808300a400d81450382070c1c1858500aa0f14090863f0b0a01040518089013a09dc10c8fe30892082c79840898c921e1c3ab85611fd2180c74640418142102c0a381de803700a4020801b075218fc06a86490f021d3c2c385cf0abe022404e810101d60e1404f82ed02960502044c6490f0e19940448b0f06d617f46f88384820319243c0874f0b0e189c2af858d0efe367c3998721005204bc1858101189e0e1c05e8bff13ad04be399872100520cac2638101070e26c206ac42f025d010600d83a9205e11aa00dc029008218fc09086490f0e199400d80eb027a0e1404f82db05da052c30f85fd01a903ae1b583791c6602247f485fd013a15e40a085f5021a385a00dc029008219243c38665029a0e1416d801b02fe04dc31184771c1a0b6c02a86490f021e1c332862308ee0cac075409d8656027200dc2db0c7e19243c386650c3e188c2fe860308ee3834195810f013a006c2bc8af10be90536014804106d6053431f8e3301123fa42fe85f5065615e404e414d859e09f42538666828f102c233843e813b28f4514809d14850516324846b0c02051207ac0f50b8d05163c0874f1d720ea43c386650ebe1cac19b861c828320b406a413d8b0215fc3bd40d58bea17cc13c80d4827310445878f3302a6055435c41238c6a10445af8bbb02ee) (ReplayFast.packedGroup 6 0x197a05dc00d008614ca055c32b015502be0cb80ab8002006a052c36f0ca1026e2b980ae81230004505832b1535023e33287190ea63abc1d881288117190c82640758086003202ac00113fa0cac533401b80aa22a400d88ae80ab22bc44f80751142121c02a8c9f0746300c04785fd0a861524083407580ea22bc44f88a70916126c1d185310a6e150c10d88a480eb228c453889f093622ba035ce9b095a206406d8bba80ab22840b187af017e229a026c0e511f10116000800d801a068201fc8cf1f4621d201dc68b06b1005e300804c8007000c006c0010241000e00080031492003400b80450076174c0d5860307aa291c2458f9f0c3a14dc3b98a410e8e02740ac81b4807700040018a49001a005c0b38199019e41640d583010ae2067409f81bb024628da00bc00114020dbc17b800d07aa000c524804501a6005c0b38199091606ac1b8819d1482293c0888d4b0a85005e000836f000629241ea85d30356068c2458a46801b00041ea8003149206e40068a0106de121c00b85d3034606aa00bc00107aa06e40018a49001a28041b7848702ce066424883cd03560dc451b85710c8a2904259863b000240c42b885970b2a22640c680dd018203f2006c00103720f545238485001a000c5248491002e00ec0dd85131066381c093810f182d00ee32285710ba605ec2ca4017890a00040d586031f3e030c09a85310a6e06dc1d78a41036a3dd40dd400d800228dc0dc8045148e121429c841d0c4a129424f8c4b148200340dd40038002011406985850c7e01d400181b9148e12241ea803f07623a4c0da80170a221f040704017808a01d40018585007e00041ea803d0baa06e4523848907620a242a1863f01a63a4c0da80170af204d42fe849101f600ec09b815306a229042fd853707f6285201dc0fb05fe0c0425586450af200847ef803b00c20f8411884cf1be63744359401795ae04c407d8301023602440e08e9c800700045238075008a034c31f85850006290404e81b5027206dc807864b0e821e843539085002e28da001c00305da00045238075008a034c29b8055011606d40098e17038601ac09b814f070a0614254810f069a03ec51b40038002291c03a804501a618fc2c28003036a04e40db900f0c961d043d086a7210a28dc02a8a41002f12cc00b85430c023b3c3948c70802f005c2088ea901e605c202ac001148e0114069863f201e1d0410f4003948e034c009809d148214dc001808b0af205040a581c106ae0d540bf827b0c720c043bd810f00aa0354288408b8c7e06ac3018ea70136040431440038a6e18fc1b583790e5e0cfc00181ab1d4e0a5410b4075800228041b78045017618fc523833f1482057473c837d037a14c40b78a36808b00040218a4905d20a1c4088815044e291c02281b5036e022c1c281651bde02ac12d807504e6150c7cb8563133e18040e3844106420dcc51b85370a7629041ba8531182a2b5c3d88c3f014a1b5a055c0010086022c02282e9070a37bc0b281b5148e1e7c15584a3202e280432d83d4811701141b58001036a010c3cf8a49044e02ac2a1860119fa022a055c0010086292402280ab06d606d4523879f05d20aa415581e300be3a9c0d585791fda17e42fe860d07f633f43288a010f421cbc38b8c830b7e06e2055c36b0002010c524825b133e150c1398075940202f41a180738dd20572022c2e9008a070c03483850302019625382aa808b00040228a010002291c0218a4905d201940d5809b0c063a9c3b481e320f601ca032c001148e010c52482e907aa01942a185630c0202ac76381e300e721540dc40659e9a171c59981e300de17f40c381b8808b0004523804306de011403283d509160dc41318a410bfa14741e98fed007e09b40f785e480cb010c0d585d50331011600080431492150c1b78a4705d2302c30087a5159a199412d8e4b20f606e201ec00106620ca452481990356036401e81150362059c194833109560f5424580451e32067c26b811b0752038c07d85430f721572022c4ab00ca374c02240658c8a3f8c33f83e30a0d011662f812d16fd00f6000833100ea06e40b383d5091601cc01e80451d2204ac0e68064825700f46df81c5194901ce19483310002059c0cc81ab01b201d40dc812b07aa122c322813d09e201cc3558a4102920a3c01080e301f606bc2a14149839a392404882bd1ba219c209ecd871f920af4724412b8a2204aa098cf2309c6052206cc001066201d40dc83291492059c28080d8825701147918fc881b30cc400083290376059c06c81b10aba1d047518a1081b30cc40008329033206ac0b381310256036416d84c482630cc40b381b501e6044c7ec412b8662000419480d905b60ba431180d30ed60e1c5008537027903661c2836b04c6283c1b885fd0a861474520407580020cc40cc81ab00ea059c1948489084629240e483310002059c244812b0262108c1ea84910762361c62f8c1901b235820e4c491194901d60b381b117ea1d0421181c9038612440b3848906620ca40d88bf50e8a199431180c30bfa108c3cf87490396034c14c807517c1072e244853f0a8615e435a8a0107020dbc6a641c982ce0ca419881b117ea1d1433280c30bfa1e7c0da8e4114021d2409c853f08f5045651b8807022a144463141998b3e059c19880010c0606641ea848b0345))) (q (q (ReplayFast.packedGroup 6 0xb63c087170dd61e0c007863d00ba015c7c080350b7e00b401e83650cbd00b601b802d0d6a20c201ec7d50a921f2a01ac84d0a920152019c75f00ba016c5b640318f021d7c02e805b16da003c018800108d5001e00380331e9220ea019c05d00b21ccc29a88450dd61a8c02b8543005e100c08587d48063016400780290f021ccc37586a300ba015c01887f30ae600cc0008007029a1f9c3f68f81080614d43f487c502161fba019c7810e66016402e80330fde2d0c3f840338efe367c3c0871700661fac33a87f0806715cc0a280150bfa0b4465b8bcf021900c60198001006100ce1b18c01001d00c600780290f021ccc38b86d100b2017402b805b101a00c40f1829d06ce0d7c3e387fd1f6e16fc401804116862022018c5730f0e19943c08733001e016402e8007029a20143ff8535101205142fe861d09163eda017c5431f02206a016c037102e19d402a40258c7e192a010c05d00ae10c200fc5ff04e603da007c02100ba0164007885310922d0c29b87390e6e1bc43d38f81103a31cc4318d370c9e0dac2fe8da901161fea007c05d00b6000440a801f10c6003c40e8f811ffe1bb2007c01f10c6003c3eb88530026054c02c805d00ae016c30080251f6a20d41b5806f0d7e0d5c2298bb8803f000440a800f0fae214c00f806102a6010441a86750e36022c3fd870d16ed007e00f88570002205440e8f8106ba01ca00fc001102a003c3eb805900b600b400c801e805b003c3eb8001102a190c429805d00ae1fec1b1802d103a027441a8dbb0b7d00b602c805b068d009602e805700b616fc5a68b6c801f003c010c0011029003e02c80570c860d9401087fb0c961e3c69586a70daa1c6c41e8173001e258a010c3650c8636ec321885300ba015c02d85bf106a00843c288628043016402d8051003f0d1c40e400f8752017402b805b08b2215c7c583bf1069000e194833100050016005800f000a05fc0e08001003e19140d8818300d201bc25584d700ce0ea46a48f8507d2033c1ff839b0236194c47687bb006601ec01a80df01aa03f42b188f8803f002c0078005000212ac26b818300de007c4de8133035601142ea803d012d007e002800f02fe0e0c00f84710089007e002800f030601bc25584d701360a8c2fc83e90017010c0224005805a001400f810909561344010810502861914012893b0b6a002a016c021001e12ac018800509a2007c0828143010a13f4319802d009217547b3804501c612440178e4a805b001425584d1004221040fc80430a350096255864501f603941814021803e12ac00284d1001e00c40848021023a24ec1de83950c8a01242ea815e8043001400f84ab09a204240828021004a1eb467c82c50f76009e1868044804b1914255800f020a001401084d1004e3c6401240278c8a12ac0078105000a00842688027038200960658024804f003c0828021004e1d9c170806f0efa0382013c64509560414002802109a200b46e38469004d00b6255800f020a001401086a109a23764124802791b600967958ca10086176a00fc005020a003c35080dd095613441d48031020a04741de839509fa18cc32280270166175427f8465003d001603684cf020a003c012800501962f9c0324025828609cc2ff80f706ad00160368105001e037403e8035092201b4267800f09560414002802d0c2200941648d8a805b191439a83e100590016350816b000901f6084807b805202ea036c109020a01ec39a80e300d901ee267800f0d420194248808d095600c40848105004a01f431b862f0f320124338824300f61eb4048407d899e01f402484cf001e1a840328491095600c40848105004a19c4277824300421eb47158091a01a0112046c00f0d42133c0188109020a050c032849100fa0124071806d004a19c427884ef09d2090c75b80d3004101f6084810502b6165401083031a1a0092036c4ab0c8a410418181d30cd10196037806d160100c66e98dd101720602007c00f02ea05e40718065070900962ea82050bb5007e7b38090801f12ac26b800f07360e541de828f0002134c56b801f004a41ac32981a920821eec0a983511d1640d406c82a8804b007c007828f0956135c0338395077a0ea456b81630baa0244012817701c60aba012c4910126063c03e808d01c633045bf8d2f18be00c411b8212803f12ac26b800f07360e541de828f00020ea42698ad7003e027c0128dd11ba6303a04fcad720d6194c0d490410f76054c74581172069009611384910002058c2ea8091012604cc248803516fe317c01281250426233c47880630185024604880cd032a00d405b81aa801f12ac26b800f01c60f0c04f81ff0089027e15782a902ee032204bc0af11e22b0404f400f98d20e0c6348dd300de003c070802102a2039c0008855006e01bc07082091c96070c0178285200202840d9402f84da03ec017400f829e025c0378c69001e0e0c0704097812e00640744097829e12ac6a48021032209bc04b837f055103a62558d4881cb37742c080e881c70ba402240e19d6a0aba069c58104e2034a06ec0210e1a3f7206ac03501aa037c2ae8c750b0d036617485dc80f701ec71582650b0503565758ab3152e04bc57340d38bea10642fc4097812e004a054c3630151033e256881907d214b2060c35f0f1d00ee0a9803a817f02ac45c40bd86c6) (ReplayFast.packedGroup 6 0x190c00588f50c961b9484081e711160ba4154825b00fe2652004c00d000e23e40098169017e226c000801b06c600241fd88d711e2190c06083470e4e1cdc09b800f11d6145c00881b106b50046000801b000e23e4006889b002602fc0b488f1068e002432183fb06c604dc00788eb0a2e03043a38556801f14b429584bb0a62178441b400d80120fec0038001001a00dc026836900fe005412d800f017e054c25e86be801f00241fd88f10002006c321835d068e209409b8ea911c1003600488d711e2001c47c88f5001a178c4ce88ca801b0034000800907f601dc0d888db08ee23c447a801b0c86003c05f835d0cf5003e46d847711e2001c47c8001001e23ac2f38f950ab1003e037844717a6069c3c8400d91ea0a1c00483fb11ae001c47c80010036233c803804d076a003400780bf0f22054c0aa8f87096605ac60d8f3b0a1a08f2007c00907f6235c000801b0c860d741a3865f026e1c8c754803911c100362b1816307f6190c12d85e3007602fc1ae8261034a02d4740876b03d6079c3c9862080130004006800711f2004412d800f11ae000400d80090ec21d943ad87510e3605f443a80191fa223d475d88ca803323c402f85bf1ff5002600388f90b72428447a8009035500460078001003600440f1801911ea079c79f888a8033009c0074011801e00040088015861a0032008c00f11ae001c47c8001003623d42b1804505d200441b288751c96233c1da82ab00be3a5a008c00711f2235c000801b0c86192c46886e5119e420472580f2801f001c47c80010036190c44d8363001e00440b4829100290046000801b11360d8c00388f90022000400d8019000e23e444d83630c862f242b4800d0b2e06aa00cc0071136000400d83630c86078c00a81e3001e017c44d800100360d8c32180bf0c960d1c3728137210203b40c180f280233e9447a400f9136001c47c800f03c600640b480108033078c003889b0002006c1b18643002b004c07980d68023000400d83630c8640aa007c0010036226c1b1800711f2190c007801302d201fc2f4400f8002064c03c800101e6226c003801b001e10ec008816103ca167444585d301450046000801b06c6190c06b400f8002044c07985131821001e000801b001e02fc00c81e3002a001c079822b1c320d74321865e800f00640f1801510ea000400d800f017e001c47a86430022233c03a889b007e23c406080870e36096c06285be8023005443a800f017e001c47a800100360efc00888eb0276007436f87310dd21a3c12d869b07f62d0c478401d80020054075800711ea0efc00c81e30036003c05f835d210203b4006882b09ad0066478800711ea02041d480150002006c00780bf06ba15cc3218019119e2dec01240158002006c00780bf06ba001c47a85730c8623c400e88cf006e226c04581a50e6e1e8400a88d7015e02c424581ab1a3a17f4010401d8002006c321800711ea003c05f835d11e2006432f8e19001a07fc37c86e90846137400f4019891202041d48e5901e23472007c0010036190c478801910ea06b40be876b0da61c640068001003621d41b2800711ea0074467800f0052226c01f81e30d4a031c14e4019803a401c478800711ea233c000801b0c86006444d8363017a022c3798e190e36199401481e3210203b41598ac11c7d00a62b9808107520254057401f8002006c44d836303c602647ef401d800e23d4478801d1136000400d8363064e222c00f814707520efc020802591ae03cc0ec401f8002006c321878f0e6e1d243d0800711ea15cc4758ac100963f3c46b819d0355001e000801b003e233c003836306ca0d7444d8875017e01bc2e3837f01e9001e00380010036190c3df802910ea00b401780251b42197c372876b0f421d4484080f901de18a4328819b015e062c68e802b0c3e12342408567056e394a017c0010b0a05840f1801b03ce222c1748f4d017e00b401488750c8633f2016c02910ea007c46785850002006c32185fd00c614741e9857911d60fec2fa825b0cbe1d44016816104e615b405f402d91d6009437280010036190c84080ed01e616246f18627075236cc7a288d88053007c4678da102ba1e84398801511ae00b42bc80290bfa00844784029803e233c00080290036190c314853116be2b04478402d800e000400d86430cbe1d446d087a10ed61d643df81ab00c63ebc2b09021015a16947e780a90112187a014c49d003e233c6d087a102ba1cc400a88d70002006c321865f0e46411446540218a3a17cc02388ea802b23c4000801515823f3c0d5857911d600842fe8f4f0be60fec28f84791a6e04dc05f836b0e0d0086000801b0c8618a200ac41100d6047c25683b90286014c027881302ae077400a401f800e000400d87bf00420d8c1b2835d113621d405f827301fe210c0f1801f035630c4107811911e1007e1398579037e007c42c40218002006c32186f3011e02ba007c1ff014d001e0038649001d001e0078029000e003c000832b1019001e018878100661dfc6cf87170002001c2fe802d0a8602943fe801d100600843ff402d8656003a003c00700621e0401986eb005a00d2003c00f006200043c080330efe367c3c387570dd6157c31b85730ae200bc0b686031f5e260c1b587e106aa3f440ff80db000d00d6000805900b6150c2a4856b0ff9)) (q (ReplayFast.packedGroup 3 0x3dd43c885110045003e0059007000e23e4000801b0c863442006c8f10016233c00388f917ba23aa005c00711f2000400d864300fe002c47a800d10ea0d9468e851502063b3a006c00b11ea001c03f88f90002005c009816102d20342005c00711f2000400d8643001600dc44d8013017e0bd40c486048017001c47c88f10012000400d864310ea01c41b281ad0c9603b43b586e5015e420404181e306a606aa004c00711f2002c44d80010036002443a836501e623c4321900f0c961dac372908103c605840f2888b0b2e02bc04181aa8017000400d800910ea0d94079864310be000400d800910ea0d94079800711f2) (ReplayFast.packedGroup 1 0x602ac000801b000e0024005800d095a003c1b1836506ba226c43a80bf000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28925 : (runProg 6 (evenMask 217) (s28925,get4 s28925 0) p28925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h69 h76 h91 h94 h96 h100 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28925 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4269,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z5338 u124 124),Z905,Z905⟩,⟨Z1894,Z7112,Z1894,Z1894⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨(R u7 Z306 7),(R Z4759 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1073 u69 69),(R Z5672 u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u56 Z2036 56),(R Z7386 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3384⟩,⟨⟨Z464,(R Z4909 u100 100),Z464,Z464⟩,⟨(R u121 Z1280 121),Z6716,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R Z7665 u52 52),Z2238,Z2238⟩,Z3645⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5128 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6877,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2551 121),(R Z7837 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4474 u100 100),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z967 u91 91),(R Z5371 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1923 u69 69),Z7176,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4788 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R (R Z5703 u100 100) u124 124),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z7478,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3449⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4944,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6757,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7712,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R u71 Z739 71),(R Z5170 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z6896,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2629,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4614 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z5395 u124 124),Z1000,Z1000⟩,⟨(R Z1972 u110 110),Z7259,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z365 71),(R (R Z4841 u76 76) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5766 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z7559 u52 52),Z2145,Z2145⟩,Z3503⟩,⟨⟨Z620,(R (R Z5000 u100 100) u124 124),Z620,Z620⟩,⟨Z1464,Z6811,Z1464,Z1464⟩,⟨Z2423,Z7777,Z2423,Z2423⟩,Z3759⟩,⟨⟨(R u96 Z787 96),(R Z5233 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6955 u44 44),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2657,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨Z263,(R Z4714 u124 124),Z263,Z263⟩,⟨Z1038,(R Z5535 u112 112),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R Z7287 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R (R Z4874 u76 76) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1201 56),(R Z5826 u124 124),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2207,Z7613,Z2207,Z2207⟩,Z3566⟩,⟨⟨(R Z651 u69 69),Z5064,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u62 Z1510 62),Z6851,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2509 57),(R Z7810 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨Z859,(R Z5283 u124 124),Z859,Z859⟩,⟨Z1805,(R Z7029 u52 52),Z1805,Z1805⟩,Z2731,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4283,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u66 66),(R (R Z5356 u100 100) u112 112),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1899,Z7147,Z1899,Z1899⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R u7 Z315 7),(R Z4764 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5681 u100 100),Z1077,Z1077⟩,⟨(R u56 Z2044 56),(R Z7392 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3390⟩,⟨⟨Z485,Z4921,Z485,Z485⟩,⟨(R u28 Z1300 28),(R Z6727 u44 44),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7674 u44 44),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3654⟩,⟨⟨(R u7 Z707 7),(R (R Z5136 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z6883 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7845 u44 44),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4495 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z5377,Z971,Z971⟩,⟨Z1931,(R Z7198 u44 44),Z1931,Z1931⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z336 7),(R Z4793 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5715 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),(R (R Z7484 u44 44) u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3469⟩,⟨⟨Z551,(R Z4967 u100 100),Z551,Z551⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z6762 u52 52),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7721 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5188 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,Z2642,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4643 u124 124),Z164,Z164⟩,⟨Z1008,(R Z5406 u124 124),Z1008,Z1008⟩,⟨(R (R Z1976 u110 110) u118 118),Z7266,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4845 u76 76) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5775,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7582,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3519⟩,⟨⟨Z626,Z5016,Z626,Z626⟩,⟨(R Z1473 u61 61),(R Z6816 u52 52),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2449 u112 112),(R Z7785 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R Z5252 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6976,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2661,Z4065⟩⟩,⟨⟨⟨Z287,(R Z4735 u76 76),Z287,Z287⟩,⟨Z1049,(R Z5653 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z7301,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R Z4879 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1219 96),(R (R Z5845 u112 112) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2220,(R Z7619 u44 44),Z2220,Z2220⟩,Z3589⟩,⟨⟨Z657,(R Z5076 u100 100),Z657,Z657⟩,⟨(R Z1521 u32 32),(R Z6859 u44 44),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u57 Z2518 57),(R Z7817 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3826⟩,⟨⟨Z882,(R Z5292 u112 112),Z882,Z882⟩,⟨(R Z1815 u100 100),Z7046,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2743 u54 54) u61 61),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4305 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z935 27),(R (R Z5361 u100 100) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1905,(R Z7159 u44 44),Z1905,Z1905⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z4772 u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R (R Z5687 u100 100) u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7428,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3422⟩,⟨⟨(R Z491 u66 66),Z4929,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6733,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z7679,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3665⟩,⟨⟨(R u7 Z716 7),Z5142,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z6887,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,(R (R Z7851 u44 44) u52 52),Z2590,Z2590⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R Z5383 u112 112),Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),Z7221,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4814 u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5730 u124 124),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z7508 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3473⟩,⟨⟨(R u28 Z558 28),Z4973,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u27 Z1404 27) 28),Z6787,(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨Z2401,(R Z7727 u44 44),Z2401,Z2401⟩,Z3733⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨Z1724,(R Z6913 u44 44),Z1724,Z1724⟩,Z2646,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R (R Z4666 u112 112) u124 124),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R Z1017 u92 92),(R Z5521 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),Z7273,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4861 u76 76) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5790,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7599,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3528⟩,⟨⟨Z632,(R Z5036 u112 112),Z632,Z632⟩,⟨Z1490,(R Z6827 u52 52),Z1490,Z1490⟩,⟨(R Z2453 u127 127),(R Z7799 u44 44),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3778⟩,⟨⟨(R u65 Z843 65),Z5264,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z6988 u44 44),Z1773,Z1773⟩,Z2665,Z4103⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4744 u76 76) u112 112),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1056,(R Z5658 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z7337,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357⟩,⟨⟨Z450,(R (R (R Z4887 u76 76) u112 112) u124 124),Z450,Z450⟩,⟨Z1235,Z6005,Z1235,Z1235⟩,⟨Z2224,(R Z7627 u44 44),Z2224,Z2224⟩,Z3596⟩,⟨⟨(R Z675 u46 46),Z5082,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u63 Z1569 63),(R Z6867 u52 52),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2535 121),(R Z7821 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨Z887,(R Z5305 u124 124),Z887,Z887⟩,⟨Z1822,(R Z7051 u52 52),Z1822,Z1822⟩,Z2764,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4403,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z5366 u112 112),Z950,Z950⟩,⟨(R Z1919 u69 69),(R Z7165 u52 52),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z4780 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1090,(R Z5694 u100 100),Z1090,Z1090⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7466 u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3441⟩,⟨⟨Z515,Z4938,Z515,Z515⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z6746 u52 52),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2313,Z7699,Z2313,Z2313⟩,Z3675⟩,⟨⟨(R u7 Z723 7),(R Z5155 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6892,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2610 u122 122),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),(R Z5390 u112 112),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1954,(R Z7225 u52 52),Z1954,Z1954⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4824 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5743,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7540,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3495⟩,⟨⟨Z602,(R Z4994 u100 100),Z602,Z602⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z6802 u44 44),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u63 Z2407 63),Z7769,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3741⟩,⟨⟨Z776,(R Z5206 u124 124),Z776,Z776⟩,⟨Z1743,Z6931,Z1743,Z1743⟩,Z2651,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4695,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1022 u92 92),(R (R Z5525 u100 100) u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),(R Z7279 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u65 Z415 65),(R Z4868 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5812 u124 124),Z1177,Z1177⟩,⟨(R (R Z2188 u110 110) u122 122),Z7605,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3546⟩,⟨⟨(R Z646 u69 69),Z5057,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6837 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7806 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5270 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z7018 u44 44),Z1790,Z1790⟩,(R (R Z2716 u100 100) u124 124),Z4125⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4754 u76 76),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1064,(R (R Z5665 u100 100) u112 112),Z1064,Z1064⟩,⟨Z2031,Z7377,Z2031,Z2031⟩,Z3375⟩,⟨⟨Z457,(R (R Z4899 u76 76) u124 124),Z457,Z457⟩,⟨(R u121 Z1268 121),Z6509,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z7637,Z2234,Z2234⟩,Z3627⟩,⟨⟨Z683,Z5104,Z683,Z683⟩,⟨(R u96 Z1582 96),(R Z6872 u52 52),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2544 121),(R (R Z7828 u44 44) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3837⟩,⟨⟨Z897,Z5330,Z897,Z897⟩,⟨(R (R Z1844 u44 44) u52 52),Z7077,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R Z2770 u118 118) u125 125),(R Z4246 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4271,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R Z5352 u100 100),Z908,Z908⟩,⟨Z1895,Z7122,Z1895,Z1895⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u7 Z309 7),(R Z4760 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1074 u69 69),(R (R Z5673 u100 100) u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u56 Z2038 56),Z7387,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3385⟩,⟨⟨Z472,Z4910,Z472,Z472⟩,⟨(R Z1282 u91 91),Z6723,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,Z7667,Z2239,Z2239⟩,Z3647⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5130 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6878 u44 44),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2556,(R (R Z7838 u44 44) u52 52),Z2556,Z2556⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4478 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u91 91),Z5374,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z7182,Z1924,Z1924⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4790 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1108,(R Z5710 u112 112),Z1108,Z1108⟩,⟨(R u57 Z2091 57),(R Z7479 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3452⟩,⟨⟨Z547,(R Z4945 u112 112),Z547,Z547⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6758,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2334,(R Z7714 u44 44),Z2334,Z2334⟩,Z3710⟩,⟨⟨(R u71 Z740 71),(R Z5174 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z6897 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632,Z3883⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨Z1002,(R Z5398 u112 112),Z1002,Z1002⟩,⟨(R Z1973 u118 118),(R Z7261 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5769 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7562 u44 44) u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3505⟩,⟨⟨Z621,Z5006,Z621,Z621⟩,⟨(R Z1469 u61 61),Z6812,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2438,Z7782,Z2438,Z2438⟩,Z3760⟩,⟨⟨(R u96 Z798 96),(R Z5248 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6963,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2658,Z4053⟩⟩,⟨⟨⟨Z267,(R Z4715 u124 124),Z267,Z267⟩,⟨Z1044,(R Z5540 u124 124),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R (R Z7288 u44 44) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3328⟩,⟨⟨(R u65 Z427 65),(R (R Z4876 u76 76) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R Z5830 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z7614 u44 44),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3568⟩,⟨⟨Z652,Z5069,Z652,Z652⟩,⟨(R u62 Z1518 62),(R Z6854 u52 52),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2512 57),(R Z7812 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨Z864,(R Z5285 u112 112),Z864,Z864⟩,⟨Z1808,(R Z7031 u44 44),Z1808,Z1808⟩,Z2735,(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4289,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u66 66),(R Z5357 u100 100),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1900,Z7152,Z1900,Z1900⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z316 7),(R (R Z4766 u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1078,(R Z5682 u100 100),Z1078,Z1078⟩,⟨(R u56 Z2047 56),(R (R Z7393 u44 44) u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3412⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R Z4925 u100 100),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u28 Z1302 28),(R Z6729 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7675,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3656⟩,⟨⟨(R u7 Z710 7),Z5138,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),(R Z7848 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4498 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z972 28),Z5378,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,Z7199,Z1937,Z1937⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z337 7),(R Z4794 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5718 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z7495,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3470⟩,⟨⟨(R u28 Z552 28),Z4968,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6764,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7722,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3718⟩,⟨⟨(R u71 Z748 71),Z5194,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,Z6909,Z1715,Z1715⟩,Z2643,(R Z3978 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z4655 u112 112),Z165,Z165⟩,⟨Z1009,Z5408,Z1009,Z1009⟩,⟨Z1977,Z7267,Z1977,Z1977⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5777 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,Z7583,Z2164,Z2164⟩,Z3521⟩,⟨⟨Z628,Z5017,Z628,Z628⟩,⟨Z1484,Z6817,Z1484,Z1484⟩,⟨(R (R Z2450 u112 112) u127 127),Z7786,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3764⟩,⟨⟨(R u1 Z817 1),(R Z5254 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z6978 u44 44),Z1765,Z1765⟩,Z2662,Z4067⟩⟩,⟨⟨⟨Z288,(R Z4737 u76 76),Z288,Z288⟩,⟨Z1051,(R Z5654 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R Z7303 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352⟩,⟨⟨Z436,(R (R Z4881 u76 76) u124 124),Z436,Z436⟩,⟨(R u96 Z1222 96),(R (R Z5848 u112 112) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2221,(R Z7621 u52 52),Z2221,Z2221⟩,Z3591⟩,⟨⟨Z663,Z5077,Z663,Z663⟩,⟨Z1553,(R Z6861 u52 52),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z7818,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3827⟩,⟨⟨Z884,(R (R Z5296 u112 112) u124 124),Z884,Z884⟩,⟨(R Z1816 u100 100),Z7047,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2744 u54 54) u61 61),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z5363,Z940,Z940⟩,⟨Z1908,Z7160,Z1908,Z1908⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z4774 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1084,(R (R Z5688 u100 100) u112 112),Z1084,Z1084⟩,⟨(R (R Z2078 u100 100) u112 112),Z7438,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3424⟩,⟨⟨(R (R Z492 u66 66) u76 76),Z4931,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6742,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z7680 u52 52),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3670⟩,⟨⟨(R u7 Z719 7),Z5144,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1680,Z6888,Z1680,Z1680⟩,Z2602,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4546 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),Z5384,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7222,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z342 7),(R Z4816 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z5736 u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z7516,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3489⟩,⟨⟨(R u28 Z560 28),Z4975,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1409 28),Z6788,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,(R (R Z7728 u44 44) u52 52),Z2402,Z2402⟩,Z3735⟩,⟨⟨Z762,Z5200,Z762,Z762⟩,⟨Z1726,(R Z6915 u52 52),Z1726,Z1726⟩,Z2647,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4667 u112 112) u124 124),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1018 u92 92),(R Z5522 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),(R Z7274 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4862 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5794 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7600,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3531⟩,⟨⟨Z635,(R (R Z5040 u112 112) u124 124),Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),Z6833,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2463,(R Z7801 u52 52),Z2463,Z2463⟩,Z3780⟩,⟨⟨(R u65 Z845 65),(R Z5266 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z7003,Z1777,Z1777⟩,Z2696,Z4105⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4745 u76 76),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1058,(R Z5659 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z7347,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359⟩,⟨⟨Z452,(R Z4890 u76 76),Z452,Z452⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6013 u44 44),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2226,(R (R Z7628 u44 44) u52 52),Z2226,Z2226⟩,Z3602⟩,⟨⟨(R Z677 u46 46),Z5084,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6869,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u121 Z2538 121),(R Z7823 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3831⟩,⟨⟨Z892,(R Z5308 u124 124),Z892,Z892⟩,⟨Z1825,Z7062,Z1825,Z1825⟩,(R (R Z2766 u118 118) u125 125),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4407,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z5367,Z956,Z956⟩,⟨(R Z1920 u69 69),(R Z7167 u44 44),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z329 71),(R (R Z4782 u76 76) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1093,(R (R Z5696 u100 100) u124 124),Z1093,Z1093⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7468,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3443⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4940 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u28 (R u27 Z1343 27) 28),Z6749,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7701 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u7 Z725 7),(R Z5163 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6893,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2611 u118 118) u122 122),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),Z5391,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,Z7232,Z1957,Z1957⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z362 71),(R (R Z4838 u76 76) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5748 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7546,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨Z609,(R (R Z4995 u100 100) u112 112),Z609,Z609⟩,⟨Z1447,(R Z6804 u52 52),Z1447,Z1447⟩,⟨(R u63 Z2409 63),Z7770,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3756⟩,⟨⟨(R Z779 u32 32),(R Z5223 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1744,Z6940,Z1744,Z1744⟩,Z2652,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4702 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5526 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z7281 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u65 Z418 65),(R (R Z4869 u76 76) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5818 u112 112),Z1182,Z1182⟩,⟨Z2189,Z7606,Z2189,Z2189⟩,Z3547⟩,⟨⟨(R Z647 u69 69),Z5059,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1499 u125 125),Z6848,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7807,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3789⟩,⟨⟨(R u65 Z853 65),Z5272,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z7023 u44 44),Z1791,Z1791⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),Z4127⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4756 u76 76) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R Z5666 u100 100),Z1067,Z1067⟩,⟨Z2032,Z7383,Z2032,Z2032⟩,Z3376⟩,⟨⟨Z459,Z4904,Z459,Z459⟩,⟨(R u121 Z1270 121),Z6577,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,(R Z7639 u44 44),Z2235,Z2235⟩,Z3632⟩,⟨⟨Z689,Z5109,Z689,Z689⟩,⟨(R (R Z1605 u91 91) u127 127),Z6873,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z7829 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3839⟩,⟨⟨Z899,Z5332,Z899,Z899⟩,⟨Z1871,(R Z7078 u44 44),Z1871,Z1871⟩,(R Z2771 u125 125),(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u66 66),(R Z5353 u100 100),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1897,Z7139,Z1897,Z1897⟩,(R u56 Z2831 56)⟩,⟨⟨(R u7 Z312 7),(R (R Z4761 u76 76) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1075 u69 69),(R (R Z5678 u100 100) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2041,(R Z7388 u44 44),Z2041,Z2041⟩,Z3386⟩,⟨⟨Z473,Z4915,Z473,Z473⟩,⟨Z1288,Z6725,Z1288,Z1288⟩,⟨Z2240,(R Z7671 u52 52),Z2240,Z2240⟩,Z3649⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5132 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z6879 u44 44) u52 52),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2560,(R Z7843 u44 44),Z2560,Z2560⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4482 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R Z5375 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,Z7196,Z1925,Z1925⟩,(R u57 Z2936 57)⟩,⟨⟨Z334,(R Z4791 u76 76),Z334,Z334⟩,⟨Z1114,Z5712,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z7481 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3456⟩,⟨⟨Z548,Z4946,Z548,Z548⟩,⟨(R u27 Z1358 27),Z6759,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2336,Z7718,Z2336,Z2336⟩,Z3712⟩,⟨⟨(R u71 Z742 71),(R (R Z5176 u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z6898,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2635 u52 52) u59 59),Z3884⟩⟩,⟨⟨⟨Z162,Z4635,Z162,Z162⟩,⟨Z1003,(R Z5399 u112 112),Z1003,Z1003⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7263 u52 52),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4843 u76 76) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5770 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7572,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3506⟩,⟨⟨Z623,Z5008,Z623,Z623⟩,⟨(R Z1470 u61 61),Z6813,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2440,(R Z7783 u44 44),Z2440,Z2440⟩,Z3761⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5250 u100 100),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6965,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2659,Z4055⟩⟩,⟨⟨⟨Z268,(R Z4733 u76 76),Z268,Z268⟩,⟨Z1046,(R Z5566 u112 112),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z7289 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3335⟩,⟨⟨(R u65 Z428 65),(R Z4877 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),(R Z5833 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7616 u52 52),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3570⟩,⟨⟨Z653,(R Z5071 u124 124),Z653,Z653⟩,⟨(R u62 Z1519 62),Z6857,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2515 57),(R (R Z7813 u44 44) u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3808⟩,⟨⟨Z875,Z5288,Z875,Z875⟩,⟨(R Z1813 u100 100),(R (R Z7032 u44 44) u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2740 u54 54) u61 61),Z4189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u66 66),(R Z5358 u100 100),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1902,(R Z7156 u52 52),Z1902,Z1902⟩,Z2863⟩,⟨⟨(R u7 Z317 7),(R Z4768 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5683 u100 100),Z1079,Z1079⟩,⟨(R u56 Z2049 56),Z7405,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3413⟩,⟨⟨(R (R Z488 u66 66) u76 76),Z4926,(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1313,Z6731,Z1313,Z1313⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z7677,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3661⟩,⟨⟨(R u7 Z713 7),Z5140,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7849 u44 44) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4506 u100 100) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5380 u124 124),Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7200 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨⟨(R u7 Z339 7),(R Z4795 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5725 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z7499 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471⟩,⟨⟨(R u28 Z554 28),Z4969,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 (R u27 Z1402 27) 28),Z6773,(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7723 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3719⟩,⟨⟨(R u71 Z749 71),(R Z5196 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1717,Z6911,Z1717,Z1717⟩,Z2644,(R Z3982 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z4659 u112 112),Z166,Z166⟩,⟨Z1012,(R Z5410 u124 124),Z1012,Z1012⟩,⟨(R u7 Z1981 7),(R Z7270 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z386,(R (R Z4852 u76 76) u112 112),Z386,Z386⟩,⟨(R u71 Z1167 71),(R Z5781 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z7584 u44 44),Z2171,Z2171⟩,Z3522⟩,⟨⟨Z629,(R Z5019 u124 124),Z629,Z629⟩,⟨Z1485,Z6823,Z1485,Z1485⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7789 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3775⟩,⟨⟨(R u1 Z823 1),(R (R Z5256 u100 100) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z6986,Z1768,Z1768⟩,Z2663,Z4077⟩⟩,⟨⟨⟨Z289,(R (R Z4739 u76 76) u100 100),Z289,Z289⟩,⟨Z1053,(R Z5655 u100 100),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z7314,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨Z440,(R (R Z4883 u76 76) u112 112),Z440,Z440⟩,⟨(R u96 Z1225 96),(R Z5858 u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2222,(R Z7623 u44 44),Z2222,Z2222⟩,Z3594⟩,⟨⟨Z664,Z5078,Z664,Z664⟩,⟨(R u27 Z1565 27),Z6863,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2524 57),(R Z7819 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3828⟩,⟨⟨Z885,Z5299,Z885,Z885⟩,⟨Z1817,Z7048,Z1817,Z1817⟩,Z2758,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4307 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,Z5364,Z944,Z944⟩,⟨Z1911,Z7162,Z1911,Z1911⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z4776 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1087,(R (R Z5689 u100 100) u112 112),Z1087,Z1087⟩,⟨(R (R Z2079 u100 100) u120 120),Z7455,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3425⟩,⟨⟨(R u27 Z503 27),Z4933,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6743,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,(R Z7682 u44 44),Z2295,Z2295⟩,Z3671⟩,⟨⟨(R u7 Z720 7),(R Z5150 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z6889,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2607 u118 118) u122 122),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4547 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),Z5386,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7223 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z343 7),(R Z4820 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5738,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z7518 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3491⟩,⟨⟨(R u28 Z563 28),(R Z4977 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1410 28),(R Z6789 u44 44),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2403,(R Z7729 u44 44),Z2403,Z2403⟩,Z3737⟩,⟨⟨Z769,(R Z5201 u112 112),Z769,Z769⟩,⟨Z1729,Z6926,Z1729,Z1729⟩,Z2648,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z4675,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R Z1020 u92 92),(R Z5523 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),(R Z7276 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4864 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5800 u112 112) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u122 122),(R Z7601 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3534⟩,⟨⟨Z641,Z5043,Z641,Z641⟩,⟨(R (R Z1496 u94 94) u125 125),Z6834,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7803,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u65 Z847 65),Z5268,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z7010,Z1787,Z1787⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4107⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4749 u76 76) u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1060,(R (R Z5661 u100 100) u124 124),Z1060,Z1060⟩,⟨Z2024,Z7364,Z2024,Z2024⟩,Z3372⟩,⟨⟨Z453,(R (R Z4892 u76 76) u124 124),Z453,Z453⟩,⟨(R u57 Z1242 57),Z6029,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z7630 u52 52),Z2232,Z2232⟩,Z3613⟩,⟨⟨Z679,(R Z5086 u124 124),Z679,Z679⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z6870 u44 44),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u121 Z2541 121),(R Z7825 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨Z894,(R Z5328 u100 100),Z894,Z894⟩,⟨Z1831,(R Z7064 u44 44),Z1831,Z1831⟩,(R (R Z2767 u118 118) u125 125),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4415 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),Z5368,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1921 u69 69),(R (R Z7168 u44 44) u52 52),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4785 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1101 u54 54),(R Z5698 u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2083,(R Z7472 u52 52),Z2083,Z2083⟩,Z3445⟩,⟨⟨(R Z541 u76 76),Z4941,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z6755,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7706,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u71 Z733 71),(R Z5165 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z6894,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2612 u118 118) u122 122),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4583 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,Z5392,Z997,Z997⟩,⟨Z1963,Z7242,Z1963,Z1963⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4839 u76 76) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5759 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R Z7548 u44 44),Z2131,Z2131⟩,Z3500⟩,⟨⟨Z611,(R Z4996 u100 100),Z611,Z611⟩,⟨Z1455,Z6809,Z1455,Z1455⟩,⟨(R u63 Z2411 63),Z7771,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3757⟩,⟨⟨Z780,Z5225,Z780,Z780⟩,⟨Z1746,(R Z6942 u44 44),Z1746,Z1746⟩,Z2655,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4703 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z5528 u100 100),Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R Z7283 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),(R Z4870 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1195 56),(R Z5819 u112 112),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2200,Z7607,Z2200,Z2200⟩,Z3550⟩,⟨⟨(R Z649 u69 69),(R Z5061 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u62 Z1507 62),Z6849,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7808 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R u65 Z854 65),Z5273,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z7026,Z1802,Z1802⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4757 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),(R Z5668 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u56 Z2033 56),(R Z7384 u44 44),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3378⟩,⟨⟨Z461,Z4905,Z461,Z461⟩,⟨(R u121 Z1271 121),Z6713,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z7654,Z2236,Z2236⟩,Z3642⟩,⟨⟨(R Z699 u94 94),Z5111,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1640 96),(R Z6874 u44 44),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2548 121),(R Z7832 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨Z901,(R Z5333 u112 112),Z901,Z901⟩,⟨Z1879,(R Z7080 u52 52),Z1879,Z1879⟩,Z2825,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u66 66),(R Z5355 u100 100),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1898,Z7146,Z1898,Z1898⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨(R u7 Z314 7),(R Z4763 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5680 u100 100) u112 112),Z1076,Z1076⟩,⟨(R u56 Z2042 56),(R Z7390 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3388⟩,⟨⟨Z476,Z4917,Z476,Z476⟩,⟨(R u28 Z1291 28),Z6726,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,Z7673,Z2241,Z2241⟩,Z3651⟩,⟨⟨Z705,(R Z5134 u100 100),Z705,Z705⟩,⟨Z1659,(R Z6880 u44 44),Z1659,Z1659⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7844 u44 44) u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4490 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z5376,Z970,Z970⟩,⟨Z1928,Z7197,Z1928,Z1928⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4792 u76 76) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z5713,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),(R Z7483 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3458⟩,⟨⟨(R u28 Z549 28),(R Z4950 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z6760 u44 44),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7720,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3713⟩,⟨⟨(R u71 Z745 71),(R Z5181 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z6899 u52 52),Z1706,Z1706⟩,Z2640,Z3885⟩⟩,⟨⟨⟨Z163,(R Z4642 u124 124),Z163,Z163⟩,⟨Z1006,(R (R Z5401 u112 112) u124 124),Z1006,Z1006⟩,⟨(R (R Z1975 u110 110) u118 118),Z7265,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127)⟩,⟨⟨(R u71 Z368 71),(R (R Z4844 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5772 u112 112) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),(R Z7576 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3517⟩,⟨⟨Z625,(R Z5010 u124 124),Z625,Z625⟩,⟨(R Z1472 u61 61),(R Z6814 u44 44),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7784,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3762⟩,⟨⟨Z811,(R (R Z5251 u100 100) u112 112),Z811,Z811⟩,⟨(R Z1763 u66 66),Z6966,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2660,Z4059⟩⟩,⟨⟨⟨Z269,(R Z4734 u76 76),Z269,Z269⟩,⟨Z1047,(R (R Z5570 u112 112) u124 124),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R Z7292 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3337⟩,⟨⟨(R u65 Z430 65),(R Z4878 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1213 96),(R (R Z5841 u112 112) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2217,Z7618,Z2217,Z2217⟩,Z3585⟩,⟨⟨Z654,Z5074,Z654,Z654⟩,⟨(R u62 Z1520 62),Z6858,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2516 57),(R Z7814 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3823⟩,⟨⟨Z879,(R Z5290 u124 124),Z879,Z879⟩,⟨(R Z1814 u100 100),Z7038,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2741 u54 54) u61 61),Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4295,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z926 27),(R Z5359 u100 100),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1903,Z7158,Z1903,Z1903⟩,Z2864⟩,⟨⟨(R u71 Z319 71),(R Z4770 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1081,(R (R Z5685 u100 100) u124 124),Z1081,Z1081⟩,⟨Z2052,Z7417,Z2052,Z2052⟩,Z3415⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z4927,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1322,Z6732,Z1322,Z1322⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z7678 u44 44),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3663⟩,⟨⟨(R u7 Z714 7),(R Z5141 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z6886,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,(R Z7850 u44 44),Z2589,Z2589⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4535,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z975 28),Z5382,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1946 u46 46),Z7209,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4797 u76 76) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5727,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z7506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨Z557,(R Z4972 u112 112),Z557,Z557⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z6775 u44 44),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R Z2347 u125 125),(R Z7725 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3722⟩,⟨⟨(R u71 Z751 71),Z5197,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z6912,Z1723,Z1723⟩,Z2645,(R Z3985 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z4665 u112 112) u124 124),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1015,(R Z5413 u124 124),Z1015,Z1015⟩,⟨(R u7 Z1984 7),Z7272,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z387,(R (R Z4857 u76 76) u124 124),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5784 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z7586 u52 52),Z2177,Z2177⟩,Z3524⟩,⟨⟨Z631,Z5031,Z631,Z631⟩,⟨Z1487,(R Z6825 u44 44),Z1487,Z1487⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z7792 u44 44) u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3776⟩,⟨⟨(R u65 Z840 65),(R Z5261 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z6987,Z1771,Z1771⟩,Z2664,Z4079⟩⟩,⟨⟨⟨Z293,(R Z4741 u76 76),Z293,Z293⟩,⟨Z1054,(R (R Z5656 u100 100) u112 112),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z7326,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355⟩,⟨⟨Z446,(R (R Z4885 u76 76) u112 112),Z446,Z446⟩,⟨(R Z1231 u120 120),(R Z5864 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2223,(R Z7625 u52 52),Z2223,Z2223⟩,Z3595⟩,⟨⟨(R Z674 u46 46),(R Z5081 u112 112),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6865 u44 44),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 Z2525 57),Z7820,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3829⟩,⟨⟨Z886,(R Z5301 u124 124),Z886,Z886⟩,⟨Z1819,(R Z7049 u44 44),Z1819,Z1819⟩,Z2761,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4379,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z5365,Z947,Z947⟩,⟨Z1914,(R Z7163 u44 44),Z1914,Z1914⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z4778 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1088,Z1088⟩,⟨(R (R Z2080 u112 112) u120 120),Z7462,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3427⟩,⟨⟨Z506,(R Z4935 u124 124),Z506,Z506⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6744 u44 44),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2310,(R (R Z7683 u44 44) u52 52),Z2310,Z2310⟩,Z3672⟩,⟨⟨(R u7 Z722 7),Z5151,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6890,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2608 u118 118) u122 122),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4571,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5388 u124 124),Z982,Z982⟩,⟨Z1951,Z7224,Z1951,Z1951⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z344 7),(R Z4822 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5741 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z7533,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3493⟩,⟨⟨Z599,(R Z4992 u100 100),Z599,Z599⟩,⟨(R u28 Z1414 28),(R Z6791 u52 52),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 Z2404 63),(R Z7732 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3739⟩,⟨⟨Z771,Z5202,Z771,Z771⟩,⟨Z1735,(R Z6928 u44 44),Z1735,Z1735⟩,Z2649,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4687 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5524 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z7278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317⟩,⟨⟨(R u1 Z405 1),(R (R Z4866 u76 76) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R Z5805 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7603 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3545⟩,⟨⟨Z644,(R Z5052 u124 124),Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6835 u44 44),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7804 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3784⟩,⟨⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z7016,Z1788,Z1788⟩,(R (R Z2715 u100 100) u120 120),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4752 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1062,(R Z5664 u100 100),Z1062,Z1062⟩,⟨Z2030,Z7371,Z2030,Z2030⟩,Z3373⟩,⟨⟨Z456,(R (R Z4896 u76 76) u124 124),Z456,Z456⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6469,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2233,(R Z7632 u52 52),Z2233,Z2233⟩,Z3620⟩,⟨⟨Z680,(R Z5103 u100 100),Z680,Z680⟩,⟨(R u96 Z1581 96),Z6871,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2542 121),(R Z7827 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨Z895,Z5329,Z895,Z895⟩,⟨(R (R Z1839 u44 44) u52 52),Z7076,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R Z2769 u118 118) u125 125),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4470 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z5369,Z966,Z966⟩,⟨(R Z1922 u69 69),(R Z7169 u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z4787 u76 76) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1102 u54 54),(R (R Z5700 u100 100) u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2086 57),Z7474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3446⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4942,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6756,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7708 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u71 Z736 71),Z5168,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z6895,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2613,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4603,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z5393,Z999,Z999⟩,⟨(R (R Z1971 u110 110) u118 118),Z7247,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z4840 u76 76) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5764,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z7557 u44 44),Z2136,Z2136⟩,Z3501⟩,⟨⟨Z615,(R Z4998 u100 100),Z615,Z615⟩,⟨Z1461,Z6810,Z1461,Z1461⟩,⟨(R u63 Z2413 63),Z7776,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3758⟩,⟨⟨(R Z783 u32 32),Z5231,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1755,Z6953,Z1755,Z1755⟩,Z2656,(R (R Z4041 u76 76) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z4713 u124 124),Z247,Z247⟩,⟨Z1032,(R (R Z5530 u100 100) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z7285 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨(R u65 Z422 65),(R Z4872 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1198 56),(R (R Z5821 u112 112) u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2204,Z7612,Z2204,Z2204⟩,Z3563⟩,⟨⟨(R Z650 u69 69),Z5063,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 Z1509 62),Z6850,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,Z7809,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R u65 Z856 65),(R Z5275 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,(R Z7027 u44 44),Z1803,Z1803⟩,Z2719,Z4150⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4758 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1072 u69 69),(R (R Z5670 u100 100) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2035,Z7385,Z2035,Z2035⟩,Z3382⟩,⟨⟨Z462,Z4907,Z462,Z462⟩,⟨(R u121 Z1279 121),Z6715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z7661,Z2237,Z2237⟩,Z3644⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5127 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6876 u52 52),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2550 121),(R Z7835 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3858⟩,⟨⟨Z903,Z5334,Z903,Z903⟩,⟨Z1893,Z7101,Z1893,Z1893⟩,(R u56 Z2826 56),(R Z4267 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28925 ok28925)
