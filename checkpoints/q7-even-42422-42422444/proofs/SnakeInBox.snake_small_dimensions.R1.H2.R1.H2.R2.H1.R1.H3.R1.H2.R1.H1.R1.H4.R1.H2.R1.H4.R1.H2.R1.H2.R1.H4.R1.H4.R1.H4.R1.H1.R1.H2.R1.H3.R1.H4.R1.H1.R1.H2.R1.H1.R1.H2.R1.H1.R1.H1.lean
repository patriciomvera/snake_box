import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7674737344151785357360) (lf 155653)) (node (lf 6375858207) (lf 9150593950447406153752) (lf 6375858207) (lf 6375858207)) (node (lf 14295867589) (lf 9150422830154240180278) (lf 14295867589) (lf 14295867589)) (node (lf 15772475619) (lf 1130517869235929162) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 3441009) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 9150620974244193681436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150548947436481200212) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 7674539165976971395084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 125353654517800) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 1026943867054456872) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 1130514566271811592) (lf 14430150867) (lf 14430150867)) (node (lf 958517) (lf 855780690384781334) (lf 958517) (lf 958517))) (node (node (lf 5972893719) (lf 774702701744554008) (lf 5972893719) (lf 5972893719)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 137999447048224) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 8191102054232423186464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3490125) (lf 7969930293024530235454) (lf 1204359)) (node (lf 123705863954585) (lf 1008892084880736284) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736550504854511622) (lf 9150593966940080570422) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 56631493189671) (lf 5903624711100845686792) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786647049) (lf 819754091852234792) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 8634085150467459645526) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796782) (lf 7674737324360576057356) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161240211) (lf 837769590141796359) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 6862999537914772619308) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 1130507969470382092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 936856480001851414) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757994471572) (lf 8264916047727113371672) (lf 118757994471572) (lf 118757994471572)) (node (lf 4228341815) (lf 8264979113515059462196) (lf 4228341815) (lf 4228341815)) (node (lf 15101304989) (lf 1130517866685792292) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 8781541979780278698016) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 8781560015069509140550) (lf 2483200005)) (node (lf 11208532131) (lf 8486313007608072929308) (lf 11208532131) (lf 11208532131)) (node (lf 1630345) (lf 9150593969139103825978) (lf 1630345) (lf 1630345)) (node (lf 16712081639) (lf 747672307753074696) (lf 16712081639) (lf 16712081639))) (node (node (lf 385055) (lf 83571943735320) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 1026920777309929512) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8855473106447699329120) (lf 16040714443) (lf 16040714443)) (node (lf 16175177937) (lf 7674584206371291693076) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 1053954472319729740) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 9150404810258172526636) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 1130514567077117972) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056413) (lf 7010483408616565243930) (lf 2056413) (lf 2056413))) (node (node (lf 837756402512576650) (lf 6863008534118911098904) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 516145) (lf 8634031088580233429044) (lf 516145) (lf 516145)) (node (lf 123160269340830) (lf 138001997414442) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211553) (lf 7010555472807673069606) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 8855274910680699322396) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181295691) (lf 8855401037858544992332) (lf 7181295691) (lf 7181295691)) (node (lf 9224444023324234498250) (lf 8191246156226359771144) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695903) (lf 954848891969896476) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1053954470104891432) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 138001997799494) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 87963749056534) (lf 679987) (lf 679987))) (node (node (lf 7822230220957885309060) (lf 1117015861950873696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120623145) (lf 8855392013067104190508) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509781) (lf 138004682096662) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303889133792) (lf 7305793443383040573466) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 88521223348365) (lf 7896161310237346398232) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1130512370872401982) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 972881979022753834) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 8781560002974881234992) (lf 286731)) (node (lf 12819095707) (lf 9150611964845915668504) (lf 12819095707) (lf 12819095707)) (node (lf 14295801989) (lf 9150503894947532996662) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 1130534361910591562) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 819750800901554310) (lf 810742494416699432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 8855446078252865290324) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960551) (lf 7453205258689818394636) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940553) (lf 131950455947304) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 1117015860944044072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 936845484885409814) (lf 2007221) (lf 2007221))) (node (node (lf 48929945329673) (lf 918817891967893528) (lf 48929945329673) (lf 48929945329673)) (node (lf 16778748058) (lf 9150638997438796218412) (lf 16778748058) (lf 16778748058)) (node (lf 9150593986187843240088) (lf 1130512368859136032) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3178765) (lf 7969786161343779700768) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260753) (lf 8781623061066245931070) (lf 1597579)) (node (lf 123705863905425) (lf 6715389547731715719196) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 8634112154473037873206) (lf 15503843527) (lf 15503843527)) (node (lf 13208400242012121219110) (lf 747672307484508168) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32438747504683) (lf 963869282075574312) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 8855464093750886432854) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 963870384875814966) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 8264952087519248678956) (lf 3557187605) (lf 3557187605)) (node (lf 52232775721031) (lf 1130517865075179532) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 936857579513495574) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8855211858086892765208) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 9150422829054728552500) (lf 4228341815) (lf 4228341815)) (node (lf 1008927826794610844) (lf 1130500274633703462) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227927) (lf 8191291205416773091360) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 8191327255104513048646) (lf 10000343173)) (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 14564237449) (lf 8855473085556978401338) (lf 14564237449) (lf 14564237449)) (node (lf 2040037) (lf 8191102041038283653128) (lf 2040037) (lf 2040037))) (node (node (lf 1187979) (lf 837753102903230488) (lf 1187979) (lf 1187979)) (node (lf 11068316686594672459788) (lf 1116992771199516712) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781650092566125297862) (lf 9150666047623862812768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952497) (lf 8191246162823429537812) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516071190661) (lf 1008922873824018516) (lf 99516071190661) (lf 99516071190661)) (node (lf 65425170161687) (lf 9150422824656682041388) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 137999044263958) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 8781370839695903424538) (lf 1941725) (lf 1941725))) (node (node (lf 33537319477275) (lf 8633895965198249279512) (lf 33537319477275) (lf 33537319477275)) (node (lf 499745) (lf 8412679166894570913844) (lf 499745) (lf 499745)) (node (lf 1843297) (lf 138003608223786) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 8781442903887011250214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 1026919682631049378) (lf 8486457122796149047324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129206509478091) (lf 9150593979034708475980) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498763978) (lf 8191327221019652587528) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1008922871206674472) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 1130480481410842632) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 936836688792256534) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279848181766) (lf 1117019160754192486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120606761) (lf 8486466138791496826924) (lf 8120606761) (lf 8120606761)) (node (lf 15101272279) (lf 137999044395034) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 7674737332057157451802) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084556) (lf 8634031073187070640152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 9150620987438333214772) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 1130525565012131902) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309873) (lf 936857579513495594) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 8781623053369664536624) (lf 548899)) (node (lf 1318945) (lf 9150638986443679940632) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 8634031089679745056822) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603345245797105700) (lf 1130525566756962392) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 954857684640038952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 9150611997831264501844) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 7969732107153134878732) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638256168252833928) (lf 819754097288069172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275027628) (lf 1117018059967332392) (lf 131953275027628) (lf 131953275027628)) (node (lf 12544308436063486623812) (lf 1130491476795719692) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 882809985133166614) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 1026904284635398168) (lf 5972959257) (lf 5972959257)) (node (lf 4094124061) (lf 8412535051706494795828) (lf 4094124061) (lf 4094124061)) (node (lf 5570650139) (lf 1130525562998865952) (lf 5570650139) (lf 5570650139)) (node (lf 3326221) (lf 7674701306558673305632) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7969903274725300846660) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 7895981168451274506268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027382981) (lf 9150639002936354357302) (lf 14027382981) (lf 14027382981)) (node (lf 16040911015) (lf 999873890375352328) (lf 16040911015) (lf 16040911015))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 1053941275965161512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 9150621006130030886998) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 720657306387398676) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83417800140907063963435012) (lf 1116992772206690358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 8855247897879028072492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1130488178797658132) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018073) (lf 972888576092618774) (lf 17249018073) (lf 17249018073))) (node (node (lf 3959644179) (lf 7822230218754297856024) (lf 3959644179) (lf 3959644179)) (node (lf 105015844192430) (lf 8486421107193269551156) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338135) (lf 1130514568285077542) (lf 6510338135) (lf 6510338135)) (node (lf 3162395) (lf 6494001601647080685604) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8191291228506517274698) (lf 11074117765)) (node (lf 55528894308389) (lf 8855256896282189807644) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712265) (lf 8265096220299510841420) (lf 1712265) (lf 1712265)) (node (lf 61030076801099) (lf 7453277314084833198088) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 963853892201398296) (lf 1695889) (lf 1695889)) (node (lf 129754184655012) (lf 1035930175722176552) (lf 129754184655012) (lf 129754184655012)) (node (lf 62127843418129) (lf 9150666050922397696102) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 8191327227616722354196) (lf 974965) (lf 974965))) (node (node (lf 117108525670533) (lf 1117009263874179079) (lf 117108525670533) (lf 117108525670533)) (node (lf 16510337207) (lf 8412634126500250615852) (lf 16510337207) (lf 16510337207)) (node (lf 66526963769431) (lf 16844668950) (lf 66526963769431) (lf 66526963769431)) (node (lf 7449862207) (lf 972862187813290010) (lf 7449862207) (lf 7449862207))) (node (node (lf 10478020867438799962124) (lf 9150422813661565763608) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 9150548929844295155764) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1130514568956166192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 8191246172719034187814) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026919682631049348) (lf 8265105201110486532124) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634004080183119200394) (lf 9150621000632472748108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 882782497342144524) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731785) (lf 112159246352424) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1080980466318344232) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1130491476527284232) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 855775192826560534) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 1117024658043895920) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120508441) (lf 8412724198492798189612) (lf 8120508441) (lf 8120508441)) (node (lf 14564384921) (lf 1130512368456482842) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 7674755346455666966554) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 8486466127796380549144) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 7527109351664846848054) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 1130517868833275972) (lf 1859683) (lf 1859683)) (node (lf 3178809) (lf 972891874627551274) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 7674737351848366751806) (lf 1204357)) (node (lf 6509830169) (lf 819740897712603164) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883331) (lf 8634040096878999814198) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369543845) (lf 7453115184498247565320) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670247) (lf 1035922479140667432) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 9150639019429028773972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 972854491231895564) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011216) (lf 1080992560946429992) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311307415701) (lf 137998104870924) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 999903577189629974) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280490633) (lf 1116976278524985368) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 9150404814656219037748) (lf 4094074925) (lf 4094074925)) (node (lf 190221015138330) (lf 1130500274499485732) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260687) (lf 7674728328156437577760) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 2885984291) (lf 7527082315773431414812) (lf 2885984291) (lf 2885984291)) (node (lf 1712327) (lf 9150539925943575281722) (lf 1712327) (lf 1712327)) (node (lf 9076870067985174806694) (lf 8191075019440519381000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 918834384642424872) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 8634103170363527299168) (lf 14966989007) (lf 14966989007)) (node (lf 16175194321) (lf 999880487445118996) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190675) (lf 1053944576446644282) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 137998641741844) (lf 122610110881991) (lf 122610110881991)) (node (lf 958525) (lf 999917870841004054) (lf 958525) (lf 958525))) (node (node (lf 6862900449933387776138) (lf 8486313005409049673752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 7896161325630509187124) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162959) (lf 1130534359494672422) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 7969849213937586257956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 8781623070961850581072) (lf 13221798021)) (node (lf 99517413499043) (lf 7896044218846057807900) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 9150539935839179931724) (lf 5302231115) (lf 5302231115)) (node (lf 1630363545429098570) (lf 7969849198544423469064) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 1053925885017407512) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 954875276826345512) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 137999716098084) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974931) (lf 936833390257324054) (lf 974931) (lf 974931))) (node (node (lf 7822122132367603810436) (lf 1035945571099918422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421721) (lf 7896161321232462676012) (lf 3691421721) (lf 3691421721)) (node (lf 53332287332377) (lf 138002265882646) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014103650366) (lf 7674638252865355120666) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88521223397517) (lf 8412634115505134338072) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570617411) (lf 8855446060660679245876) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401054597152) (lf 1130525564072607792) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244331) (lf 8781623047872106397734) (lf 3244331) (lf 3244331)))) (node (node (node (lf 684626317392527492) (lf 3211631) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 8855446047466539712540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 8412679184486756958292) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 972854491231731724) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 117656804573224) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 1035945568885194792) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 1126035163149254866) (lf 96760244813846) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 2214797335) (lf 8412417942723020161048) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 9150593961442522431532) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493337) (lf 1130525562596212762) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 8191327230915257237530) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 8412724187497681911832) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 8412553067204515938358) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 1130517868967493702) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 7969849220534656024624) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7969885249331675054128) (lf 286725)) (node (lf 10805829787) (lf 8486529178191163850776) (lf 10805829787) (lf 10805829787)) (node (lf 15369609413) (lf 7822338321638029361206) (lf 15369609413) (lf 15369609413)) (node (lf 15504007363) (lf 1130522267282505802) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3457393) (lf 1155211) (lf 1155211)) (node (lf 100617059360931) (lf 8855491083462813499420) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061920104516) (lf 8412724220483030745172) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584211051) (lf 8781343810401557757964) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940557) (lf 126452897726504) (lf 14026940557) (lf 14026940557)) (node (lf 7583703085) (lf 1035951066443415592) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 1130517864806744072) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 882802288551657494) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 810731499300388888) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584834534455804051482) (lf 8855473077860397006892) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272217) (lf 1130500274231050272) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3178833) (lf 8191291221909447508030) (lf 1597575)) (node (lf 88521223381137) (lf 1080949679992406044) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821735768159698950) (lf 8486529194683838267446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780423) (lf 7010429355525432049672) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 2751766537) (lf 837768490630152232) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 8855446079352376918102) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913600174) (lf 8781541968785162420236) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 115459056894099) (lf 837769595577647158) (lf 115459056894099) (lf 115459056894099)) (node (lf 3959873587) (lf 7527082324569524437036) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1130511268005314572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 972885277557686294) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757524668552) (lf 8412490000317058220056) (lf 118757524668552) (lf 118757524668552)) (node (lf 4228341807) (lf 8412553066105004310580) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 1130525563267301412) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 7674755349754201849888) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7969930297422576746566) (lf 4630683653)) (node (lf 15235063971) (lf 8633886960198017777692) (lf 15235063971) (lf 15235063971)) (node (lf 1712325) (lf 8634103149472806371386) (lf 1712325) (lf 1712325)) (node (lf 1974503) (lf 6494001586253917896712) (lf 1974503) (lf 1974503))) (node (node (lf 647199) (lf 83572212170776) (lf 647199) (lf 647199)) (node (lf 33538393350181) (lf 1035927976698888232) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972615) (lf 9150621011627589025888) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 8191093040436098662420) (lf 16175177905) (lf 16175177905))) (node (node (lf 86321931657349) (lf 1080976070084001868) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307680279) (lf 7527109346167288709164) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108004270019068102) (lf 1130517865612050452) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105581) (lf 7305631313796454940698) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 7527091320773662916632) (lf 1286173) (lf 1286173)) (node (lf 516129) (lf 8855392017465150701620) (lf 516129) (lf 516129)) (node (lf 123160269275294) (lf 138002265882666) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244321) (lf 7453277330577507614758) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 9150422815860589019164) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181262915) (lf 9150548943038434689100) (lf 7181262915) (lf 7181262915)) (node (lf 1126030764565946594) (lf 7674755336560062316552) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1695919) (lf 963856091224653852) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1080976068271767592) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 138002266234954) (lf 15101206733) (lf 15101206733)) (node (lf 13651122103079349665842) (lf 792721498568917014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84022336846697872777953286) (lf 1117018060974129252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434217) (lf 9150539918246993887276) (lf 434217) (lf 434217)) (node (lf 14564384981) (lf 1130491477735243802) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 7674728324857902694426) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 8265096191712208519192) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 9150611980239078457396) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 1130514569895690302) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 1071961172301299754) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7969930285327948841008) (lf 548875)) (node (lf 14966579355) (lf 8634112137980363456536) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 8265096208204882935862) (lf 15369543813) (lf 15369543813)) (node (lf 8634112179769926238370) (lf 1130522267685158992) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 24740152582149) (lf 3359091) (lf 24740152582149) (lf 24740152582149)) (node (lf 1035923583015338118) (lf 819749693805658152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833871) (lf 7674566187574735667212) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879587985) (lf 136348502523944) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 1035953265466703912) (lf 132503030849709) (lf 132503030849709)) (node (lf 963886882651390098) (lf 1130484879725854732) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023543) (lf 972874282441244694) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 954846689523728408) (lf 5972893717) (lf 5972893717)) (node (lf 499771) (lf 9150666019036560490540) (lf 499771) (lf 499771)) (node (lf 6376022091) (lf 1130514567882424352) (lf 6376022091) (lf 6376022091)) (node (lf 3195149) (lf 8191147090228696973344) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3293521) (lf 8781650082664010203198) (lf 1335443)) (node (lf 725166411895472272) (lf 6862963500321660567580) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15503909063) (lf 8855473083357955145782) (lf 15503909063) (lf 15503909063)) (node (lf 13208400242012120989734) (lf 855758700152012808) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 1008905279020367912) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9150611998930776129622) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 8781587004781436207116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 1008906381149601846) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074917) (lf 8412526040109193527340) (lf 4094074917) (lf 4094074917)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147481) (lf 972886377069330454) (lf 8121147481) (lf 8121147481))) (node (node (lf 1946378259) (lf 9150359763266782461976) (lf 1946378259) (lf 1946378259)) (node (lf 4228341807) (lf 7896125296833490157620) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8781587015776552484896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 8781623065464292442182) (lf 11074084997)) (node (lf 55528088969251) (lf 7527091322972686172188) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613961) (lf 9150620990736868098106) (lf 1613961) (lf 1613961)) (node (lf 2040049) (lf 8781397851398063046664) (lf 2040049) (lf 2040049))) (node (node (lf 1187975) (lf 918817896196046872) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 954865381221548072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 8781541973183208931348) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 1053958868151468043) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 137999446966294) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058959936815324) (lf 7969741122048971030554) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 15944730714125) (lf 8855256894083166552088) (lf 15944730714125) (lf 15944730714125)) (node (lf 401441) (lf 8486466143189543338036) (lf 401441) (lf 401441)) (node (lf 53332690018385) (lf 138004682096682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 7969849215037097885734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 8634031075386093895708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 9150611993433217990732) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177963) (lf 8781623031379431981064) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731789) (lf 98965106622504) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1026937269984591912) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1130484879457419272) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 972865486348091414) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279781031942) (lf 1080992562758418538) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 335897) (lf 8634040091381441675308) (lf 335897) (lf 335897)) (node (lf 136904298930391) (lf 1130500273828397082) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227907) (lf 7969885237237047148570) (lf 3227907) (lf 3227907))) (node (node (lf 990878240020267148) (lf 8855392002071987912728) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021443) (lf 8855491096656953032756) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005126304) (lf 1130534361105285182) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424565) (lf 972886377069330474) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8781650074967428808752) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 9150666008041444212760) (lf 2214830105) (lf 2214830105)) (node (lf 125908377182341) (lf 9150539923744552026166) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604253569890156580) (lf 1130534362850115672) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 963864884028997672) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 8634112170965712289876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 8191093036038052151308) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 819754097556504628) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 1053968763756265512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308436063486623764) (lf 1130493675819008012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974951) (lf 891817184522125334) (lf 974951) (lf 974951))) (node (node (lf 5972893705) (lf 1035911484024356888) (lf 5972893705) (lf 5972893705)) (node (lf 499765) (lf 8486322028001467220020) (lf 499765) (lf 499765)) (node (lf 190221820510282) (lf 1130534359092019232) (lf 190221820510282) (lf 190221820510282)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3424597) (lf 7969930296323065118788) (lf 1089541)) (node (lf 1008894837687255184) (lf 8412490002516081475612) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14564253893) (lf 9150666024534118629430) (lf 14564253893) (lf 14564253893)) (node (lf 16577781927) (lf 7969687068957837836296) (lf 16577781927) (lf 16577781927))) (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 90068884532267570048622602) (lf 1080962874132037672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 8855491115348650704982) (lf 7449862223) (lf 7449862223)) (node (lf 202317723467824) (lf 792714901499068436) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 83418980732527781374738436) (lf 1116992772475125814) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16376045732) (lf 9150395803058917769260) (lf 16376045732) (lf 16376045732)) (node (lf 103367511432038939215151174) (lf 1130491477332590612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 972891874627551254) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85231410240267290920763402) (lf 7896017195049270280216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192414) (lf 8633995059783214399540) (lf 105015844192414) (lf 105015844192414)) (node (lf 778327) (lf 1130517866820010022) (lf 778327) (lf 778327)) (node (lf 3195163) (lf 7969741127546529169444) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 8781587038866296668234) (lf 13221601413)) (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777801) (lf 8412670172889455689804) (lf 1777801) (lf 1777801)) (node (lf 61030076801067) (lf 7969786148149640167432) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302667) (lf 1008889888475185176) (lf 1302667) (lf 1302667)) (node (lf 129754184654988) (lf 1053944574500093992) (lf 129754184654988) (lf 129754184654988)) (node (lf 12396644407632502292496) (lf 9150666053121420951658) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958563) (lf 8781623037976501747732) (lf 958563) (lf 958563))) (node (node (lf 117110136348821) (lf 1117009264881107028) (lf 117110136348821) (lf 117110136348821)) (node (lf 16510279846) (lf 8633995055385167888428) (lf 16510279846) (lf 16510279846)) (node (lf 53332287348761) (lf 138000520839190) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640652382) (lf 999883785980166170) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10478020865789331144716) (lf 7822338305145354944536) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033730115) (lf 8412724202890844700724) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 936845487368699952) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408169) (lf 8781559997477323096102) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740061028098951421958) (lf 3391851) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228362) (lf 9150639015030982262860) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175177957) (lf 891789696731103244) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 112159514787880) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 1130493675550572552) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 972868784883023894) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 702645107438092312) (lf 1677910037) (lf 1677910037)) (node (lf 11511308763640348606488) (lf 8486511174787770613804) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 136903762043033) (lf 1130514567479771162) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293443) (lf 7969930273233320935450) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 8634040080386325397528) (lf 2214846487) (lf 2214846487)) (node (lf 11953940561512599404548) (lf 7822257256844736544822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 1130525565414785092) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 999913472794427434) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 7969885257028256448574) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 837755296490520604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027664488512300269574) (lf 9150548930943806783542) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074083391570215076) (lf 7674476113383164837896) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 1053936877918584872) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 9150666041026793046100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411994831) (lf 7305703363693911605260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 1053941275965161483) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 1117021358502264872) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 792710508083281932) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 1071961172301299734) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394313) (lf 6641602569237720039448) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094074909) (lf 7527109350565335220276) (lf 4094074909) (lf 4094074909)) (node (lf 1558297153620230170) (lf 1130507971080994852) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3293455) (lf 8781532972581023940640) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 8781623064364780814404) (lf 4630585349)) (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 8265105217603160948794) (lf 14027382921) (lf 14027382921)) (node (lf 16175128805) (lf 6125057697579801018376) (lf 16175128805) (lf 16175128805))) (node (node (lf 253963) (lf 3539327) (lf 253963) (lf 253963)) (node (lf 33538393350187) (lf 954863182198259752) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 8855464099248444571744) (lf 16040730831) (lf 16040730831)) (node (lf 16175194289) (lf 7010483405318030360596) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235091) (lf 1053944576715079738) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309031) (lf 8412535047308448284716) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 1130500273425743892) (lf 122609976631495) (lf 122609976631495)) (node (lf 25502318652) (lf 1071975465952673814) (lf 25502318652) (lf 25502318652))) (node (node (lf 711654513434574986) (lf 8633886957998994522136) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 516157) (lf 8265096207105371308084) (lf 516157) (lf 516157)) (node (lf 123710025162911) (lf 138000520839210) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 7969876235535350530084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8781650096957661364312) (lf 1105927)) (node (lf 125905692565667) (lf 8412553052910864777244) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996995) (lf 8265105227498765598796) (lf 5167996995) (lf 5167996995)) (node (lf 1630363545429098538) (lf 7453367386077380771848) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 963882476215304232) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 137999850315814) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 972862187813158934) (lf 974899) (lf 974899))) (node (node (lf 7822230220957885309074) (lf 1053959969877868630) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 450601) (lf 8265096202707324796972) (lf 450601) (lf 450601)) (node (lf 66526426865689) (lf 138002668584982) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018097) (lf 7969786158045244817434) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682651) (lf 8633995044390051610648) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 9150593965840568942644) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 1071953476190060592) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260715) (lf 8781650069469870669862) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 8486466160781729382484) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 693631311247785996) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 117657073008680) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1053959967663112232) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 1130507969201946632) (lf 696403) (lf 696403)) (node (lf 991349) (lf 114354578341910) (lf 991349) (lf 991349))) (node (node (lf 48930482233367) (lf 8486204919017992585240) (lf 48930482233367) (lf 48930482233367)) (node (lf 33539064422427) (lf 8486529189186280128556) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 1130534358689366042) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 8781623041275036631066) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 8486511163792654336024) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 8486340043499488362550) (lf 14295802051) (lf 14295802051)) (node (lf 15772459235) (lf 1130522267014070342) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 8191210149419573297200) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 8191246178216592326704) (lf 548869)) (node (lf 12819112095) (lf 8634103130781108699160) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 8412634131997808754742) (lf 13758931077) (lf 13758931077)) (node (lf 15504007331) (lf 999910175803162698) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 9150638988642703196188) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 8486511196778003169364) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211047) (lf 6493974566855176880140) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 128651921014824) (lf 10805715081) (lf 10805715081)) (node (lf 7583703081) (lf 1053965465221333032) (lf 7583703081) (lf 7583703081)) (node (lf 14295916691) (lf 1130522262853320712) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 891809487940616214) (lf 2007269) (lf 2007269))) (node (node (lf 2214797333) (lf 819738698689347608) (lf 2214797333) (lf 2214797333)) (node (lf 16778772667) (lf 9150620983040286703660) (lf 16778772667) (lf 16778772667)) (node (lf 136904298930329) (lf 1130507970812559392) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3211601) (lf 8781587032269226901566) (lf 1204363)) (node (lf 123705863938201) (lf 1116978477548240924) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503777987) (lf 8855464076158700388406) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670217) (lf 918833285130780712) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 8191264172823892541452) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 918834388870463542) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1130512367516958732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 1071964470836232214) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757994471560) (lf 8486276976612030644248) (lf 118757994471560) (lf 118757994471560)) (node (lf 516155) (lf 8486340042399976734772) (lf 516155) (lf 516155)) (node (lf 14832803997) (lf 1130534359360454692) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 8781559994178788212768) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 8191291226307494019142) (lf 4630814725)) (node (lf 15235080355) (lf 8855247889082935050268) (lf 15235080355) (lf 15235080355)) (node (lf 14027366537) (lf 9150611983537613340730) (lf 14027366537) (lf 14027366537)) (node (lf 2040039) (lf 7453232278088559411208) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 810731504870522904) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1053942375476805672) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 8855491120846208843872) (lf 16040714439) (lf 16040714439)) (node (lf 132507057660081) (lf 7969786154746709934100) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339658901) (lf 1117004867103031372) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 7896044227642150830124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101254) (lf 1130525562193559572) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105565) (lf 7969714100451206758426) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236565) (lf 8412535036313332006936) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228259873) (lf 9150539922645040398388) (lf 4228259873) (lf 4228259873)) (node (lf 1008928926440472734) (lf 138002668585002) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277089) (lf 7969786164642314584102) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 9150503880653881835548) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 8634085144969901506636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764565946570) (lf 7969930263337716285448) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 7600842271574581133446) (lf 1053928081825431563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 1117004865827602472) (lf 4228243499) (lf 4228243499)) (node (lf 16174948557) (lf 138003608412254) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 855771894291628054) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 1117018061242564708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434201) (lf 8265105209906579554348) (lf 434201) (lf 434201)) (node (lf 136903762043093) (lf 1130493676758532122) (lf 136903762043093) (lf 136903762043093)) (node (lf 3187075) (lf 8781532969282489057306) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 8412670144302153367576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 8634112153373526245428) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191888) (lf 1130517868430622782) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178801) (lf 891820483057057834) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 8781587024572645507120) (lf 286739)) (node (lf 14966841503) (lf 9150620972045170425880) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8412670160794827784246) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1130525566220091472) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3391859) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035927981061849222) (lf 837764092583575592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8634103163766457532500) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 7969714092754625363980) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027071633) (lf 136348770959400) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 1053967664244621352) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 137998104707084) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 999895880608120854) (lf 991351) (lf 991351))) (node (node (lf 2214797321) (lf 963853888912687128) (lf 2214797321) (lf 2214797321)) (node (lf 4094124085) (lf 6863008549512073887796) (lf 4094124085) (lf 4094124085)) (node (lf 6376022043) (lf 1130517866417356832) (lf 6376022043) (lf 6376022043)) (node (lf 3244301) (lf 8781442900588476366880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342673) (lf 7674737355146901635140) (lf 1597587)) (node (lf 1008894837821505688) (lf 7527046286976412385308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023044291) (lf 9150620988537844842550) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 891787497707847688) (lf 15504007335) (lf 15504007335))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 1026919677798285352) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8634112172065223917654) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713616) (lf 8191327223218675843084) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074901) (lf 8486313016404165951532) (lf 4094074901) (lf 4094074901)) (node (lf 48934106488855) (lf 1130534357749841932) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 1071965570347876374) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3959660571) (lf 6715425574329711493144) (lf 3959660571) (lf 3959660571)) (node (lf 105015911309487) (lf 8265060178308352278580) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338135) (lf 1130511269750145062) (lf 6510338135) (lf 6510338135)) (node (lf 3293463) (lf 8191327234213792120864) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 8781650087062056714310) (lf 13221568645)) (node (lf 29140078370853) (lf 8412535038512355262492) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777873) (lf 8855491099955487916090) (lf 1777873) (lf 1777873)) (node (lf 136355549855972) (lf 792708304429465608) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1302673) (lf 954846692946640920) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 1008908577555300392) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 9150639028225121796196) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419117745) (lf 7969930269934786052116) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117110136316053) (lf 1053958870366240852) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752183462) (lf 7896125292435443646508) (lf 12752183462) (lf 12752183462)) (node (lf 66526426882133) (lf 137999715434518) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986864191) (lf 891797393312661530) (lf 7986864191) (lf 7986864191))) (node (node (lf 18143888187405) (lf 9150404799263056248856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441185969645944864) (lf 8634040095779488186420) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690018337) (lf 1130507971886301232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 8191210143922015158310) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3424615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 8855392004271011168284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053955576194228418) (lf 8634112166567665778764) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726117) (lf 720652908340887564) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 98965375057960) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1035944469373550632) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 137997836271624) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 999887084514967574) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1117021358502264839) (lf 1253401) (lf 1253401)) (node (lf 991273) (lf 8855401020266358947884) (lf 991273) (lf 991273)) (node (lf 123709622509721) (lf 1130507970409906202) (lf 123709622509721) (lf 123709622509721)) (node (lf 3252619) (lf 8191246166121964421146) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489035404) (lf 9150539907251877609496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 9150639001836842729524) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397715736690848) (lf 1130512371275055172) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3506485) (lf 1071965570347876394) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7969876249829001691198) (lf 1106053)) (node (lf 53328528777241) (lf 774704900767809564) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 8265105215404137693238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603345245796859940) (lf 1130534363252768862) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782949) (lf 1008900880973791272) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 9150621005030519259220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090855) (lf 891789696731267084) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 963869285364187188) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 1080990361923141672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308434414017740820) (lf 747674511809495052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974935) (lf 936853181466918934) (lf 974935) (lf 974935))) (node (node (lf 88520954912905) (lf 1053925882802274328) (lf 88520954912905) (lf 88520954912905)) (node (lf 499757) (lf 8633895980591412068404) (lf 499757) (lf 499757)) (node (lf 190221820510234) (lf 1130494776941264932) (lf 190221820510234) (lf 190221820510234)) (node (lf 3211535) (lf 8191210140623480274976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3473749) (lf 8191291225207982391364) (lf 872488965)) (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 1630405) (lf 8633995063081749282874) (lf 1630405) (lf 1630405)) (node (lf 15503777959) (lf 7010483398720960593928) (lf 15503777959) (lf 15503777959))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 1116991671687872552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 9150639020528540401750) (lf 14027448523) (lf 14027448523)) (node (lf 16175194349) (lf 855765297221779476) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840616371454885892) (lf 918836587893719098) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16376045716) (lf 6863008545114027376684) (lf 16376045716) (lf 16376045716)) (node (lf 103367511432038939215151126) (lf 1130493676355878932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 999913472794427414) (lf 2056427) (lf 2056427))) (node (node (lf 102815008792731) (lf 8264952076524132401176) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844126878) (lf 8855355988668131672116) (lf 105015844126878) (lf 105015844126878)) (node (lf 778319) (lf 1130522264866586662) (lf 778319) (lf 778319)) (node (lf 3244315) (lf 972867685371428900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 8781623067663315697738) (lf 11074183301)) (node (lf 55528894275589) (lf 7527109337371195686940) (lf 55528894275589) (lf 55528894275589)) (node (lf 972891882010476680) (lf 8634031101774372962380) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61030076604459) (lf 8191147077034557440008) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 1008889888743620632) (lf 1433739) (lf 1433739)) (node (lf 129753983254668) (lf 1080966172666970152) (lf 129753983254668) (lf 129753983254668)) (node (lf 12396716465226540220432) (lf 137998105485324) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 958547) (lf 720660604922314774) (lf 958547) (lf 958547))) (node (node (lf 117110136283269) (lf 1008923973335646294) (lf 117110136283269) (lf 117110136283269)) (node (lf 135252682399910) (lf 8855355984270085161004) (lf 135252682399910) (lf 135252682399910)) (node (lf 66526426882073) (lf 138001460477974) (lf 66526426882073) (lf 66526426882073)) (node (lf 210014640652350) (lf 1071941381091835930) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10478020867438799912972) (lf 7896125281440327368728) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5570601027) (lf 8486511179185817124916) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457315872) (lf 1130517867491098672) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7969930279830390702118) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268778629) (lf 3441003) (lf 10268778629) (lf 10268778629)) (node (lf 30239321546787) (lf 8412724189696705167388) (lf 30239321546787) (lf 30239321546787)) (node (lf 1053954476615417994) (lf 9150666036628746534988) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177933) (lf 909804095509020684) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 116557292929064) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1008923970718318632) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 1130494775062216712) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056403) (lf 999890383049900054) (lf 2056403) (lf 2056403))) (node (node (lf 48929945346069) (lf 6346382606463792283672) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 8634085127377715462188) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1130517866014703642) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 8191291202118238208026) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 8855401009271242670104) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565910645915652) (lf 7896044233139708969014) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181475939) (lf 1130534361507938372) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 1071975465952673834) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 8781541996272953114686) (lf 1597573)) (node (lf 88521357631641) (lf 954848888546983964) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027736546106338197510) (lf 8486511180285328752694) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 7969624018563054534664) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782921) (lf 1080958476085461032) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898083468) (lf 8412724221582542372950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411994799) (lf 7969786150348663422988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1117024657037197352) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 1130500272888872972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 891820483057057814) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971199090824) (lf 7527046284777389129752) (lf 87971199090824) (lf 87971199090824)) (node (lf 4094009373) (lf 7822257255745224917044) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7674737335355692335136) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 7674755370644922777670) (lf 1409392645)) (node (lf 3422904355) (lf 8264952078723155656732) (lf 3422904355) (lf 3422904355)) (node (lf 1777863) (lf 8486466146488078221370) (lf 1777863) (lf 1777863)) (node (lf 16711999717) (lf 6493992579054663139336) (lf 16711999717) (lf 16711999717))) (node (node (lf 647179) (lf 136348502523915) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 963870381587218472) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 141303419363505) (lf 7231862348601457147924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626131) (lf 1116994971498381370) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 8486322023603420708908) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 1130507970007253012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 1071978764487606294) (lf 2105595) (lf 2105595))) (node (node (lf 837756402579759242) (lf 8855247886883911794712) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228358193) (lf 8412670159695316156468) (lf 4228358193) (lf 4228358193)) (node (lf 123160269340878) (lf 138001460477994) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522845) (lf 8191291207615796346916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3375461) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 8486340029205837201436) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829040083011) (lf 8412679180088710447180) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 810733703893778460) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1026932871938015272) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 16845283370) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 999883785980035094) (lf 811091) (lf 811091))) (node (node (lf 7822230218758660702340) (lf 1080981567373705302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 450585) (lf 8412670155297269645356) (lf 450585) (lf 450585)) (node (lf 66526963769369) (lf 138003205521430) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018081) (lf 7969849208440028119066) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 8855355973274968883224) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8486529193584326639668) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 1130534360165761072) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309867) (lf 891809487940616234) (lf 3309867) (lf 3309867)))) (node (node (node (lf 221195) (lf 3375473) (lf 221195) (lf 221195)) (node (lf 88859811120682653817520134) (lf 9150611967044938924060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 8634040113371674230868) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7305604284502109274124) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 123154362794024) (lf 9731940489) (lf 9731940489)) (node (lf 3288719401) (lf 1080981565829988392) (lf 3288719401) (lf 3288719401)) (node (lf 712787) (lf 1130511267736879112) (lf 712787) (lf 712787)) (node (lf 958565) (lf 118753161723926) (lf 958565) (lf 958565))) (node (node (lf 1677910025) (lf 8855139800492854706200) (lf 1677910025) (lf 1677910025)) (node (lf 34638576115755) (lf 8634103141776224976940) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1130493677161185312) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 7010510433512864399392) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 8634085116382599184408) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 8633913996089433210934) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 1130525565549002822) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 7969876242132420296752) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 8781541988576371720240) (lf 155659)) (node (lf 14966595743) (lf 8855464059666025971736) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 8486421108292781178934) (lf 15369674949) (lf 15369674949)) (node (lf 15772442819) (lf 1130525565817438282) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 3506545) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 9150666010240467468316) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 8634085149367948017748) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584210991) (lf 7231844329804901122060) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456905) (lf 128652189450280) (lf 11879456905) (lf 11879456905)) (node (lf 7583703057) (lf 1080987063388209192) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 1130525561388253192) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 909823886718533654) (lf 2007253) (lf 2007253))) (node (node (lf 1677893641) (lf 837753097467265048) (lf 1677893641) (lf 1677893641)) (node (lf 137451705688218) (lf 8855491092258906521644) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711884953) (lf 1130511269347491872) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8191327250706466537534) (lf 1335435)) (node (lf 123705863938193) (lf 6641602571436743295004) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430101703) (lf 9150611981338590085174) (lf 14430101703) (lf 14430101703)) (node (lf 13208400242012121219142) (lf 720650709317632008) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920688686960707141640) (lf 954862082686615592) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449747535) (lf 8634103164865969160278) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 7969930265536739541004) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004497941) (lf 954863185621057590) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187621) (lf 7896017206044386557996) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 909835981346619414) (lf 16577650871) (lf 16577650871))) (node (node (lf 972865490711117960) (lf 8633850929201975492632) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 516151) (lf 8855274923874838855732) (lf 516151) (lf 516151)) (node (lf 14832738461) (lf 137999849701414) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 8781587036667273412678) (lf 9463472261)) (node (lf 124255955353763) (lf 9150395794262824747036) (lf 124255955353763) (lf 124255955353763)) (node (lf 1777861) (lf 8634112156672061128762) (lf 1777861) (lf 1777861)) (node (lf 1974501) (lf 7969741112153366380552) (lf 1974501) (lf 1974501))) (node (node (lf 81605370723245044590002182) (lf 819738704125280280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068316686594672508964) (lf 1080963973643681832) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040845519) (lf 9150639026026098540640) (lf 16040845519) (lf 16040845519)) (node (lf 17248952529) (lf 8781505944386189901844) (lf 17248952529) (lf 17248952529))) (node (node (lf 117108525703317) (lf 963886877550231636) (lf 117108525703317) (lf 117108525703317)) (node (lf 65425170161703) (lf 8633913990591875072044) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568553951430) (lf 1130534358286712852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007277) (lf 8191075029336124031002) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 8486322012608304431128) (lf 18143888236557) (lf 18143888236557)) (node (lf 499761) (lf 8265105214304626065460) (lf 499761) (lf 499761)) (node (lf 122609909481630) (lf 138003205521450) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195173) (lf 8191147093527231856678) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 8412670146501176623132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113813212455107) (lf 8855446073854818779212) (lf 113813212455107) (lf 113813212455107)) (node (lf 1126029664987136202) (lf 8191291192222633558024) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 963886874261880872) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 138004682154094) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 891800691847462934) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546404981246148614) (lf 1117019160485757030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 991285) (lf 8412679162496524402732) (lf 991285) (lf 991285)) (node (lf 119311441764505) (lf 1130494776270176282) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195139) (lf 7453376403172240179226) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 8486457120597125791768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 8855473082258443518004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8302034753247350751392) (lf 1130522266477199422) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244337) (lf 1071964470836232234) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 8191327243009885143088) (lf 548883)) (node (lf 999903581619609754) (lf 8855491081263790243864) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111747289221) (lf 8486457137089800208438) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603345245797105732) (lf 1130534362313244752) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981531652230) (lf 918828887084204072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849485) (lf 8855464092651374805076) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960495) (lf 8781370831999322030092) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 1080989262411497512) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 1130488178260787212) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 1071953475719790614) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 1008889885857480728) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124077) (lf 8264961099116549947444) (lf 4094124077) (lf 4094124077)) (node (lf 6375956507) (lf 1130522264463933472) (lf 6375956507) (lf 6375956507)) (node (lf 3293453) (lf 7305766425083811184672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3375445) (lf 8781541999571487998020) (lf 1597603)) (node (lf 1008894837821505680) (lf 7822194192156302082076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486466157489704943750) (lf 8855491097756464660534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 972852292208476168) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 1035926877187244072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8855473100950141190230) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 8781623033578455236620) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801122309) (lf 1080963975187660854) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557072917) (lf 8633886968994110799916) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 137998641578004) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956299993) (lf 936859778536783894) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3959676955) (lf 7527082313574408159256) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 8412634130898297126964) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 1130512369261789222) (lf 794719) (lf 794719)) (node (lf 3326231) (lf 8781623044573571514400) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7969930299621600002122) (lf 10000375941)) (node (lf 55528357437477) (lf 8486322014807327686684) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335753) (lf 9150639005135377612858) (lf 14564335753) (lf 14564335753)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 954846693215076376) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 1026922976333217832) (lf 96768634421388) (lf 96768634421388)) (node (lf 62128917192781) (lf 9150639029324633423974) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107209818288) (lf 8781587009179482718228) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339626117) (lf 1080980468130512980) (lf 99516339626117) (lf 99516339626117)) (node (lf 135252682399910) (lf 8265060173910305767468) (lf 135252682399910) (lf 135252682399910)) (node (lf 48934106603545) (lf 137999849668630) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986733119) (lf 936833390257455130) (lf 7986733119) (lf 7986733119))) (node (node (lf 10478020867438799962132) (lf 8486340027006813945880) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 8855401024664405458996) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1130512369932877872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 8781505954281794551846) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3457383) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 9150539909450900865052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 8855473095452583051340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906726093) (lf 792710503452557324) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957261) (lf 100064618266664) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1053958868151468072) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 1130488177992351752) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 1071944679626637334) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 1117021359777448042) (lf 18143619768341) (lf 18143619768341)) (node (lf 991257) (lf 9150548925446248644652) (lf 991257) (lf 991257)) (node (lf 16711885015) (lf 1130511268944838682) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 8781541976481743814682) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 9150666023434607001652) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746396616225063072) (lf 1130514570298343492) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522869) (lf 1071967769371164714) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 8781532989073698357310) (lf 1138821)) (node (lf 6509830173) (lf 810733698323644444) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 8486466144289054965814) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 22542605918217) (lf 1026915279751708712) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 8855491114249139077204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090831) (lf 909804095509184524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 1026919680147488820) (lf 1812111379) (lf 1812111379)) (node (lf 131953275027600) (lf 1117019159478976552) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308436063486509076) (lf 1130494775330652172) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974903) (lf 972881979022753814) (lf 974903) (lf 974903))) (node (node (lf 119307817394325) (lf 1080947480969150488) (lf 119307817394325) (lf 119307817394325)) (node (lf 499741) (lf 8855256909476329340980) (lf 499741) (lf 499741)) (node (lf 190221820444698) (lf 137999715483684) (lf 190221820444698) (lf 190221820444698)) (node (lf 3244303) (lf 7453367399271520305184) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 8781587035567761784900) (lf 1409359877)) (node (lf 2617548835) (lf 6862999529118679597084) (lf 2617548835) (lf 2617548835)) (node (lf 13356277897) (lf 8486457139288823463994) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 7969714090555602108424) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 837769590141796392) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 9150666042126304673878) (lf 14027448519) (lf 14027448519)) (node (lf 17248952559) (lf 972858889278242836) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657363) (lf 1053944574500093959) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152566636692) (lf 7527091331768779194412) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110882003) (lf 1130494775867523092) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 1071971067906097174) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 8412526029114077249560) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015575691422) (lf 9150503893848021368884) (lf 105015575691422) (lf 105015575691422)) (node (lf 778271) (lf 1130525563401519142) (lf 778271) (lf 778271)) (node (lf 3375389) (lf 7969786163542802956324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 8191327260602071187536) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 7822257242551085383708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 8781442887394336833544) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 1026904287253135384) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 1116994970222805032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 137999045009434) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 855768595756695574) (lf 974947) (lf 974947))) (node (node (lf 6641530511650192507012) (lf 1008923970718318603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 450613) (lf 9150503889449974857772) (lf 450613) (lf 450613)) (node (lf 66526963769429) (lf 138001997414422) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640521278) (lf 7305703371390492999706) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88521223397525) (lf 8265060162915189489688) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 8634085131775761973300) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 999895882152001584) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 8191327237512327004198) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10268844169) (lf 3457387) (lf 10268844169) (lf 10268844169)) (node (lf 56628540153895) (lf 8486511165991677591580) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 8265105231896812109908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177901) (lf 936825693675896844) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 116557561364520) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1026938369496236072) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 137997836435464) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1071947978161569814) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 7895909108658213191704) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638710399019) (lf 8855446056262632734764) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930389) (lf 1130522264061280282) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8781587012478017601562) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 9150548914451132366872) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565911115702276) (lf 8264979114614571089974) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 7674701315354766327856) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 7969903271426765963326) (lf 1138823)) (node (lf 123705863954589) (lf 963856087935942684) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504384708614) (lf 8855446061760190873654) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808365639) (lf 666607513118081032) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670245) (lf 1116987273641295912) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 8486511197877514797142) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 7969849200743446724620) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 6715425585324827770924) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406036) (lf 855760902866583564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130775) (lf 909834881834975254) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711117960) (lf 7822194189957278826520) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 7896044232040197341236) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 7969885240535582031904) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 8191264204709729747014) (lf 4630618117)) (node (lf 6644129827) (lf 8412526031313100505116) (lf 6644129827) (lf 6644129827)) (node (lf 14564253833) (lf 9150548933142830039098) (lf 14564253833) (lf 14564253833)) (node (lf 1892581) (lf 7969732104954111623176) (lf 1892581) (lf 1892581))) (node (node (lf 253959) (lf 702645114081869848) (lf 253959) (lf 253959)) (node (lf 33538124898341) (lf 1008906378532012072) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 8634112177562782056544) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 7305649324896429572116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 1026932874555457612) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 8633895976193365557292) (lf 3691307031) (lf 3691307031)) (node (lf 999917878962176198) (lf 1130512368053829652) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056429) (lf 6493974574551758274586) (lf 2056429) (lf 2056429))) (node (node (lf 837755303000948874) (lf 9150395792063801491480) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228358177) (lf 8486457135990288580660) (lf 4228358177) (lf 4228358177)) (node (lf 1008928926440472734) (lf 138001863180330) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178785) (lf 792724797103882278) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 8633913981795782049820) (lf 99517413499013) (lf 99517413499013)) (node (lf 7181279307) (lf 8634040108973627719756) (lf 7181279307) (lf 7181279307)) (node (lf 131407546245347) (lf 7969876220142187741192) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433759) (lf 918820095219302428) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1035940071326973992) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 138001460928574) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 1071941381091704854) (lf 811059) (lf 811059))) (node (node (lf 7822230220957683957892) (lf 1117010364392734806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991287) (lf 8634031084182186917932) (lf 991287) (lf 991287)) (node (lf 12691900407449987481624) (lf 138003608223766) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17248952545) (lf 8191210137324945391642) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572230805) (lf 9150503878454858579992) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8634103146174271488052) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 1130511271360757822) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326251) (lf 972874282441244714) (lf 3326251) (lf 3326251)))) (node (node (node (lf 352267) (lf 3408241) (lf 352267) (lf 352267)) (node (lf 88859811120685952419553286) (lf 8634112140179386712092) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 8855401042256591503444) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 125353386082344) (lf 10805715085) (lf 10805715085)) (node (lf 3288703017) (lf 1117010363385823272) (lf 3288703017) (lf 3288703017)) (node (lf 679955) (lf 1130512367248523272) (lf 679955) (lf 679955)) (node (lf 958549) (lf 130849266024470) (lf 958549) (lf 958549))) (node (node (lf 48929945346057) (lf 9150287705672744402968) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115739) (lf 8855464070661142249516) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762026649) (lf 1130494776672829472) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178761) (lf 7969741125347505913888) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 8855446045267516456984) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 8855274924974350483510) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 1130534361642156102) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 8781532981377116962864) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p40043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec3bec2790c571dd43e843f18b6616ac439862b07e2339c39b87350dea1bb47048087217a151c6e58b4516d617d432c88710efa22848938d7b22530704016847701c60ed2893c37b0e7521ce3a0873d0e6a1bd437680cd01a603841068209040a38546bd8d930b6616bc2c7911d1c1242f4239854714622d940f4848b0bd51dc61da83eb85ea0d4a138c8b304d32294439424b8fa2031c3ba879a82eb0f2c6ee40bf817e35ec0fb8d60826b09a400d8270817f44946c981ef017e02ec05a862b07e21cdc04281bd0382075c0e181d9003200ac0898d471a5a358401e80910f121e343b2876d0ec61e8c3b8826b1b4a09441258131026a004c0ba817107d6384c68484491be91dc60f787370ee20ed2892c1f31ac1448e11d82788ee307bc06080bf01761cdc06a80e305ea448c6dc8dcb1c2a08ec2e385c30a4e0ec419c82790f961f3c3b487710fae1eac15781af1af60704089811d1ac2351c0f981671b2605d42ee8e128c571cdc31583b0a24707fc6b05121818e1f9488fc89d0f2544760e181c5038e351c696911b809e029a88cc735095e12ac88bcdff217a382288ac73701b2036c1dc511380ce0bd4888c241051118ae324862a8ef3019c17a8241051518ae39a839f0c561de45c4510f916e220e357877b8ef6220a315c62b0a920e7c885510d819e0ed2885c70d0eaa41ce839905ca2132dec6bd47798c8e18fc5c58b85153e1c4c2fb8755115e22d43be877910fa21b435782990c51441e082807896f71cdc5b3c085038118ae3158576907b130c2e3462b85ea35840338e130e7e1bd437986ed0dce18fc14582410c36369421a844b0a8637fc684852d05462a4a1f8c3b307e215de376835287e30fc45c0839f0e1a1d54457877d112215dc45a877910da09cc41e84170c6a18ac5bd483d9ac2384c37a86ed0a8637fc2968b668aef1c342a4905c87e30fc4673839f220e38543ac88af116a1df43bc882f107a44242a4856b0b0a15dc2ee8b6713462d746c9871509fa14d40b78512a2131cf437686e70e65441e39e86ed0dce16cc5b3856b0e650fc65b885af07e238521d9c73707630ecc06f83b0a20b03841da51038e0e10042d1851ca2031c1c2b28732848b091437c50ff842a175204dc09b093943f60d681cea1f71c343ab50f9828a43d6384833490ab21543bc90f4a1ef0dbc4d150f5912a417286dc73b0bae436c45150ef8e42434a1f8c3f1041a0ed407185c2a1db11042a150e7915e2cee3be88a791421cea419c8330ef214de453873a87e30e7c5b885ab0e6e439c59d85bd0e4e14dc3be88af0eae1d6436886d90e1a1c4c5c08b7b21de2d741f885490ae6268c10c90ed21e743742ea43f1a1ce2cec1cf85ab0a6e1df445787570e1a2e04381871316f61d641f885bd0e4e1cdc106864116fe1a0c5be86010b8612fc33087430e6543be38185010df218045be86830c822dfa876c7030a2604940958335165514de5b890e7167616f4393820d0b5620bc42890ed0baa084410c90ef13462d7487a853721e543d637f81250a2613dc879c5c3098615c42a150ed90fa439c59d85bd0e4e2dc42a490ed16ba155c5c087030e6619143ad8a9716f62dfc34290f1860a1aba877c217043228cc85789a2a1db16f4280854921ce2cec39390eb841a43a62e184c30a85439e5b890e71466085c1af8b810b5643a41ab8b2aa1d30e5c1cf90df024a439445783890efa06a43db81cea1cf0d7c5c0835706ba2cac87189a2a1c31c0c280856521c1439638b8756a1c7051486f50e182a6147a86fc7030669437641890db914a214a86cc22321af051c0f350af8e0e14042b385a5028e147a3f5c73b215e1faa86ac707029a0cd2869c7030e65434644b88328fef212c42d87f6a19f20bc421c8b11085433642188b11121432e085830e907322c441c43878e6e0e1a864c8970fd50fc633f85ab073e1d621eac73b1142229c3be8779108621a443085930c1e184436c83d5008a18a411b83f0a18f168c33c840d09250fc627d84ff07e2004c401889d0ec543163a986ad218722bc458887ca183174c44a889710a942fe032810700f115161f08544a17b021c25e83e108ed0e2639b8388a177204485cc87b0f5542de10385c2a16b035c06e8030a1671bf430a90b18e762184857c897114d42b612186f8a157021c39a8d07215312fc23b50a78b3e1262764c6ef0dee150275cced11d7214b476450a5840e16fa1efc4a109ad0f761ee83df0df1428e2d785d6a143167c24e423381960364117422d84660334116509f862e427606f822ea137106c26990999016425e44e8822a12b04e412c8030a1270bcc3524545810e12f4237453f8a8a1bc429f50918e7a1d042f745e38bc617843a545c19a02163c68345bd8b8203842de45df840e177c25c85c2a11f099412e8030a11b19f484645378a6e0682846c6f50dd6422e2d3874aa113117c843c593210b1cec421908391622282840c89310bf229442f507f8e761f8444288a8a0fb1bd4375867d20f7167c3a550798de208241a8507788be166283ac11f0242079a26fc4df09e20392839c89120e322c4457506f824206ea836d06d19121534651506d8aa2155c63f506b872a2d82834c5030a0a00c2833c3030d6541962d684fd0b25418e1af836d157e154455e506186be0db4563505f86060b1a82ec6fb0e59) (ReplayFast.packedGroup 6 0x5f48b4d169018d45ae44787a8a2cb45ac12080670516459431a86430dea1bb42a3917522ee45e4298916ea2f30f2c6c45177879636428bac73515f61a0c57e51738d06265a8b6c7a9111e1e5a8b5c08304820144033828b22ca45ac03c845102da18fc229826d03420514054847922da45c61e58d62a2db45b48b7c3cb1a9545b602f811902c61e943b28823079636446c78d8d0966172c07d84d2a2d70a941e58cf0a2d31e648b3d0b902c545968828d831ad636ec6a98dd905ce017c08c81790966058c3d4876d0f2e031c07880f919f211446ea47e98eea1fa28b1c2a519dd457e8af91619af207fc6a4515f83ee07ec6af515d800a1072892c6551ab1441603e807f1ad102ce17a873701660ed26cccd6b03ee354a154c08303c2446a0bac89d0f4902ce0ba873f05ea020c1688067017e1d0437a86f30dce03340f7820d04120814892807f05ce3664059828b0666441402380790156029c0b681c303ce04dc01883f9084a186c1f3848b0c8645748af82b90552360c07c8dd4a2bf1cd48af8251165e1a0c59842a98572360c6a98dd909660aa28afc73516fa1a0c5bf515d853e35aa6cccd991a9a35946be8da301ee12cc8ae81792261457604181c3038a029c0278d34816702fc041912505ce01fc1028209041a07bc066873f05a202cc6c18d6b1aa63764259915b19f2011c05580a7038605e489880f91baa122c89b513180be44c28adc05f007203c40bb915380da44f6063911fa23e1dfa059c0bf224a08e41028209041a07bc07082b901661cdc1d88339227902ce0418735016603dc07d87691b1a0fc46c5513d85ce01fc39a83cb1ac6352c6c8811900be12cc3b480c71b161e5c85e876d1b121ea4298816aa24b0814104820d03de1cdc6dd8d691aa237246c082e100fa046402f84b301ee031c3cb876d0f5244f41d8417581061cd40178175228203841068477005644b4892829f1ad6376489bc58f1ba11da6173807f095a195415887d70ed21e5406380f71ac6163c6c851259aca368c2c78d9ea20b0a7c1518cf8876735642c78d5e82eb1cfc17a82d1017e1cdc1d982850f6244dc8929147220a05d28a3c737019a0ed20bac083005e1cd423b802b225a0bd403380e5041a05d289bc01b01061cfc39e873516261a1458c86cf020644da892c73705561a2456847b18e6a2a6c3448a9882eb35a46e4858f1b8502fe39f80bf02ea0b4439b83b10f6205d46d28dcb04720ce46b0805f2292364c892817922a6058c3d387690ece01fc04191471c1e45648ad8045007237d42228d08a2b71cd400983cf08ea38241e983d71bea10c46ff5159847201fc248848b1bea382402283d30025451e19c85771ac2017c8a48d93224a05e48a981630f521db43cb91471b9601fc17a87410e7a1cdc39a84cb01f20ed41068e150bd644642e780c7160a0ab456651578c3a108a8aac2090769454e0898119225a35ea8a3c6e702ea0ccc8a48d931b4a1cfc37a86f30dda0a8c6848451089611042298e0f2122186c6ff8e130ba235842a1852d178e094464e45778e6e15da8a2c2dd00c21cdc06387970eda0ec43e6833904f1450e19c83b0a27b0ce40bc816282eb44f4102817490e721cc3e4417582ea364a8a0c737227144fe0fb8162a27b0ecc39b913aa25f076489a41758f6202fc1658174a21b019403c47b18f62034c89e47b19a5a02fc85491491b2603ac178807b0e7e372c16a87b1227a036410682091c2a35846bd81c7225e05b40bb816f221944be08c805f2232449489780c705c636e4144833902c645043d2513d817e451c854510d9a8e342402a90be8f6302fc85482f1227a00ac8968d7b005e1cd4070820d08ee1ec470a50a98e7e0b4a84dc0cd221902fe6e580bf227e45246ee82bd1a5a03fc6e5913f2292377405f82bd1a5a020c15c8da500a2029c0f08d4703b235ec84d818b030e384c2298d08a13702fc6e5913f2292377415e8d2d01060ae46d28051014e07846a380ab05b6081403f8117228a358402f81f72286058c3d4876d0f2e031c84d91191c12385425090a8a13711e439a90bd091a122c6ff8df51c1e018c25183d1229e385425f85c30b8e1724293909aa2a32274405514f8946018c0fd80c70f261e5c3b2876d1046203c26985ad083545363d9914b913e1e528a2d13f228a452610291478e6e0bc41da51459bba03ec0798e0f08a234228a1d13f040a1cdc19c833f07720bd46dc513f817e372c6c99125227e0334069820d041238546b08d7b223205e488e82a901d603c407c8d2d1a12383c02380ab09161ec62c78e088553046402f807f225e031c15481b30f6245062d787650f7e086a897c11900be44ba3bec77d0f3544fe6c983cb227a0bc46ee513d8e6e0ed289dc6ed0ee144e617a83b4a26f139405551358e6e44ce04281bca23b44740e380831a594456376806706a64452898c119018e44be3c987970eca1db43df87a9043616b40b2512d84122dea895c7ab224f21ec3e7510982c601b4450c7a510e722743bf40bf90e61cdc1da80bf05ea0bc46dc82991bb915de2bb83b087e3122c23940bf90e602fc39b8d6107e238541da80e30b8e372c29388a10226046488450a98bbe383a5a2c08721510fc66b08873017e1cdc2d983f10b1e35ec04281c10226372c450c05f0e6e0ec41da833905b20bd40b58db90f5a)) (q (ReplayFast.packedGroup 6 0x1ccc2b98585183216f42d98de88ee31b9c39a8737120e1dc43e58203038204743f98ac506ae0cd455847f38dda0d4439b87710f96080c89d47cb8e6a1cdc56983a50ee21cf439f8d6d229208141d883b51ad60ce416c82f505f235a46b387cb056e0c0c15e8b191a1e1b3c22883f10fe5225644b88948feb1e6c06347718e6a1cdc56983a50e6a1cdc56989070e821b9c91587711ac647d4104912d037a352c699801903da2414917833511662ac4452838d063a1fd41c149058e6a24144ca91eb02e233c23b8d22b0e6a48d44ca87710e6e2b4c373922f116622943fa9233024a0cd49168ab0a46f13f42d98594a46b1dc49158185246735248fa8d2ea46320fc42d88b88ee31cd43b88179132920c645288308ee348ac39b83b10dda1dc439a87410e7a082410692311af148be39a87410e7a48bc58d90fb0b5648c62d785b3160a2bec2b685e8a45f1cd437386ed0e7a1ccc2b9858515f64864582522ba4563612916c38d063a0e0a915c7350e6e2b4c376838b24562e0c1a88ac4a4571cd46aa86e70dda1cf43fc8801117605e41a88995158a43941af85b316362bec2b98732a44f489c6c2522988ee378a913c3cb1b9948961a892238e6a1cdc1d292228f9701846b4910504761f2c8915223874e2ff2910d20f1ad9487e39e873f09d21b3a90ec2b50fb2223c3e6921b874e448a90cc7150b621d5a90bcde3095a37aa90ac2090771484e08e81c0a42300ec038520f878235aa906c203225d482604287372411482e0428737006a00dc6908d3d241304740ee81bea4070be41da4b8386460ea41c142a981fe0aa259dc17702e234cc8978d0a8fe7482405f87f30f621d0437387350dea1bfc66e8ce319ae0af432a8085225a47d466a8aef0032148c081849101551fce3d883030f620e3c1cf920317060c741c18b3b0fe5480e90480bf0dce0cd48fa91051ae612b490152098e6a0be4903c4bb240b1ae435152038f620bec3738735017e02cc199833500aa47d49008d671ad233bc58c8907057a03cc6879145020607bc8b080ab097213a42e151fd916222bc87d4b838f620bec39a873715662ac447686b9055602cc6d38cf71ad203cc104912d23ea06f40898d391aa2070c0b88037026246ec3d0c7a1113e1e023d8c73523fa02fc5c18a9b0f621a0c3218a9ca40335a432a8d7297070bec8fe80b3017e1bcc376873d0e7e0a641528cf508a21b3c6d984410d5618e45c151fd8e6e0be48fe83b48b83170467751ff853236da8b0c1af22c147f617c873501c21a9c3188576a3f704648e851f985b60b746d351f1809247c28e9c4af0956474a8fbc0fd233947d608e912ca2370334069911aa3e747cc8fa8d0b038a343a8fac1cd038e34c28f9cd331ac6072c68851f180ca1cd403c80d123df1a9c32186a2a3db362c0f98d58a37f46fc6a481f11a95476e6c081f31aa1459e8b3869180c21e643e780c70d220a028a5c0c722961f5a8ded1db237a34628f5c0fd00f147a639a8dc3217a37028a2c23b2289479e39a8473238611e401a8092a3cb0184891827f0c4a37028f1c88f0f9947866a88d3919ee477e0b88162a3bb03cc0768ce8a3b70b1415e8d96a3b3223c3c151bb80c20a6c8dd51d78caa36c28eac735095a12c48e9cdb1217a36ba8e8c05f018e45b40b551cf8a4e14c42e38db6a39b03ec06351cb91621fca8e4c3db0939471e07083b8a38b0cfc61451c38e6a021c85e84731a4a122c6fc51c181ee03cc67851bf83e607dc6b151bd8572344a8ddc03700d946e639b86ed040a46de1a983b8a36b36c43128df6a367227c3c55121a2420c228d8c339224546be39a8d671ae6189485e8d70a1071b8c39d9083111546b63c987d5018e06bc15a51aba1ce1d5a8d4c6fb21ce43ea8d3d07110b9469602880a68f970ac43e5889f0fad468e0f881c7018e024c8d0c793113a1e228cfc053015546760418047014d466e39b87350d06311a8ccc741008e01240f543f1896a0fc28aec4ad096237da3bad15d23161f443b287751a02204c8c4515d8e6e1cd46b38db10caa0f5c623841d035e1dde40a80c70eee1e723b2c7c90fa21d943ba877f102645723b6c76d232f1e5c0635195818e1e4c3cb87650eda1dfc407915da2ba01c28c9c0c7083a1e5c8c8c88f101d463e03080631b5d463625f85c6a31708ec13d518987ae10728c2c3d708450fc6041873507e146061eb8531084545de312841ca2eb44bc6c1516f8e6a12b425891479ba242f46e74b838e6a2e0c3448b868ed342f46fe40b381660bd405f87370ed234648be9146a2cb1ea40b151479b7603b403d82e105ea1cdc6c083b503de08341048d511b92451c6b44769817e02cc17a80670e6e01fc173916523020ec41da8339019a07bc1068209230a45dc25980ed057a45bc02f82e700fe031c3cb876d0f5245d40b18769023235e28bac16d02e605e4699917b22e91da602f873502c605a400681190a621da48c3cd71217a35ca8c2cd111a1a34ac68780f700be05e42599183823245a28c0c2f50e6e45f28bfc06d0002058a8b2c0bf01660bd439b8d1d22ca45f610283b4a2f7012403c516585ce01fc17a87371b060ed407581ef041a08246a98dd91ad6451e0bc84b3038e44c2059c0b305ea02fc39b9147228207bc1068209040a0ec419c9164a2f345b4063517580be358c678811901e6) (q (ReplayFast.packedGroup 6 0x1cd413ac6310d4d060e101820b041207bc07080df00ba1cd40c182751a9635546af80f105d249cc93a80c70f2e223c3e68d5104760a0430e86a7247509d6101806b04ea1dc43c7c0f12382360a3b8c275030606a419a8203041607bc07080df00ba1dc414d8dd91b0636ec933887b24f51dc60c18203041607bc07080d300ba1cdc48282e922121dc40bb8d331b22482408e8d11037e01ec0e1917f0fa2213c3c7517fa2463602884c05d0f0e213c3e88279001a000c88442758306080c10581ef00ba09d448282e924f247246c881770f0e213c3e891231b911e1e02e87870f5a45fa93cc275120a0ba40c1820303de017407880e91a2248246998d8102e20454891912b02c5472613a890505d2060c0f780e101be017439a91c910f61e643e7827904fe002430e80c70d4e49de2599118a39309d4482818324f6080c07080df0e6a1d4492b8d92920b060c1048203041607bc069805d0e6e482c6c28de901e205dc036877f0f06227444787a50f8649e213ac1a9066a082414b827501be033418b8203052e24140c181a9066a082c0f780e100ba49dc933887b24fe47243a89281a482368a93fc203041649fc93d86bb1c2949fe35d8d92a39306a419a80df01c2082c066831724ee034c3a0873f0e6a19543a88e0708e611dc36591c8a4fb362c85e8d88a4f71f143d581ef01a6017439b817724f3058c0b481130b5a06fc0e1821aa4ef372435d92718ea2372a482c0cd01be03c407480f51afa34446c682cb0d960c4a0c1c1a9066a08240c1834524e20a6c14b8dcd04eb366c6de80e1019a037c06987410e7e1cd418b92410d761b2c6f586551bc6073623991c908ed060e10182091a9635540c183c524d1060e1058d5f24e608246aa82e90406352c07881a9066a07bc07080df01a6017439a873724ea031c3c9889d0f12060c6868035039a1dc4697811d037e070c049847908e635646a8847d0caa356c8888d60839b060c68680350416357c93982091aaa0ba41018d4b01e207bc02e80df24ea031c3ca889f0ece1e4c44e877f0f1206a419a80cd01a61cdc0368275039a06fc0e1809108bb0adc18741cd8406352c07080d30e6a00b4089811d08ee004c6978d5908ba073404941838416357c93982091aaa0ba41018d4b01e207bc02e9275018e1e4c44e877f241234bc01b818300da0a5c6a68905234949d603f8d50a4e71cd425584af1ab242f46ab52718406082402e834524163614078817700da1dfc3c0889d113e1e4c3d2878b24d649be1718dbca4d708241018d8502ee03c41058de903de017439a926b1a7a04540b285311bc242f46f1808124db12ac063526b8412080c6c280f1041637a40f780e101a6017439b9209023a34840df807b0386031c25584a5095e479c6f152699b9a0d146a94905920a3532933c2e3047601fc39a87990f9e031c140861d0d161a9c88c8e14a42b1cdc1789214a4cb04640fb807f07020d140d9922b22d61ed2931c84f0fb9498635d86a0a4bb49746bd525f901e106a92ec3811b95201e4478806902b1fec40a525b8d760c5a8eac735093e47546dc925985e6495e35d86a2a34346840635255913e1e54063514d8702031c8a681b2a12f031c84b84d2a4a7031c26c9097a12e1e4a3d0c7a10261483607880e91afe483468b52519b760e046e6477182e21dc26c7d22d1b1d493e02a824104cd49361c081b29a6b0174074924c9a1700d401b8d351a16469469d524d812201bc922d1d90f1948ae08c8162a3e30e04157517189fa16b42ca516380ce2722883c07f055d06f604287410e6e0bbc18780cd020206f4698cb7b023a07b20c4c18902fe34ba59dc2ef061d1e3e3cd878f018e129425584af23ce362a541c0850e6e06f43a08b7b023a07b40448b3b1a5e1dc60c18d4a866b06643e586ed0e6e0d441a98209227106663b881991ad6458c8838d6322e206646b583351a621d0439e873f0e6a0194024807923d6033c08481e923e235d46bd86cf0d56283c1098a82a20f45c419a8d31245633bc0328049220d45c60cc8d6b066a34c43b89171032a458a8b8c19922e235aa915c77103320a946b54199866a34c43e586ed248a0194024810700f206649158350a48b4914677524b8f5621ec4088420a493203c20e5245a49201743e583390e6e45241788d63076a491407881ef041a35246bc817700de1dfc44e87a50b6605a2924c7cb0dda0d42915cd770e821bb439e87350e6e1bd48a482f11ac60ed41068d491af215042f4922aa48f1f74427878ea48b00d401c8d0f1acb3594920c10105960c3a19ac77106c60cd28d2c08302020b2c8d2523da29235aa19ac1250dce0cd491e87710e6a49041b68beca487160c2b885bca4831cd437386ed0e7a1ccc2b98585179a16f42d98d78a47b04943739241066a48f2920c3630ee148fe032874103d646648f5523d8e6a26ec0c3818b19de114c6bb47738fba004c4278772a4771d446b0523985de0a2291ac73b112622944515233818e447e88f806ea45f006402381ed037d48b69168d4b031e33b2916c17f02f633c26c7cd5d1b1e05dc682522b8a561734650517b819a03648bd513b87ae106a3e5d2230f95444635f86a293930bbc88849058e82037c0668203061e0b2c0f6484591661fce45288448f971dc439b83b10dce1bb439e873506da0d6c1b58c311392) (ReplayFast.packedGroup 6 0x1a446ef47c1847636f2348c0cd01a607140e38d3d1a42013c345c491015118de0bb80f103de070c345821b0f86223c3c186368d170844000873706720ec41a28d6d0232083c0bb81ef00ba17242de852702ca1e9444e877f0c6f1d04108800103d2070c39b833907620d146b6820f0b5605dc078805d00de01cc01c829b0c6e49a21d5c7b50f66223c44f87a90f820594156c21b04fb149c2e485bc839b1cdc0c1833907620cf46d5418382ee03c400081ef00ba060c0e68d6700fa48ac3d287ab113a21ec3c4877f0f3209f406382ad1b2a0bf601c82a300d90ab6078805d055a01b401a8d17234a47e46d442ad8002359c03e80f1019a037c17e8da9234a0c3c68b82b7006a1a4213ed1d31b6e08346d583c523aa36a20e6c00103de038406680df01a61d0439f873504fa1a2c1568d6b066a0c5c36586bb1af6073490042ad83de1a2c0bb80f100ba01f491587ab10f61e643e783ab05591a2e0bb80f105360b7488443ab80ba05dc0f7922b0f5621ec3d2889d0f1209f41d5868a8f1f1874353468b81e2033406f805d061e0c5c15b878f0d160bac35d8dca8f1f01f40018d190d23071c048468b80fa07bc3e780e101be1cd4140861d0d4e1a446e543ab80ba05dc0f7922b0f5621ec3ed87cf0f3201f407880e1019a037c39a823b05c6031c140861d061e1a9c15b82b1055e499c3458381041a37aa13ec17701e207bc06680df00ba0eac03e922b0f4a1eac44e887b0efe1e643e787db04fa0a6c14b82ad061e0c5c92082b71b2e08ec17186bb0562031c140868b1b490ab60f780e101be1cd46dd823b05c6031c140916f0c3a1a9c6ee4183842200043a081e903060eac03e8741042200040f4805d02ee07bc1d5922b0f4a22743bf87ab10f61f3c13e829705361ea444787b50232070c15681b30b1e18dc6ec820d24a118de06f92411b46365c10692651b3509f60bb80f103de038406f805d0e6a442403682e305d6000c13e861d0d4e372a1d5c17701e200040f783ab22120b8c6b443ab8002037c14d829707550ab60e1817701e200040f7805d0e6a0ab443d87ab0f8a48ac0b4821b1ae6149c2e490bd0b7a35c42988d78855b05dc0788785055a0e8a1d5cd651ad50ab63cc8741042200040f480f103de0384069805d0e6a00ec15690bd08e60fc42468ded1be2128c6df82e3018d0ab601c80df1b3e0eac14d82ac875705dc07881ef22120ba42bb8de28747017403742ada48237420c1c741042200040f481c302ee03c40f780e101a6017439a8d6700fa046491587a50f561ea444e887b111e1dfc3cc87b50366060c6d88473091a49ac6d6418380fa07bc376858f1b6e08341aa8dab24460e8c23080c68003082c0c18001241a36da000d2790406082c07080df01a61cd494980bd000212ac25984a5095e446435386a30c6e37e49428df6817b1d04376873d0e6a1bd403f807b0102360468c8dc323d242f41f885310a8e17ac6e285cf12ad000694980bd24f2080c105820903de01741568dbd1b0203c40bb83ab018e1e5c3c7888f000245921d5cd8101c2037c3a086ed0e7a1cd439b86f505da0b7c6e58dbb0d4e1a8c35f86370bd637142a38dc10b9e14c41d58c3a8f1f49e41018d8102ee03c41048dbd252602f40f780cd01be034c02e87370f261e5c44e888f0f121ea40b18113078a06fc6dd81c3061e4a5c15b8090855b49e40be878f017a49e410481ef00ba0ab4000920b02c60b948bc42ad8f1e4a4c05e9279041207bc07080df01b2034c02e87350e6e0ab40df802b005a044c23b81630f5621ec3cc8811018e0b94173828b1bc637ac30e8637230237823c7c20300d603c48e080e92512360a156c20300d60ab43c78209055a4a540e19293017a49e410181ef00ba031c3c98797252e22744478d350f7e1ea415e81692532360a94ac2e505b63732156c1c3252649e40d483350406082c10481ef01c2037c02e87410dda1cf439a87370dea4a549449297018e0b9417382ad1b0a37ac35386a30d7e18dc2f58de50a8e37842e7853118754a5e05e9279040607bc02e87930f2e227444787bf0f52058c0b48115252e4a662d8821aa52f34449048d32a51306a419a820301c2037c39a80f101ea363468883f12512362a94ac1c3040634d415b81bca527080c10582091bd24a461e18d90817b49e41058209017a0cf46f4528f81c2037c39a84a9095a37f470a928b8c6e1a9a93dc6551c0d02f60c180bd241b369c0c1927b23a649e41018d7f02ee08246d5920d03de017403f82e5246549ee01a80371a2e482469b526b807601ba8e9c73523a502f693c820301c2037c06987350e6e49ac05e84ab09661294257911923d21a9c35186371bee36246fc8477238605dc35f802d006a373c0df82bd038634d2935d279041249ec405880f10222274447887b0f121e5c3d5928b1b7a49ac17387711bd54a361768dcaa5170cf493c52898caa44446c95287867a378a942c4e508e549ee19c92790412017493d833d22ad4a0e07080d300ba1cd46cf90bd08ee36741e785310835455e07080df01b2034c39a8de3217a11dc6f0802f079e14c48ab8290a4f749e40d48335041249ec32a927f867a36f293dc33924f2037c06c805d051e18748c087710c6a37fa93cc2091aaa080c93ac3c31a9548ee30e828aa393173c26c49058d520c5a3b8c0e101be)))) (q (q (ReplayFast.packedGroup 6 0x7bc02e80c70f2a227c3eb81ad22ae4adc96181c30f26227441180cd01a64aec96492c71b1a344405492cb88f2134a963c001220a4a640f7805d0ee24a340638793113a1dfc0bb806ea58300048828771251a4a640f7805d018e1e5444f87d7035a455c3cb888f256e4b0c0d581c30f524b042de8527258e4b2c6a58d33259b05c40b252cb838a4b1469752c7800244140f792c9258a34446c092c71af94b266a88d0d1a9a4b1e88d8d9584723652962c05d02ee0592961c1c71b0235f411c82c1055d4b06000839f041d4afe07080cd01a61cd423980a91a4e4af62c78d2aa577060c3b8928d2532455c000910503de033406f80d900ae013c68c92af1a454ae61ed8476a56f060c06680df01b2090414592b58c860c5a958c2af056e4ac2959d157019a037c88c52b1a2ae033406f830ea55f01740638797111e203c3ca889f0fae0f4420e861d051608d422e82aea55b006c14552ab9abe35146958119039606ca954c23f047a420a953c001254b0cd49008d7aa547163c950c7511c110e8694e81cd800235a40f7805d1aa205dc91583a103994a7e103929d8ea23722946c2e525194a6e3cb888f101e0f3c017805d2476107294cc771082e00040f7805d096212bc251915d1af6372c05f8e151c1e0fc46f582071a5a0e046c98d61038e4a5e0bb81cc8ee31dc40c152938e6a209c416888f0ff6203c3ce841d018e0f3c1eb82e5251711dc6e152898b9e494a937c17d02c9492e3e08de9040a36428abc183000207bc07080df00ba1cd48ab8d6b24de3734102820d0166360c6a98dd90d4e49f40bb81190c3a373c257853124960592942c39d210549f639a928aa4f30b941c0801108c60ad2937d15703061dc46ee926f24eb0f0c6c1527382320cf40b1526f840e49ae3a88dd8a2af060c3b89156a32b01748ca4349895a0d228abc05d0002060c1e580b3241a0f048ab43498e6a1a2c259926a86870d241a19082a4d712c41038768a4cf42f47035157a20a1f046b68de91aaa04642c781ef0f9e031c3cb888f101e1cd46f19157217a0ce46f092298a624742158cdbd0002441407080d300ba1cd401c823900260ac41e78655245145964479164a4cb05dc915515da2ba37fc2548e088fcf017401c82a100da1e0c44787e706120f1415c8dbca4af1e4c063525187e2378a906d29505be36f28ead121078a36f415c8d9aa3a744146b4823b0495461e39a84ab095e461a8e0c0f301ea360c35f8d8ca3730f146e8517f8c5e373a8b7d14b1ad51f3e39a84ab095e378c85e8de08f371e6c17582ed1b551e6e6dc82e91bd51da63b48e068ec70f146c04347818e1e4c44e877f00e10d061a38341210510f6217843d0a81060e0c187631aa1092e125827a8ec7060c3e78d5f24e6353c3b180011a9201f40f780e101be017439a82e322de358435386a30c3a45fc13d87d1109e1e6c06380f301ea354c35f8d5aa2ff0a6c8a58d52a2df060c6a782e30f9e357c93980011a9245bc2c78d58a2df1d8c07080d300ba1cd485e84771aae0f3c312841d1026213c3e8829d04f5452e07080df12af1cd492b47cf830608346aa820724e91d8e11d8d508d171cd425684b124f9060e0c1800101be1d8c3e0868b1ada46e46b147c1840e08346c2468b8d160a7406f81830ec61f3c3458957067e1f02446c8a5111a1b8a3e0c7c1023207bc02e873524de09e43e8884f0f5a05ac2988de1224f42f46b2c58f1bc5255e08c868b0306037c02e873723720ec419c89570b1e362a4abc1ef0e6a42f46c4853102d636043d582e3224e448a3e7cde9237236423b1c68b03060004376839f06aa488c3b189570f9e35941a282e903de038406f805d0e6a452c42787d104fe187434486a71c29452e02e87ad02fa48aa89ec3a5156d359603e82e903de033406f805d05360a5c6ec8da3061e0c5c92086bb056e1b2c6e48d2b1c2a383411d838101d2129c8a582ae8f9f01f41a282e903de033406f805d00d6081c6b28d8f24561eac43d87cf0fb645fc14d8d831b020c3c11d83811b2b0adc1574d65840e046403e81ef019a037c02e8d651b1236546c685db0b7a149c0b587ab10f61f3c8bf829b1b06446636583169b2b081c0f780cd01be017407a84a3018e47443c987970a4e227444785bd10461f342e4917f09b20a6c35483171b053596103807d03de017439a90bd0a72362c2de846108be17242ed8d8d01ea425a4abcd79040e358a3b1c345074a16ac37687370dea16bc2d98bf717ea15a42a0468b8306000406f86ed0e6a1cdc37a8d671afe46e410383551b5636dc2c78db1217a36bc2a385311b4e0e0431bc3a717e910ce15b911a839b046403e83ab0365060e0bb80f1000207bc06680d300ba1cdc0c18339076207341a28d6d00fa18dc3e0868b1bca10cc0198035007200ec6908d9b1bbe02a48d2848d24d2378c14d82dd09421a4689e8072886700046b6811900fa0844107817701e207bc07080d300ba1d0439e873500de1dfc44e87630f4a004c0b283cf0a4e11dc2de8de30bde0f4c1eb8ddf08663782345c0011ada046403e8211041e05dc07881ef01c2034c02e87350d1601bc3bf889d0ec61e940098165079e149c23b85bd1bc61724348468b819a034c0198035007634843458dde8d2300046b6807d01e207bc02e806f0efe1e0c44e888f0ec61f0c009821b07a6) (q (ReplayFast.packedGroup 6 0x37fc3a88dfc838b00040c1910501be03840e581b1040a07340f7805d22ae081c69180c70f26227441180d30e6a1a8c93e86a90d7e37f46fc858f09aa344c6fb41b18396060c0f780e101be1cd4107820d038a07340d882ad039242f493e921707021dac1d583488ed735842568d588757017494b41c9841a072c000910503de01746c48d57039204640bb83aa855b370493e8652839b073417282e71bc249f46f541cd9b7a370493e928c83630714107820d039600040c1910503de038406f805d0e6a031c3ca889f0f661f5c0e490bd24fa07340d881b3001a046415a91251ac106c610781c5039a1e5c44787a90f2622743df820d03de06c41c082ad1b0907363cb888f0f5208346de81cd1b0107266ab8dc11bc2046492641c583921dc40e283498692364a0e2c1cb0ca603140d681c322ae000488280e1019a01740e281c70ed6129c25691c31ab235046938177234a446c6cf82b7007208e415787d9111e1e0c037476b838e03140d581ad0e6a1cdc219911d1a5a12842308459056e0b2c7078c35056636948ac87d9111e1daa329d1e9095a372a0e4c20f041a1dc40e48343a51a450a0e4c20f041a1dc40d681c30396455c000910503de0334069805d0e6a031c3c987950f2e227444f888f0efe1f5c40b87a91a16353485e81c91b261f046c592790caa11941598479011e0adc0568d10839306ac0d681c3041a072c8ab8001220a07bc02e81c9038a071c6b28177258a48ac27e8ce71b2a194c32a8de319c60d0a6cac1770002441402e82b5000601ba673c33919ce37ac21992230cae0d0a6b2cd2f1a1a46949644d4d838636240e281c71a7e34948d2911b1b2a3672685c001220a07bc02e80c70f2e223c3d48d811aa205dc93f922a841f072c8ab8001030644140f7805d0e6e0bf4691820f0ee202fc17380c70f2e223c3d48d0b1abe35346c84d0b9a16060c0e582fd0002083c3b880bf05ce455c691910503de1cd42c79117217a362c6b28d58a22f072c000910503de36246ab8d6582ee44c2685c001030644148ab81cb1a4607bc02e82fd041e1dc405f82e7018e1e5444f87d70e6a070c0d68d651a1637f26b2c1ad038600040c1910522ae072c69181ef00ba0bf41078771017e0b9c0638797111e1ea44078795113e1f5c39a858f1aca42f46c58d59038a071c6a08d27234a446c15b92829acb06ac0f78d891aae16cc9624d2381c2037c39a8d2324ee37f494792669a471cd4351927d0d7e37f42528df89a17364485e81c5038e381c6a28d2b0caa446c15b82b288671cd488b43a18e6a37848938de885fb47a4158c58f1b91072e000910503de01743b89299039635ec6b48d0b05ce031a0e5cd2322b6072c0f7805d05620bf410687c1252e355217ecd2325321dc4000910503de017410780bf05fa031c1738d650232354217ec2b11a460e8408c84328563348c94c877103560ac41068d6505f9348e0e58211040a348c925515b835a072c94c8771000244140f7805d03620e840638d65041a450e6de82e71bd5359600081ef01c2034c02e8735041e02fc1738d811aa23724298858f258a370c3d5847710f60f3c408841a8743072c0f787930f2e227444787bf0f520e8410687c1055b35540bb82ad25890e863cb888f0f52072c00081ef00ba1cdc10783a1086635360bb9143245510ce94c818301c2037c06c80d30e6a357c2c784331ab1348e6b280010306441494c81ef00ba072c3b88deb1b7a0b9c06380e101be0364069873508650bf68ab81c303964a64000910503de017406387930f2e2274447877f0f520e840e382fd258a14c469591a51b460a8c8ad42fd80ba34340c691a505fa35321d0c1ef00ba492c6a5853124dd0ac60e181cb25321dc48ab8001220a07bc02e8dbd1bd6361417381c5038e031c69e8d210f2a469488d889f1b360adc3b387d70561072e94c877122ae00040c1910503de036402e839f251a031c3ca889f0f661f5c68583a1040e072c69181b32562003408b8119055e34bc15b929b055235341608d0c9a47000492e8381253d072e0e18001220a4a640f7805d0ee24a340638d0b0742081c9598797111e203c3ca889f0fae1ecc8ab81ad2562348c0e592af25564ae415b82af250608e46a652b981c2033406987410e7e1cd405380ad003a014c23b8492a55f4694955d2ab0ea234b20e5c08903964aac3a88d469a47036406f80cd03de060c000910522ae4a643b8928d00ba031c68583a1040e4ac495792b30f2e223c4078795113e1f5c1cf80e101a61d0439f873525364b0495d92c9257e4a0c15b911b1a464ae424c52838002441415782b3047236946d1865525054b0606c80df0306455c1cf929b019a1cfc04492b785aa0c3a958d29d1b954a6e3768d3386a22722685d2990ee2060c07080df01b2034c39a92a708674a6c23b43a18002441494c81ef00ba1dc494680c70f2e223c3d484331a16372c1d08d809a1710cc0009105253207bc02e8771251a031c3ca889f0fae1ecc1c08d0b0365344e23c84729a170034958443383860004882929903de01743b8928d018e1e5444f87d722ae0bec0d692b7258634cc00180391a16365c6898433055d34ce0009105253207bc02e8771251a031c3c9889d0efe4b049638d4b1a664b3e0b8806ea58f07149638d2ea5834acc96085c9000244143b8928d2532) (ReplayFast.packedGroup 6 0x1cdc88b8de9077236746d2911d894201748c451178e6a1a9c30e84a101ea01f402e82e5018e1e543cb889f111e1f5c40792791b3e36963178dfc9b3f017420e47e58072381c70680010e6e1f940864d9d8672381c25080f500fa01744078811111e21ec3cb87ab018e0b6c6ec91491b2249941d947e5807213146fe83d701a2035c25080f5003e01f402e873503f2372417280c70f261e543cb889d113e223c41187d7101e107430e86a10d52135423c845f08f611f41598df31a560adc8cf458d8c3a027635c869e807300e4265809d05ee0bcc16c80e301aa163c0fd807d0e6a1f9485e847307e211dc1e78c3b1b0e139402e87350d3e18746ca8daf1b9e0a6c2c64d9580ba12bc3b68d649b0f03cc0748d1c9acb01749244c3b8b1e07ec03e805d0f0636ec8f48da701d200d4257829b068d1f9617b82f305b2038c02e8dc31ba236c4079829b0d72163611d87350d3e18742da824a8073027417c82d901c603542c7873500720e846f18de508e611dc23c83cf039500e604e82f705e60b6407180d50b1a163c0fd801f00fa017439a80390fca42f4239847708f20f3c1ed8c3b0c3a1a7c3548d651b6637546fc8df1053603cc257803b068d35960fd807d00ba03d42528d4d818e1e4c44e8d339046135261dc1fb00fa30ec6d98dd51bf20a6c07984af232930ee0fd807d00ba03d425281cb1b5e373c11d829b04951f9602e873519c638046e88db101ea129411d829b018e092c3c987950f2e187444e889f111e1a7c3f287d70f9a1aa418482b504f20aec2fb8340813b163c00087350e6e027461d84bb0d4606c43b9c7350ee530ee39a91ef003e02743e7858f03f601f400087410dda1cf439b86f5093e13142608df71bc638041dc8547076603d419c81190a6216bc8e88c3b05b617ac3f3d1491ba11f3e0008737076a36f204ec735240e02723b9c08708ee008c107429789761cd4902409d873e00043a0873f0e6a00e41728773010e42f4260847308ee1a8c3538479005e008c00e83cf07b61aa4072849d01ce03fc04e81010c6218ec13582971b3a355c6c48dcf02ee1f9a3b9c03905ca163c0fd801f00fa017439a83b31c02046407a84a5018e1e4c3ca8797113a227c44788230f661f5c40787cd03661dcc35186a70d5218743e78df724fa36c41a2823b05011dce70084a501ea035c06e80d1098a37dc3be8773055d00e62c787351b8600e404384c1004611da687c3c51b15083e39a8087041e11ca14bc1fb00fa017425781cb1b4236cc6c68dd5052e47523e7c4a501ea017426c85ad08411df602e8235002208ec20e923b1b611dce0e187410e7e0adc3b980a7015a014c24947739c021294693808f0b5e134a01cc58f007247a200fc01f0efa0be43b98de88efb000439b8773021b0ed46f4401f835a06bc03e805d003e0434265877d05b20bcc17c8ce71b7a1f3c6e680e9006a0af48d080908f83008c07241b1876a378a086c01f00fa1d0439f8735021a021c260847308ee11e41e783db093a02243be82d905f2339c0d883a08efb1cd408684c123dd043600f858f00021cdc9018de2803f163c39a8381021a007c01180dd25151dce1c08dc8869308ec14e877d018d083e27680e4821b0e0417e83810b1e06b40d7807d0002017439a84af041e00e4265810d0976370c3c1808708e603a401a80e508f2024c16c91a08073163c00087410e7e1cd46e18087098211cc23b8479079e0f6c24e803903963712107c4af0b1e01f402e8735041e132c25d8dc31b021e0c043847301e200d423c91a305b20b7c22d86a2841f163c00087410e7e1cd46e18087098211cc23b8479079e0f6c24e808900721e0c0e5c07d036303d48a7403985b20b7c07281011b75000639a80df01c200040d880f301d203d401c8d6b1a1e35d41f89111254d060e39a86a324fa373c35f8df8807306c407480f501c200e48e181cb040e0814079818301be0e843b9820f069200e40e5820701be03840c181b101e603a407a8773041e0bf410283a10dda195491247738e6a1a8c93e87731bf11dc670a85311ac100e63b881cb040e08140d880f501d203cc6738d330f82163c01c8dd89a67342c3a88d239a560fc47064d0b9a5a0fc470747c18692382201cc1b101d203d40e582070f06081467383810f8204643b880b70002441406f83d70b1e3854695865500724a02673cde91bca34842c792508f830ecc68683f11ab51e0e6e48d191b8a163c1f88dc28ee71afc68e8dd907e244da22dcdbb0d7e37120e5c1b101ea03a40788d111b1a0fc46c58783036203c40748d1101ea36341f88d8b1b02072c6c986550e6a1cdc6c2877307020f4c6c3845b092230d23c1c39f0b1e492a3b9c1b101e203a468880f51b1a0fc46c581831b02072c6c9865501e6360c05b8001220a03643768d850702352c08c80391a6635f201cc05d007208e43b982b4839706c407880e101be1cd48e086a28363060c00080e101be1cd40e581b11ae242f493e92a68ed737fc6c4915d094e071c8e143ab8ea249ea0e4d2b11b7907163ce80c68363072c8ab8001030644140f780e101be017439a81b1040a081c1d081cd05fa348c1c080c70f2a227c3d987d7038a072485e820f07660eac08c81b287570ab41a4c7511c0d0ab61c086550b1e164415982b519ca1d341ce92a8841f38542c784328393))) (q (ReplayFast.packedGroup 6 0x12c4043805d018e1e4c3cb889d111e1e243e68a7f0f0637641508ad31c1a0fc425a810d1a552b4e39e873f0e6a1cdc26586ab0d9e1a2462642a180ba031c3cb888f101e1e5444f87d7232a1074150801107a2368c1578df30482186402c82b704d51e0e39a90bd1c2a37f425882e700ba031c3c9889d0f2e223c40787cd14fe019c3ca889f0fae208c00082ef0eda38343c18d9f0c3a0a2c11a868905691e0e17780870e6a0f3c23b80d10f0529fe70a82e71bfa01746db823b0c4a0a041a28d5e8fcf00e46e44439853637620e5c01f0072385470381cb01ce03c407980e901ea36446ec8d2b1c1a45246f48dc90caa0e0421c82ef0e6a1cdc3658ad306260a8c1658da2887303d470684390ee736dc70a86f30dda1cd439b8dfd069318e41a0c625188d072e00f80391c2a381c256807d0352000402e8737039637a46e482e70caa0d046db82f501660ee48a483391b2206348af918307650d0600f80391c2a3724173807d03521cd439b82ad1bb20a6c8a2916115a50ab603e800100ba1cdc17891490772364419c81f10691072e00f80391c2a12b403e805d03f20bb40638795113e1ecc3eb8dc90caa0e0415682b5001a06ca01cc01f000200e40e587730fce0d0407880e901ea339c17a8c3b01650d060e5801f00721dcc3f382fd05ce021c93b81fb00fa017439a80c70f261e5c44e888f0f12208c4078a7f016637341d083411bca344c673410d857a043253fc01f24ee01f40fd81cb00721dcc3f382fd05ce01740638797111e1ea44078793113a208c000873705de1db453f8de5077230ec19c818d2456356a6f5c08700ba1cd46ca86811bd53656043805d0e6a36526f5c4d909aa16b423c841b079e11d2685c3b51bc91f9e0fd807d0fce0bbc6f547e79a160b943f38deb8ea235926d6c4e701c936566cf8421079e16b496584749acb0f046ee4d13857a12d4086cd1302191f9e3a880010eda49dc02e80c70f2e223c4078793113a208c39a90bd1bfe0d0470747c181a20c5a3b9c039003e1dcc3e08d6501e603a407a8ce705e21f9a6b2c01f0072072c3b987c105fa021c39a80e308ee0f6c1e782d9217a49dc0fd807d00ba031c3c98797113a223c3bf880f1aca0bc488b8d950c4a36a46d6803b054a01c26b2c01f05fa01741d091771b551f06043873501c611dc1e782d9217a49dc0fd807d00ba1f040638d0b81d203d43a88d0a8f831d443cb888f101e49dc02e8dff0b66106a3b9c03900021f043b980f101e603a407a8ce70fce30ee3b691491b191dce0e5801f0f820bf41738735007242f493b81fb00fa017406387930f2e227444788231bd6445c3e6880f010e000439a85af068230ec25a877308e611dc01183cf01ca359427586890d0a331288bcde11b5e0d1c6e74deb803e49dc03e81fb03961f0417e82e700ba031c3cb888f0f9a203c3c9889d10461cd401c90bd00021db46f58a7f8e6a42f40008737068229fa6f5cc3b1bf1369600087371b3b0ed46d54ce586720ee23b6c0870e6a1db261dc2e70002017439b8db31bca08ec31283b906720a0253fc3b51bc11f0600f8039039607ec03e83810ea21f023b9c4b50ee51f961ed810109391f063e080e901ea342a3e0cdb904760b9439a808724ee017406387930f2a1e5c44e889f111e1dfc41187d7101e0abc3e08ddd0fca0af41ed8d2d091a11d23e0c735217a37fc043927700020d04707876d896a043c3e084768683017404387350b6616bc20d84d3079e11e423a41cb80021cdc1a081cb227236f2218c7350d061a148cd81ad14fd0bf605f8dea83970d0439a8039217a007c93b81fb00fa01746e58da71b7a0bac0e584310eda33920e5c01f1b96369c17583411b7a0bf401c80870e6a038c178847308ee11e41e781cb187533963e682eb00021cdc1dc8339053a47923f3cd8707e237523f2c05d1b7237746fa829b24211e0e18b864300ce021c39a828b005e11d423c83170d521352218c0e901ea1e0a1a0c01f24e1043601a80948073163c00f927703f601f401c8dc30682378c17a82f1021a10c21a0c01f2545043607880f30fce362a01cc01f0b1e38246e182e724ee07ec03e805d0072031c07880f31b1637448a483408073007c2c78e091b860b9c0fd800100ba1cdc3cb888f0f521f349508de307720ce401c8db1021a02ca2c6c3c11ba110c66d88dd1068f0a6c8a243418ea2378a086d149076649946c5403980ba0a74891401f80fa000402e8735003e00e40868087217a130423984771bfa11e46e483cf07b637cc01d83411c1a0fc469580e9041e0b6417982f71bb236dc15e823b05360abc03891d90fb1083e04384c10e6a11dc011820f0d450d0603e805d01ea128c1a082d905e60bdc17c8dd91b6e37a414d81f9068d0d0625180f50e6a1a8c35386a90c3a135484c8d9e821b00e400f807d00ba381c086834105b20bcc17b82f91bb236dc6f48dc901e608ec14d81f90b1a37f42188461243910c602e80c70f262274218877f242237ca2c6c4bb0e6a12a42c6824a86830a5c086c0391c0e1644672801f00fa017439a8e0d01ea128408680e305b20bcc17b82f91bb236dc6f48dc9053608ec0fc824b018e18743ca87970d3e227c44786a90fae1f3489082b522460aec32b8340821b00e470680010e6e1f946e48d9d03f204326cec7350d4e187401c8e070002) (q (ReplayFast.packedGroup 6 0x7c000823f097e170c2e485c70a4e021c39a847707b60f3c2398479217a083c17281f900fa017406387930f2e227444787891046203c3d484231bda00ec0d58d2b052e373c26991c3057a025214bc0870e6a11dc1ed802308e61cfc177876d01ca040485041ab847e021c39a801f097e11dc1ed90bd0002170c2398479079e171c293820f05ca01f40fc805d018e1e4c44e88230f2e223c40784231bda00ec3ca889f0ece1e242e4823b002606ac26991e6847f083c1c081f9003e01f4000805d047e127c2e38527052e0f7c6fb80690a723564701811902fe05943d587a910f6223c3ed87b5036611643be8e09094e38042ef8d8b038e0f146938dd101060bbc673477d85ee49f222ccd59093e0b946d8823b068a0ad4884868d053638240e58dd087bf007c107823f052e000424f85c307020b940fc807d0e6a1cdc25684a108b2118461a893912761e0c1ef877d1c1e1eac27484eb10f6313407287db05de0acc1818ddc87bf0bdc1ef4783873e1bb43c14a7f9bf2373c2ef83c51b110f7e39a86a30d4e13a43178df8852f105c25484a322ba38042ef82971b160bcc8dc423f841e0b940fc801f00fa000402e80c70f2a1e5c44f888f0f661f5c40b87a9047e0f7c11e8df7098635642e381190a4e14e40b2817f1c050f7e11f820f05ca01f40fc805d018e1e5c44787a9003e00041ec85c70a4e1df44ab8d2b07be04346ac49578e6a09d23bec00107b2171c293805d1bfe358429c811902ca05fc70943df803e00041ec85c30b92171c293820f05ca01f40fc805d018e1e5c44787a90f2a227c3eb8793113a208c1c087351a5608ec15a845f021a35843be89050d3e1aa41ef84ef1ab5241602e861d04960a6c8bf477d85e61df2086c1f900fa04323bec3d9073e0004376873712ae37fc0348ce706aa35841a2892287b3130c2638dfe847f083c172807d03f201740638797111e203c3ca889f102e1f5c3d98381003e16ac0008905047a338c11f85c70a4e106c3eb87b300fa003c00883d903660abc1ce9086847f083c172807d03f201740638795113e1ecc3eb8817120a08f46718a7f00ce19fc3cb888f101e1e4c44e88230702007c2d580e3097238043be82b5055e0adc11f8dd115a60aec355841d09aa0f64844423f81a2038c187423d87020b940fc807d0e6a1cdc2c892790caa119415a893b056611e40068239047e08f415b874d0366070c1ce808f2106335466c8051015d29fe4828417041e0b9403e81f900ba031c3ca889f0fae1ecc53f8db1236a08ec14e824a94ff19fc37684170de618e41c082e503f201f439a87370b22195415a8c470566003411d823f047a188c0d98cdb2509241600f873514fe241470484c704eb0bdc13a4905841e0b9403e81f900ba031c3cb888f101e1e5444f87d7003e000493c8d23120929fe689820f05ca01f40fc805d018e1e5c44787cd14fe36c46e88db58536486a689c20f05ca01f40fc805d018e1e4c44e8823003e000439a8d1305de241470484c70d460a5c2e186a91c02368e2e484d8920b019c10782e500fa07e402e80c70f2e223c4078795113e1f5c3c9889d10460e0400f80010e6a1cdc93c8905223a0ab420d861d08f2117c23e8527255a24ec15985c7056e034426380ab1a59344e00f873514fe3824263925894ff083c172807d03f201740638797111e203c3ca889f0fae1e4c44e88230702007c93c890500020174156841b08be149c15a85c70476131c6dc49058002017468986538972131c70742ad80ba106c13e84d2841f07e400f807d055a083c0438735097e00042e1847308ae47a425184e31b89108e02e841a841f000425f85c30b92021c39a8477079e11cc23c845700ba47a46cf880b101e227444788230f2e134c0638dc505b2083c94642ad803e0ab453f84230962194a211ca7f05da07e400f807d0002017406387930f2e22744478823101e1ea42118dc3120a37042618d510b8e0464293853902ca05fc6e3490580ba0f5c6cf84b9120a37146dd86ab09b209f420d4d9f80020174689490585de0f5c02e80d10972371420d85270b7a172448284d8884729fc211801e9a57000402e8daf0986353c2e381190a4e14e40b2817f1b69348e0718d138b8e149c20d4ce78e821cf426185c70b86039429c810f08b7042c2f7442385da01f40fc805d018e1e5c447880f0002370c6d384231b82130c22d8d508847000402e83d70c4a108c88e85271b8a12e42e34a7f803e0ab46e5478386aa488a22dc5c702320d1429391d0855b07e403e800100ba1cd426385c30b921e0c17b927d0d46370453f86a9055a202c407889d111e208c3cb84d9018e0b7c22d47838002131c2e381f905421f9c3c18a7f0a72369c6e38dbb1aa205fc14d8345221129fe6e084a91b851f9e16f82e91b511e0e0008439898e171c29381f900fa369c0868d50855b000426385c70a4e017489d8dc28543131c0e5c73524b1043608c8039868a474200fc6f30dda1cd439b801f007238540e590bd1bfa1f9c150810d1bd20ab40f881af1b2245246ec80b323fe36dc31c862515a10ab670a82e7096201f4000805d0e6e031c3cb888f0f520ab46db82f501660ee48a483391b2249946af42ad85ce12c403e805d04760ab4312843904950436150807d03f20e0408642a181d203d4691410d9c2a0b9c39a90bd1bfa) (ReplayFast.packedGroup 6 0x170c2e485c70a4e02e403e805d0d7e0bf4211872d035e031c189846c8e5b1bb420b86f30c721e0c3ba46bf894601741f882d905f236f46d58dcd04760a6c22d841b079e0f5c49c8de288b71cd44058813113a213c41187d109b209ec354861d0d3d083e20b801f000206c42e185c7017201f402e86ed0dea083c14b845b047e1afc17e915d0faa0b9c58c80c714fe1cb47004b19835246fa53fc3d70a4e01743cb888f24bd1f562e185c70dda1bd46e2872d8bb6150a35fc2ef0e821cf439a86a30d7e1a1e2b485ee88b7083c1778001003e06c42e182970b92171c29380b900fa017439b84a307e20bf422d8de31b8645241dc82e71b160ce40f891fb1ab1116e05c805d0362007c00085c70a4e170c2e4820f05de0fc417e84a3099601f43a0873d0e6a1cdc1eb841b1016203c44e888f10461e5c26c84d308be1a1c06381af12760f7c2b4845a87e3128c39a86a30d4e1aa430e872c841f06c405c801f00fa000402e81cb05fa12c41f887d50c46203c4478797018e07c4107823f1b163614530c2f1187508fe2ef91491bc9083e05c81b103960bf4258807d07e21f5402e801f0c46203c4478797018e06bc0f88457041e08fa311c4b1082e00042e3852700ba188c1e783d7127246d421049398e6a22be04384768fab0b9c1758da68f9f445407246238962367a1f8c0b90362072c17e84b1003e00042e185c90b8e149c03e805d0c4611b41f886250f1236ac1739149018e07c46bf43f180ba06c400f80010b8e149c2e185c90172105c0e582fd0c4611b425886ed0de618e403e83f10ee91e263128da68eeb12c48cd872d8842426426c446d8962105c39a87930f2e22744478823101e134c20d842108f20f3c23691b48c4702e420b81b103960bf425886ed0de618e400f80010b8617242e3852700fa01741eb841b1016203c44e888f10461e5c26c82ad07e306bc06382d905d63692156c6a90d0a1daa0d8c0b9003e1bcc376873d0e7e1cd425c84c3098e0bf40d88de107e20ab46e786cf01661aac6d7863905360dee58a868916310ab600080e30e6e02e400f84c3036237841dc8339098e0bf424f807d00ba45246c481f1031a37041568d56836302e400f84c705fa130c25c86f30dda1cf439f8735036237941bd8dd50d9e02cc6d986390c4a0a6c589868316290dee00080e30e6e02e400f84b9036237941dc8339098e0bf424f807d00ba45246c681f1031a37146ad82ad85ce460a0d8c0b9003e131c17e84bf0972127c2d5807d00ba1cf439f87350e6e0ab417381b10d9e1dd40598de319be373432a86ab189a06bc1bd80c70f2e223c407911d0c4646aa189c797111e203c3c9889d104601741eb911d083618942938da90b7a1aac6d141b18172007c26382fd055a0b9c25f849f01c601f40d4800100ba1cdc0d88de30772452419c91bf1ab205f48c141b183621dd405c801f098e0bf415682e7093e034407180dd0b5601f402e87350e6e0f5c32a8313188e188c3428c4d0c8e192c621828b189e1bf411a90fb056a46b445787d9113a22c444788231122203c26c872d0aa2106a189c61d223a190c4068313113e0adc3eb82b28363007c25f80e30172000439b81b1093e01f405c801f098e0bf415682e700ba06bc0638797111e203c3c9889d10460f5c88e841b0a4e16f42e4868509b11dd605c801f098e0bf415682e7097e130c24f807d0352017403586f30dda18e43c487cf1b6246d414e87748f9f007c26386ed09861bcc31c80b905fa038c00087350e6e195462386251b391e2605c801f098e0bf415682e7097e127c071807d0002017439b81af018e1e5c447880f0f9a369411d8625223a0a046728de28f0718945698da88ed71cdc8cd8c4888470b841758da8855b02e407187ce835700d41eb847d01261e343c5888f113e203c41282ac8173007c00086ed0e6a1cdc1cf81ab01ce03c407980e901ea0d2411f838107aa020c05c83f107be470c21185df1b1635fc0e583551a96364c22cc345086319545fe442387e20e7c37687350e6e38046ad8db306aa0d140e58bfd0caa383a1f8c4b9098637e205cc01f035603c407480f507aa020c0798349047e0e04073800100d61cd420b80b90b860f7c10783f108e6363424685dd08a90f7e03382ef01c902e600f84bf01710f5669485df1a21083e20b86f30dda1cd439b81cb0c72083c2ef8d8b1b2635fc32a8340841f38047078655041d0d266c185df1ba908fe6e285df1b0102e60d580f501e202e400f805d0972194c7008d8d07ae371411e889f101a106c29385bd0bba382c2968d5a847b1ecc3eb88170479083e20b86f30dda1cd439b83491b6506ae00f80010e6a083c1728381047e115c85e84bf0b8606ac1ef83d5052e29fc13ac735094e09d421943d5810e1cd400f84bf08ee0f6c85e8ded19c200042e183cf08e611e422b85ab00fa36bc211867f0396373c14d823b00760174038877f0f02227444f87c90faa201413d82b5055e0fcc2fb82bb07a9108e39a8087097e11cc85e845703521d0437986ed0e6e10cc31c84a7238637e404485df09d21dac0f4843114c10f7e0d5801f047e12fc10787350962128c1ef8275010e1cd425f847707b600042e184730396138c172805d1b6637546f8829b007601c43bf889d0f92486a1efc0870e6a007c25f80010b8611cc2718e0e8357))))) (q (q (q (ReplayFast.packedGroup 6 0x29fe1a291de8f0703d424f805d0f0638246d88dc31ab229fc6a04039882e1cdc39a80d70002070408e8113005a03d4265849f0f7e132423a84790072310a623cd93225e34b2621c7bf251a017470a8dc91b6e357c6a28a7f80fe08ec1a2817122cd00e694680f5000a0cd402e8a7f0f1201fc06387930f2e22744478823101e134c6f585ad1ac200e46dc47898f12372a53fd28d01ea0174938807f14fd30ee0028d7b066a4804569c4bf15a530d60028b199af62b4e3a88d7894ff031c3c98797113a223c411880f1b29205e29892cc8f3b1bb41a8829083630ba46d3406f861a188c179800500021d0439b81b11ada021489a81c1004204743ce80051aaa35b439b80850002070408e8d3d02e2482c19a805d093e130426384c51bc637a40378de08f9f021489a81c1004204743ceca7f01c906c618686230362072a311c005000203c407480f51b1a34a48978d748363001426387bf098a130424f80dd01ae06c4172807f061a0bcc000805d0e6e031c3cb888f0f521f3c40b879d1aea188c0e08d5b02260474464c531259a350a40bc0050002017439b8d710382355c0158113023a34fc0b88163067248e23cec0050002017439b879d1ae6381c0e08d590226047429892cd1a811f3e0d8807f05ca131c3df849f00ba031c3ca889f0ece131426080d7061a0bcc40b87d50f9e380240bc07f000a0cd4000805d0e6e35c46d78df7038208ec2318113023a004c01b8d3e8fab001426387bf0982127c06b80010e6e1e746b98e071b6207046ac8113068a48a20d8c30d000a00043a087370faa205c6e28d690362021489a81c1023a23241ef8a7f8202042c0f648c9800a35a46a88737010a00040e0811d1a7205c401b833500ba130426384c51b8637246e0806f88c614c4037841b117f45443bf430d89760c3240bc1cb0faa130426384c51b4e37046e187bf05d21f3a3eac0f51b891f3e040849f05e601740638797111e203c3ce8623003e46046ad479d800a0cd422f879c8f7f07f41008d5e8f3b020402e87350f06031c30e87930d4222743548d328f070174040877722391dd66e884ab1bb11da639a87688ed7177c1e28d928e5b475c6dc46bf80ba031c3cb888f0f9a36d2348c735228d0a5e9358ddc8363127c25184a7094206c421985c30efa0a5c6fb4623898e12ec70645db8b8e083c2e1457783f207ec6f4442385de1cd4318926087ab1cdc178800107690d261719122861b1cd41799110849738343a88e0e803f1cd400f423f913e205a0e6c08708e506c639a84a509421da20d7c05d018e1e4c44e877f00e2000c12540b9861a039200fc61d24c10016000801f0172001407380f101e603a407a846d06920f5417891490106363425c87ce800b000439b81cd227206bc0e68005036202e439a8de11b9a42f43be920d242e188a0d7c1cd035e001400f80010362170c2e380b9035201ac3a08737047e108c2ed810f1b1e06941ef8083119207a40d688be88471d0439e8df90a7217ba0e6c57703990c4e0008690839b073433f800501721cd46f0872d217a485a0e6c0b905fa0c4c0e642b586260bf20e6c01f017206c400085c70b8606bc0e580050b92149c03e806b0e6a36ac6f08de51b9a1afc23690bd0bbe47e491681f11bc635546de862308c2046411d92c50f4a1eac44e887b0f7e1f6c10d81ad056906be00f80010362170c2e380b9035e108c17e84a7039a02cc6e682e10c45073605c81b1003e00042e385c3000a06bc21182fd094e132c293807d0e821cf439b82ef039a0ee48a48339163217bc29c8dc11aae0b9c8fd41cd817206c400f80010b8e170c00281af08460bf425381cd0c45108e37686f50efa083e2b48542835f132c00f80010362170c2e485c70a4e02e439e873f0e6e083c17e84a70e5a1a4436784230ed61aac3ba81f7035e353c14d8ad48eeb1aac253807d00ba494a3b5c07d035236a46cc8d5302320cfc8e8472d8f36188a348c6ed0e6e0bc48db4623800a007c00081b10b8e149c05c807d00ba378429c8d551bce04640fb817f07e3031c8b68164841f00140d887350396083c16c86a70c5e45fc16e8dae841f02e40d881cb000a1cd41898de1041e42f42508de28627000439b9202841f001400f80010362171c05c807d00ba36ac6f08dcd053614e46aa8de703ee05fc3484005803e00040d885c70a4e170c05c807d00ba083c18983f112ae0bf405984b11b9a1afc23682e103e2063c06387930f2e2274447877f101e01bc002841a87e30c4c1078417036202e400f807d00ba1bcc376873707e20bf431c84b10c46108c407888f0f2e031c0f881af06921cb42ef8d7f0c4a0a6c568472d8dda105c37986390e7a1cfc6d986cf0c4a1daa1f8c1b1041e0c4c39683f10952007c00085c301721cd43ba80d505f237946f184e308e51dd600087350e6e1a8c35c8d0a8e5b1cd416c86a30d7236cc16e8dd48d7f37942ed8de687e30c4c107801f000206c42e3852700fa01741f880c70f261e5c44e888f0efe203c20d83cf000a0f5c49c80711ba20a6c6d843f18172007c0f883f105f211b66f285df1b090fc639a91ee8627083c00f80010362170c2e485c70a4e02e403e805d09460c4c1f882fd016636f46e682e70d561364413882d111e1fec407879d0842031c0d78ad287e30bdc1f843138946083c00f80010362) (ReplayFast.packedGroup 6 0x1bc00087370b16021489a81c10386047421e80bb03fa07d43df845b1aa634bc6a88d4b0b8e14e401b912f1aba34340c482bd1a6910f6037813300e6162c042800107be1cdc0e0811d02261f9c02e843d0b8e149c3118da71a9e34dc6d8807f02e205943d5887b0f321afc06346238266000421e85c70a4e170c03780730b1602141ef873703820474089801900561f9c3a0873d0e7e1cd4311869f0eea0a6c3c3853909de17bc323912f05a609ac8de83a515191dd66e892691aa602048e884ef09423752311c133000210f42e3852700de01cc2c5808507be1cdc0e0811d02261f9c02e861d0c460a6c3f2918b00fe08ec3e88905109e1eb435f8d59068a05aa35fc00508c20cd2311c06f22fd10f6037813300e6162c04280010e6e0704010802d0c4636bc317843c8c4701bc09980730b16021400083df0e6e0704010811d022600b43f386bf05361f943c3843d0eea35643118d408f0f355c3118d3e887b1bb437a843c8eeb08ec03f805d0c3a24148c584ab0fa2357c6a2884f068a05c43c346bf80de37446e792691aa61dd404091d10d7e149c21747e59a72188c6a846bf9b761dd411d89048b171f9c00280011ad635cc6b88d6701e60a6c2c585c70a7235246bb81fd068a05fc884458b800a35a40408d6b01e61efc6bc91870d7d09e62c5908280e704cc4ab8133082e01cc22d806f07be1cdc0428001038204743f382791ba21f566d88d591a820a6c311c34502e2442222dc0010dda1bd40fe81f50f7e352c2e385c30bba150a1efc00101e203cc8ba8d8684f30f5c25480810fce1cdc042800103820474089805d018e1e4c3ca8797113a227c447877f0ece1ea43e6820f04f2353c69b91cf259909e639b80850002070408e811300ba08ec00980371a7634bc14d83452245083e39b80850002070408e8dbb1a7235441ef8da680e704cc0028d7312ae0f5c254806f000a35ac16f80f30002359c14d8d690476083c2e385c300e615a46bb40738002170c2e485c70a4e001402e841b1016116c44e8d750efe177c039818f1ac5083e0028d67053635a411d84a901020b7c079805d0f7e031c3cb888f0f9a0e9c13c413380de000402e873701ae0374071849f0976131c26286230f7e04cc0e0802b02260474396820f1b9e37dc6ab8d3f010205c406387930f2e2274447877f0f5246ec0b18daf0edb0ce4144420f80de1cdc07180d7000204cc0e0802b01ba083c318879c8e5b4a549068dba88e7188c02e8d391aa210a601b92ce841f1cdc06b800100de04cc0e0811d0226131c3df84bb0c46127c02e87e719be01fc0638793113a1dfc10786231b66356c6a18dd507bf05c48dd420f80de1f9c26387bf0976188c39b80e301ae000409981c10226047466f807f0fa904ce002920e80df001419a800100ba1cd439b806f026635b46aa82fd010a0704905802d023a34f40b8820f00fe0b9c32a8de308ee127c25a84bf0c4637a40ff9232841f36f4099c06f00021d0439f8735085204cc177872d0eda30ec265808708e611dc3f283de826710a400280010e6a1cdc1078133010e42f423b8d71005a0702099c20f00de1e6c2148005066a000402e87371876021489a81c10386044c08e8b190b8e149c61a8cdb0caa36c46fb8d591a8214e41a2803702e2380c0b387a5113a1e7c099850f086a37ba66dcdc31aa207f43e74c358002171c6b08d471bfe07f401b81710a72338470987a5113a1e7c099850f086a37d258cc7bf07561f3c3b4c7510ed11f3e39b80850002070408e8113000a0cd402e8081095a19546d38d391aa205c41a281630f5621ec3cc80c701e203a46c0912f1a310eae3df8737010a00040e0811d022601746e58e1519c201fc93b87ab10f61e643e780c6841f10a400083ab0b8e170c20b86ed0dea083a1d5c06f0852001400087350756021c23b802d16f62c621d5c06f082e1e6c002833522ba30d4958807f07561cdc04280010382044c3df8d610ee236e41a291d10f9f03c40748c468e5b1d0439b87ce885310a466d80e301ba01bc3b6873701ae00040e0802b0dda1cb23b6c005066a00046ba8d7b0eda480266dc42919b6194e00283350972194c25f8e010caa371266dc06f0852038c0008cdb0eda092a66dc0050f7e01bc3cd80d7066a000439b8c3b0382044c08e8a7f01e203a49588c470caa362c8978d26987700149524429893e038c06e80d700de000402e87350e6e03d461d8ce50f7e338c9468cdb038200ac089811d0f3a10a422b90bd23d2355c69f807f02e2031c91c879706724592214c4cb08521322671cc3b19ca1efc037879b19c5339607180dd01ae001419a800107b2339c25f8dc10caa37da671c0f5093e035c000805d0e6a1cdc66d81c10226047453f8457217a47a46d78d571a7e01fc1a2817122d129fe24f8005066a017466f807f018e1e5c44787a919c219546d88d5914fe3502670c05d1ac2351c53f8db899bf127c02e806b1b86369c6a88081068a031c8b691e099b7001419a87351ae235ec85e920099b335646a08cd580fe00dc0b8923298771bb40378c3b0072037439b80d7000231260e0802b0e5b0d4491c40398e6e035c00081c1023a044c0028335007212fc3968c4383fa35846ac87838caa3542396d28d01ea127c002833500ba1e0c3c4807f018e1e5c44787a90e5a01743128d611a8e)) (q (ReplayFast.packedGroup 6 0x1bd41508d710a8e35e42988bf50e9e0ddc1be827881e30bcc39a80f1031201a420b84c50d4e083c21585c6841f0c3417986ed06aa1d0439f8171020e0394041849907421cd439b8381124624ec49a83b308be0d146d841898dda0d541508171031206c66f181af8b1e37a20c4c6f50dda0a842a3830d0e6e0e041d981891b6237dc70383450a622fd20c4c6f50dda151c3a0873f0e6a1cdc1d9858f1b6e37f41a28bfd17ea117c2968bf11c221124249417180021702078c0f11b8504ce24c845f124903c615082b0818713bc2f740bd870202f432a87510ee502f62c78e1480e703e492a823c80e3380407c8d8a80df379407c8d848073000467880f91a05002600482e505c636aa004c1b11b790016179925a80031cdc00080092272002400087350e6e01c40439129000a35a409980051ad6359c14d873500e242f46b884570072030c05a80c10012017403780bf235e1d948c540718e6e01c404280010382006401581330012001419a806f017e02ec039912f21521ec48de8267064a02f432a82bd1a4d02f639b8085000207040899135038600248fa8133007202d469c820f1aa200dc0b887a080e700e4002833523b619548f640718012000439b9203187500e6004803900e601c4000914080e7002400080f101ea02f453083de80e300e404380010e6a1cdc03881c1005a11dc071807280e300e40998735217a0024002805d1ace35c46b5829b05ba01c405f84b10c4a474a099c313001100e600480010e6e44e400486ed007202f41ef8353242902f607980f10012001491e8d628073002400086ed0e6e00e416c91b6807300e40048005066a01bc34680be80df1cdc0009203001100e601c807f0102370a01cc005066a00e4004806f00e60be405d80bf00ba031c3c9889d0efe083c32a83471b6101ce39b8001076a0022037c03900120e7c0028d6b1ae6359c03784ad056901be14d80051ae60204004800100ba1cdc0638797187635a444782f90f9a46c41dc403987aa0026002800100ba1cd439b806f001235b46e68d55010a07041ef802d0226047401c8de3217a11dc23a8de1093e130425a84bf08f236f41a182fd1bd201fc0ff81af018d00e600280091aaa35b439b80850002070408e8d3d02e2044c010802b00de0f7c19a8081007236ac6de872d0caa0bf417b809d00e607fc6f484c712ad01ce02e8073018d027624f84a90efa3782039c05d0f2e223c3d4876d02c500e60408005001235546b68737010a00040e0811d1a7a05c489a81c300de0f7c9058dcd23761e0444f878b007207fc0f98de91b0a11b48978d2108fa024a01cc06f001237340028d551ada1cdc04280010382047469e817107be46ec3bf889d0f4a1e4c16e8081022601740638165093e12ac29385c71bd10026037873500e642f4004872d013a00e439a90bd010e115c00280010e6e02f42198d71038200b423b84bf0ed102f639a80870002017439b813303820f7c0168113023a11dc23a849f096a12fc23c8297031206bc063807f00f635446e48d19225e02f20d7c05d0f261e5c44e888f10461ea40d58d5b119238320d5c6ab09a9062602e8dcb1ac233546a34133800a000402e8d6b1a9244146bd80f30962031c3cb888f101e04cc49c83cf0836149c29885c71af104ce0028ad31af50276260895680131cd403990bd001200e63df84bf08b5002603787e70e6a01cc85e808708ae0014000873700121a446b88daf01e6070414d811d0f0d002603780730fce01c439a808700021cdc00481c1005a11dc01c84b5097e092a004c7e700e2115c002805d1af635ac6b391af096203cc14d81af0eca002413d40718e6a42f4002800100ba130449c802d07b62dec6b78d6b1ae2359c8828d69007603cc14d80710efe22743c987c9018e462c251861d013a35d2039c005066a01cc6218073031230ec39b80850002070408e806f07be001419a80bb251a04cc02e81ab086635646a08dc3006e05c403f83ab018e127c13a92771c02381c2ef83c50d150eae02e911e835701cc61d8737010a00040e0811d00de0f7c002833501764a3402e80810356031c25584ad094238543b58e0e8357001419a843d00ba1e4c44e877f035619542148d3883571e4c44e877f00ba10a46a34189826601cc03780010e821cf439f87371876021489a81c1023a06ac0fe81f50f7e354c6b08d571ab2352c26185c70b86177c8978539044a1b3c6ad84991a1a3574355847d031227720d5c06f00e604cc3cd8c3b0e6e021400081c1023a0f7c0d587d50d2106ae039879b00de04cc61d808507be1cdc00081c10226047453f8737010a00040e0811d022644d40e187cf186a0eaa099c07300de001419a8c3b07be02ec6218c3b0e6e021400081c1023a4a3420b915d00ba04cc0d58cd91b8506ae39b808500020704089928d082e001419a805d0dda1bd4040843d018e1e5c44787a90356171c2e185270a861774541816483574a3402e8081018e1e4c44e877f000a0cd439b80850002070408e9135038612e43298473035619541e28c46826730ec39b80850002070408e8113082e4574002833500ba04cc04080c70f2e223c3d4843d0b1619543b892cd1a8d162e02e8d39102e372221ec7831ac104ce02e8dc31ab23504703807f02e214c41f840bb9ba236ec32a8ddc80e704cc4ab80730266) (q (ReplayFast.packedGroup 6 0x1cd4353861d05f603e4075818305620f5c11c91f10fbe205420e400387020b9415b827503f21aa406387930f2a227444f88230fae0acc8f880030472117c07884d5056336841658d28855f043402f80631aad0a8613a8d811b8a370407c806307ae1074405889d1046136426a85d108f6371c2248dbe84eb12a42508df88363000467b80391a0633fc17284a100c60f5c8c9417182e206c20d7c3c31b1505c60b892910ea20f0c6c9417180660bbc0b8816b820e496a086c4c50ef900ce086803324410436019800100fa043467d8de31b56373403082dd0562084415082fd242e06bc103846d01f61aac0b583410f261e5c44e888f10461ea413a816d1aaa0cfc91542a19b56373416e806100fa06bc14c816b098e081c2e185c9042211b407d84a1000233ec08283410f261e5c44e888f1046203c15082752242135c11282b708fa0aba158c10d0066489a157d19d1a410a8625084c70e6a1aa4351869f01be187431785c71bc2149c8c24275820a368c118410d821a00cc13a82a11aca0f0439e873f0bbe1b3c37687371b520d3c19d9223074a0aba099c3a502650a86019858d00660a8213cc00104f109d6019824b0066043413a42af8d062ffa13ac6ed06aa1cd439b80bb078a35fc6c08d931a960d1413a40bb8176488a150c3c10541092e6878dd0821b1cd408680e101be47ba086c0330b1a00cc086824b0782177c150424b878200cc93a420f888a126a0e4c2a10b1e0f146c84073800201cc67c410d806604341e08da8821b00cc10781c90562131c2e185dd021a0cd4157824a868312848e6424b808e020c08287410e7e092c05542af84760e0403087e700fa1b9c376873d0e6e0adc15787d9069e1ccc447833b0f9a448c1b68c00866b1f9c6dd8dc501f60cd2086c4c70b8e149c2e185c90fce1d0439f87350e6e0b4c24c8341070204346ea8d29057a2d1c22f8b42821b12841a38d1d01f604346864347894201840fc807d01de11f484b43418fce36ec68c8dc501da0cd62508438856301843f381f9066a0ac41c0823b0b1e3834250810500fa376407d80c70f2a227c3d987d7055e0adc8ce82a90386351408b81b2866b1d0439f82d309320ac41c092bd066a163c70643358e6e11f45a182bd0543163c6ec41c98066083c3f387410e7a072415084c70627170c34385c6854303f403081f900fa0a5c1c0823b05421e5444f87b30fae0abc15b919d038606cc08c83b285430a846ea8d8d1c1a03dc93642a18942031c07d80f91b050726376835503910a5e3b18dba841f1f9c0fc807d000233d46818cf719f2018407d84a1070208ec0638795113e1ecc3eb82af056e0af415c8ce919e6020c028820f055203fc67580a7022e070c0d9420f800201ce1e28cf0806700cc03992a505f645ba039c20f000233ec2208072841f01cc000820f08823402107c6ed06aa0a5c107807285371954911420f8882083a14bd14b0065072e2c185ee83931d0439f8737093207a40e5838102660a5c1a28db31afe072468b42978e6e352c6ad81c91a19072e6e28d811b4e34646a8847d038e0d1452541c9838e11f452a41338e6a1cdc5fe845f17e101ce01980e1039601cc6f182fd026619546de41339aaa1bb41aa8dab01c2072c17e8de10c4a1bcc31c8735238901ce376803301c2072c37986390e6e04cc039803301c2072c376835508a2083a039c6ed006603840e586f30c721cdc03981339b6238248da83551ab20d1405ec3a517f501ce01980e103961e6c37686f30c7245748c7807d03de0d5405e8207039204cc14b8da71b6601cc6bf4297868a0a5c1c08d5082671cd439b813304eb0e04218420f800233dc1c0820e839300043a0873f0e6a1cdc6848db91ac249741a28274817b00cc07081cb017a072213cc7511a0d062629880ef23a103c68d08094806700cc07892a503f205ae0fb8d5481e303c46b682a10f7d03c615085768067441407892a5031209e40198001088233ea019c6ed06aa002439a8737070200cc6d88d591c12018411d8119068a2ff43a886891c0e0a0426185c70fa2149c42787ad02d500ce37683550012105c1c0820f020e00cc045c33b053500ce1c087350e6e24844918bfd08c2163c21e865508c604646dc8e1507b208ec2e38527021a05ac3d587a910f6223c3b787db0f6a004c15781b30066022c15b81c3014e34b213cc18901e21bb41aa86f30e6a18e413c8de31b56378417e8d550c4a19548e242798dda03c4379863903124a941aa8737070209e46d88d591c1246d41a28bfa84f3062407892a50dda0d5405e8313097209e2189c6ed0dea176a15ac3a7149109e61c0820f04f21bb43798639052e0a6e19e8d4e852f1cd439b83451aae358421e834084f31d0439f87350e6e09d65fe845f17e2092e2258492841f000439a873719ea33b422c8d08831303c495286ed06aa00240008cf71b7a370c6d38d511b960d142568133253a130c2e38527021a10ec26185c70a72170c0008cf70e821cf439f8dc50bde03bc68c8189086e124a0c4c0470106041c054822503c248fa099cdcb19ba1bcc37687350e6e370431c878917f630a41bf83790b221d34328908281e31bb41aa80010e821cfc179830d01e206646b68d7319de359c6b48d4900ca041c1a28189098a039404181328313359c6a483450332195c66b86ed0e6e) (ReplayFast.packedGroup 6 0x195415e82fd01220bdc086809d0f1a03941488de1111e131c30e880f230237a2019c01f1b56007c0048dcd0532000c0d48d55067e000467d8039040644bc37683510f9600cc22f8ab8803f000c0048039040644bc3768351009a007c0198040809b0f046a940398012489c00483c124e900ce3a0873f041e126200fc081040644d40eb81c3225e000467c8ced23ba33a467582df00be07f401e801f01221e2c44f87950682031c68184ab0bbe341a00fc001057a33da006c11502de058a004c00900ce000c04286ed0e6e00341018c48801b0024177806700021bb40068cfb020e01c2006c00905de019c00181a9010a1bb439f873706a206f43e589c924720a3c16a800d003600ac30e9209020247ac5bd81bf03420c5c07081ef04160294227843f0d5206bc0d487cb01021184099833d010a356c6a58d5f1aae03e48e480632525003600480030002340467b800d0caa3422006c00119e207d404082ef00ce021439a8737021a0c340d8861d0d4e1e74070802b03810026001800d021606a437683550f96002400f8de31b7a195400282fc803f1cdc04282030382044c00c8021021644bc0d487cb003e01e40b6808b0072114401987410e7e12640268dc31c1235647008d2700fe07f40b184a701de45e201cc737010a070408980210e821cfc179830d01ca126424f84c7098a1efc0998dc31ab238046938e071bee01fc0c4401f80021d0439f8cf51a0233b467b83450caa04cc684830d09310036001801f1bc6000467d817100ca041c03c816d010236140d48d5503e636ac01986ed06aa1f2c0048dbd0caa0bf4179830d1bca01bc25080c70f2e223c3d487cd067e00340b1401f80061bb41aa801f007205ac379824700ca041c0b88079010a1bcc37a844108a6112c0d083e7023a00c20b5c01f020e06a43e5816b033613940c14171809205c20cdc01f03521f2c3a0873f0896124c0c1c04d035d05ae0428737062e05ac06f921282e302143a08737245d013621e804d026505ae3a083170632037c16581ed226901361a28da70caa36e2020c33d026500e617980030dda0d540b5801e8067017c0308d4e801b018439a8113001a2dec14080e10f1d007e0d487cb000233d46808cf119da0ba40fa8345003e342432a8cf6803f02040308001061a340c01c84a1018e1e5c44787cd003e0a0411d8cf6803f0bcc00f400380064884001803308464a92001c0410066000c0b88dcd1b7a378c376873f0e6a0d4403982fd0caa01346cd82d105720a7c54d404d85fa1cf46e6800119f6041403386e70dda1cd4025824100f20a34321804d0336379439986ab20c2334a039c06705ee01ca0b8c00119f6041403386ed05de01c61a892b5051d010602080330dda0d4403882f700ce1bb41a880738c620a3a020c1f9000600cc88280670dda1cfc0858171068601040c1807303920adc16a804700f205b41a89239046a47c43ec888f0f5208f414d8d59250e017c915423d83f2358402f92728393042c59d418387020bbc0fc910500ce000439a87371a02342425682790caa081c2ef893b047a339c44f8cff0f2a21e41eb82ad0002340c0778ce90e6a1cdc6848655127612b408582ef00ce1d0437386f5061e0c5c15b86a905661a4c3ee861d109e0a2c40d801b005e119423c847b015233f40f08647088e147c20a40418006042c019806700021b9c376873719ee01cc6cb8183008e01e46a8816d032a017c08c927f24560ccc1a88d390f4a0104197889d171a1e7c0d68130830700cc001807302160bbc39f92b682e3108c019407380ce4a6a026c00108a233ea001c04d0006489a026c0030496000c0398451009902ee120826a80e30f0405d404d8066000c39e8073052e0e0402681c900ce1d04376817100f201c492184c30bde16f42e1842b01be0d4414741718e821cf406680d1062501c639e81c900ce1d0437686f500f2490c2f785430b7901363a0873f0e6a1cdc0248047233201348f9849b14be117c52a4003806600040388cfb055e01c46f18dbd00060bf432a800119f636143a0873d0e7e1cd46f284530896379c2f784931bbe174423d8c6480e300cc00081711a020abc0b882b10002340401980031c12370c0fc834305de441413a8e0100e2129c063818305410ac602f8d588543041c1778795113e1f5c158418380ce0a820b8c00302e200cc8828183055e1d04376873d0dea114c2f790ed0b790ac622e91f0855f1b2c13a42ad8e6a1cdc8ae80c700c624dc32a8dfe854308d4321828a84fb10ac2a14275820e0bbc18b418383f20d0c00087350e6e342467b84ad0caa0e0449b823d113e1e5440680c70072060c67f86cb000233dc1c086550e6a1cdc62686350559060e25683d70d961cdc39a8937189a1a1420e400382e200cc17780010e6a0c34263810d0d461a9c354861d000633ec6f18d85013a37940378de100c60f5c20e880b113a208c26c84d50ba211ec6f384491bbd000e01982ef0e6a05c426386a70c3a1a8c354810d061a44140fc80031b8638040388df705ca018c25180c70f261e5c44e888f1046203c26c827d0841000e0fc803305de1cd40b884c70d4e187435186a9021a0c3488281b1020e09d418782b705420b941578003030636346c480ef07ae344420e9241101a35f444f82390fae47c20c1c2e5056e0c34086827505de)))) (q (q (ReplayFast.packedGroup 6 0x200427c8ba108de1d742d0874b0cfa19ec5cd83ed1745207e40b838b024a1c8438f86e50dda1d6c1c98b9f171a0e9c1ca8397164228dc33b81470e962e742d087e11741207634284cf2189206e34290c4902f1c8487c838b072e29241ad8a1a901f0e5c52b480b867a3bca402c5f308b1200627c854b08d91ffe34287548ff718a41bf885c8fc313e43f047db87161f6a3fcc54b0fdf16c490c87e78baa1f8e21188b88fc3152c90c846d21a222d23efc5850b4217a23edc71d0fbe1c743ed814d186d1f763f18c370fc21f742bf89ce8fc71f7c3edd0f50fb61c7c61e84f90e422fec092846d105e41c43f187e5874e43923f1c71f0b6630f23f0c7e1174a43d40a9839714b91f86390835917f51f6e2a4839714ba43e44e787db186e054c3ee47df87262e923eec6f1052e43d42d28ba5073629723edc55b0a9e312c38f8c3c8fb316743a541618b3a08d20adc1610032056a3ebc6830ea91f561cf92188fa310fc42947cf8802092a3e6c66b0e951f2e11a86f121a51f2622d87c7888a21d23e2c75b0e951efe19b877b0d651ef608180aa8f771c7c86947b98b6248641e185d48f6720c442f845b0dba118a2cdc5b30b351ec639385468f57101c3d4c50104791e96203824a81871d7c061465d866e0ecc32e47a38a020a5a3d0c8930ef91e7e449905c8f3b15d411a479b881a09e23ccc72706a11e5e130819a8f2b15242f2479388da0f6444d905c8f1f1d7c3a5478b8bf607023c4c39f070d1e1e39385670a811e0e21483468f0316bc2cb477fa1a211b23bec70d20b91dd618286b28ee70fa422d477182a2083a3b7c5ff0bfa00c23b6c381114d0c2e2ab846d08c604941f481ed093a084426585d881730c2c05c476b8dca1d2a113c227043e03923b4c147052d1d9e09681d28ecb15d42f24763a46a41723a7c395066d1d3644a887483a3085c0e8473b89f61662399c08301fe0392396c05301511b9e0e688af07b64282100c20103ee1b9a100c2011dae07fc7af420183fa07e41008edc8dcf07ec0fc8f188dc746cc40646cd8c02070204ac0ed08fe00fc04a40f181da11fc01f80f0874716840f6403b8076107445f83a28d8b3a242408f968d83011c05446bf8cfa126a2f6c5830bcf17b43a285e68d27047410181d703611a4687a81348d1703bc01f84810129164633685908d0f15a42f2408b8c12022a334c669094a12bc81e4669a0a2128c81f460b8c161be2333c07f05ca4532332c59f0925198e0ae85a503d1198627d85928caf043c88c465389860102049c03509020e8c92280928ca319bc148462f8d9a1b143a546238b461d2a30dc3890769185687a826c8c271a9435186118c020a42307c5630a02440a2efc3d10835176e34b80e48b83131c29245918bf60a422c7c66b0521163624080928b17174410d4013a172004a2bbc6c70d821d2a29cc4170b25149617c86a48123491c048452387a21072290c439068d147e858846486270cfc189912b0619147642185928923040c24880aa8a2f19c41694515830e01b2289c06d11420c32288c2f9076d135e082819500924432078c07b01e111de07591a288eb052484a44738216427a006c1f300190666900819880db017403644658dfa184a0d9c07d0365025603d8094883f018c20f441d80c61072048c07b0121108604084648837018c20d428180c61082030c061050109ee030827a84ff018413f416580be05920b3c05f02cd05a602f816882c7017c0b1409380f6024a04bc07b012d0cc6380833088e31bfc28b446f8dfe1452236c6ff0a25118e37f851088c30e5482f445d8dfa185222dc6fd0c1d116637e8610889f225c4364445912e21821a0c8a5068110fe45287b8887b223c3d1443b913a495a21cc8010ffd10ce40087f8886320043f7442f90021f8a214c8010f79108e42d8858882f216c42543df90b620fa1ecc85b106d0f5642d88208773216c3dd43b3910a21da1d5c88510dd0e86442881e870b2214431433591620cd21c0c8b110e10dfe458886886fb1fec416437990f621021bbc87b0f890cce44f833286ab227c4024349913e1f1a1a3c8ad0e750d0e455873a8683228c39d433791521cea19ac88b0dc5004e3b7801286671d9c009431380c20d22186c11900be44fa17ec5a521b10b7e07e804722190ace2d290e085631c7c88042af810e11ba057c083015d02ae04180aa8513019c14442ad810e11c2150c08708e90a6e39a8662851b019c146428b80ce0a2a147c067051d0a5e383851e85231cd433340a9810602a2053c083014d02b604180ac84f31c1430d424b8e0e149211ec7070a4108d6383851c841f1c1c29141ef8e6a19920e4c7350cd1070639a8660837f1c2419b41bd8e6e0e120ddc08520dd06e604281ba836302140dc41af810a06fa0cdc709066506260008d08830700046834171800234120b7c0011a0505ae0008cfe8267000467c4113800233da086c00119e9031e0008cf0813b0004676408b8c0e00c203cc7610e9501c644287e080df19f4168404d8cfa124a020c069085d00e614c8038807b07dc19f910880730a7472840338ff6207200fc04b217d0026272849280070024001858d1bc5000e00181a90dda0d443e58009010a000439b80810072080c89791350382070c0eb802b0042007c6aa8cfb1b9a348469e805f020a03b401e80331b7a) (q (ReplayFast.packedGroup 6 0x9b2036c241051900de19f817d053a045401b851502c6030405a827f10e601b228ac037053a1eb485c862b0f0a09fc05b85149a670f4420f4103820602b2697c20d0b85018611d80609a5b01540af480f8716203a695c3ed10b5349e1cd839d1665348e2ce82969a43062c70f4d19821e042c2f34d17820e0c5a41ecc9507da31c229dc53b1079344e59d86ae9a23174426c46c181fa1b02687cb7107da2d6a686c6f907ba342e30280309a131c3483987529a0f155c3b14d0582422d9a681c4bf0b8533ce337860708d60702350c5a10ebe33ca34fc69f01c61a823fdc5f3100a1a143fd46e98dde1ba437986f7048a3406177828a99ff014c05349559c4a05f475b49498a9e154c2aa8c8a8eef01f4031852903f61ddc2ef494792aa25242a8894692ab155c2a6895484f7189413d4cfd83b202a267dc4fb08c51fd688392630fe933e60ff853102c933de2d287a28c4f1a143134cf58d0a0e9c436488b8e4e222a679c6770e9533c6731847f1c35001e40891912172465c003816499df1bdc377854299db0b8423bc07d08ed33ae2f9845a99cf00d48a94ce58e1a1d4a66dc67d014a127247ac3a521f523c606c80cb02da08c4478452f8a5e336c66e88f519c3161c1ad88c099b733741ae836b11dd23fe0928211033923d62c388c691e30194670452f8a5e20fe672883e8a5f339429748d389f2118a297ccdb11a601a403380651cd23ce47eb9049053a132c034806511fa23e429784550c96192432283e9121223fc48184cf0be623c422d840110ca272447a4cdb91a6132c034806519b623f4672853f11f2152c47a84550c96100448484cf11e1336e06d80cb00ce01946728ce71c920a9466d4ce781b6032c032829d05323954325831699b7192c18b8fc680770f4401d4cd5860a24ba4aec06900ca39a4718852d1cc125661d38fcc91a7234c034806700ca339429f89591cd238c47248e61067e14b466d892892b3234c0348ce50a7e037406d80cb00ce339c869875b0c8a0c5c352895912ba3354481829d054a3f1a66ac06900ce33ac7e88cd50d0a2422675c0670c4a3f5c2968ef492bb01a482d904d0a5a3cf24acc95912ba33a6389881a99cf234c672871d00d214fc06e80db00ce192c67386a5053a3f5c7e88ef51fb614b44ac868512b9339e38e870b0c96242440d890299cb037406c85c299c706047134ce199c2338c0c281791c3d338e67080651c4e05cc7104ce1831a061c0be8eb091a7234c06c80dd0ade1714032844d1e6a05f473348d38b0e234a66fc81710a1234e66e88c711a615241d390e51172108c2e94cdd80ce336e390835299b3019c1a94cd7853a395a66ac06900ca0a6414e8e4e84f70bac13d4c4d891a312e1ed82ae9893029c84580aa988f03fc0ec80a680c30b8c0304c4386d60d9455a4c3d8ad2179441f84de987707a41d1811d16cd299e19b83b30cb121261d98848824f30ec09389790256299a093c127025a279261dc9b7147e04a45de4c3580ce0a2c01380e497ff1c3c82e4bfd8a022fee39386f897eb15ec8814bf18bea116a5d1c5a10bd52e862d78ba10dba1b6432c82710ea52e862d7831916f52e7e2fd829a973b1c9c29e4b9b8d061f262fa87c90cb12e360a081be96f716bc2c94b478cfa02941694b4387fa102c0184611810e1842451c2fb0d5d228645188a0967711144404b19810619ec13082d495a715fc8694a9b8caa3f22546cf1b06763bda541c3ed216529fe2f986fd210529865308e7708f639c2530c47d08fe3c8252fcf19067e3f32417c82f0ba929762b787ba94af1604869456b8ad61eea009c0130019292e8388754939f1b740df812508dd27261ec846292af169c24c49378522072433586a4926b15f414b49258cfe1d52491c72304f924862ce85610f45074e1a3842903a5244e2fa8458920b1564331c4fb08d907960418025002e021433181e491930cdc3bd86ac917f19dc16948b191060cda456c5730f7522ae19b838508b522a68738754914b16bc2ca48a386be0d9c48948a192660d5c48f489f8ef60cda44ec4fb0eff1dfc29b48339066118a3b1c6fb0ec5225e1778870911f014c055488b8a0208d4442c4350a8521ee3448341116621b243cd0650aa216b443bc7f310a617523fac07f05b61fd2438c241051517762ee85c490df05240df486d8e261d52434c02d0fbe41a40ac4105820a218e025910c90c347f4448485b8bea119242cc0e5109f02141c4484b8ef62262420c8450b2920fe034853e906f1954210482f88460d0a410c66f05350fc602f83f0903b0164018423984720b0488347df8c061f7639286f88fb70e7c0de4319882e22e442483b30d06196436b875286230c6406783108e5f169c05281ec8dcb0e2c38e87db0fba43d4390871f0e161b9437686f1072a0e5c1c98b21146e2e7c5c683a70fbe2e842d89219116622e441887f308462074410874b0e5e0a5c5ce882d87921fe2410c5a50b4e2e744108b9a903b19dc33e8ba7103a2e6a3efc7db21ea0e4c1cb8a37072a2c8438e87dd0e161b9437685850eba168411287df0e9617bc2d586770996206c5d3482189f2152c231906508f6174a3edc3930fb5207e40085b1105e205e83887528fb7207c40b838b0fb60494390871f0e161b943768b9f171a2e9c1d38685072a0e5c3aa8b21146e22cc0a38831173a) (ReplayFast.packedGroup 6 0xcdc1d991489b3f13bc6cf513f81a244fa64ec54d0aae32728a5c25314cd44c6017801d226144ee07180d1227545262fb86890cb1451e2fa88aaa28b0fb422d5143888a116a8a0c4451a5544e6597839d227144fe3ad80e322770c3c88a51398dfe2cbc5ef8bb307da44de047913586860f54243513187ca0f6c1338278a25f0144054512b8c862efa894c3571841449e5ce91249b9b37341b3905ea24b21e4891c3b7037944866e88a4683a310a421c8217072e0e240de81a9073e07441e6808905f60b4a88fc5570dfe356288ec3d908e11e863d987a0a2330d8c572511786da2a9288ac4b509821b3a884c63b176143ce2d890f3100142ae39b87dea0bf0d8c584448f956a0d6c5cc41d38c8e074c24782d5016a441a21fc43f1ad706e41c441d383a613a43af85eb0bca35ac1c490730b0608aa6b5c203040a0e1a51ec3af0379074e0e98879837a10fe104838883a70e2439b87c5217a115c0d4905f037200b445781bd01c60e7c1db8dcb03a635ac43c843f191631dc2d991a8887f1c041b38d991901074e0158457147a10fc13682d501120d9c0e98a7a887f115c51e802b0726442417d826d05aa022421f83671ba30d8c5124a3d8dfe374451e8bdb178e0e5c38690aa9ba31bfc6af91151ba2382288acdc10e1a44462d791aa887f085c0e8843f079937066e08a46a21302d41685107871206f4880c2090371122e39b848a8c5f0924533443f887e1ff2245c48b0c5e0b4a533c5f5129742c422c491b85f21b3a472c5f514cd1d9e03e807b123623944a58d690ecd41ce0669072a1fb1cdc3a550ed8802336a627cc4f035a2a12870c217042627e286cc2171f59433e2268cdaa19b021c8348235052e0f6c09f80308a33021c1ed8519006206dc0f550c58b66164a85fc715215716cc8d5509f915e12d424e4d47810e00c40ab8d46a133168c00e840f014622bc26e849ca12f03841db485590aa175284ac6830b6634226b4c3931ad141ce0dc80d1005a22ba837c3671999417e00c801d20a306e407088ae8ee3168c2078770a07f1bec37e8be29fa3168c2008fd09fb71bec380891c9fa3440c107857d02ad39561b68aa69b6f39546db4fcd8dc216627e3c40319b539860118e609f2f08947afc36514213bde381875d0e953b764218393114d3a2674485d49d6f141c0184eb183521cea744c2111ce304943974e6997de2e845ed4e678996336a731c717074e1d5210ec21d01c937666ec8cda9cc303744574dc78e0a02942d38dc68617169c449889b1062108c1854e5589f6169c6ef88470fe64344429830a9ca30894727c36f137528de1c98a368a7b1c7c29e4e49852a18a2713c46f1c4b0f644324e0389f6155c6ef8e03108d29061cb8a409c430e4c7044e1f8a1200c270dc363163938560d48dd09c270e9c5ca4e11a0ca433c4004e0d8b5a20ba704c397148d381e2a4853c9c074344196846c8cbb1b7432e4e0183520e1a6ffc3931bfb1c046f94df7842e07526fac5f3115537ce8428dde9be309a46f7c87f0d5937b638986850ea50a4e40286af052618a26f5c64517c9043e08783169bd30ebc1a84de586c60d5c5634de38d061a245f34de186c62c426efc4fb16f528ee27d8b7b0aae28ea6eec5090df1376622385e49b9f13ec6e7873a9bab41c490c4dd194761cea6e7d0cf08c5327e2d98c9e9b9b2aac1b68bda9b9714243d84a3b8e1a28ea6e4c5af198d371e2bb849c9b87139424e4c1186ae30426e0c5af1b7f085c4174d4d81f635326dec36306ce2c6a6ddc36d155936e61b68a169477433482e47c58e061f1243cca3b17762f145dc821710f136de1b68aaa8f6f007413645eb8ebe17aa3b3c7670f6e210c39d4db586c62c3a6d9c3631619355e6ab8bec9b630d5c4984daf8726148629083cc9b570d8c5774da989ca336a6d3c6831a1136961d28c449b470f6444d877c9b43138c6cfc5810bc936763228bec9b371a0c8854d998b62365e38a91aa9b2b0d5c6134d9386ae30c2522c3971489363e90c8bcc9b170d7c5c844118822098e13182789b0f1bec37f8bc49b0b0db45594d838c7e2f926c0c68510d935fe1b38cc69afb1a14684474d8e9a2ffa6bdcaeb06d232423e3c7c708b135ce1b18aea833b0684224819c9adf0e5c51f4d6b87260e5c51d4d69872e290a6b3c393072e23726b2c35f172927862a889e09ac7085c0e74d618bea19720e9c6ff073604b40e94d5f8aae152c5e84d5b86be24426acc3410f4128de1cb838b146d355e1b68ab09877168461d4c498e6e3122333c1f90ccd00f614e803c8eef12bc3bb46278e26189a40fc715103d35562b3888a9aa70e4487e4d518ce20b425d0c6831741310e1b78c4297fb1c1c5fe458d81de16322eec2070bb9166e27e859a812703bc049479d8b3a1e72681c20b1a0520fe490883e99b7169c66d4d4f8ce22e7a006c05f0019000600090aa9a971cdc0d7802d0e6a44cc07088af0412000a3c5c66d0f1534161058d048dd318b4374456b8eba15aa6a4c20b0375351633b866b0cea35240688d449a9319ac33a81cc9a8f0f6c1074d45815600741504d43897e07326a0c4cf0ba534fe1c983369a7b210c2cc4d3b84a211623e5c7490e861f2a69cc7150ea534de2b182349a6b1bf445348738d061aba3d6c5710a7d1e1612788048a2b0bbc147427f90be1f4a05ac02b0032))) (q (ReplayFast.packedGroup 6 0x357c3398130891319cc38284890d8e43f25d8c5af1391289e5d88091144e0e4c6cf870108ae23943448d569b3f0d9c5134d5f8122357c5134d7ba1821df26afc45706ce322c2d789c91aaf190c64a4d4581c603848914bb1812235ec513c091178a024472a474d8e9a45224e4d14904e22cfa3daccc720ca32d23cac9c910c91d1e2d08d6a822f0e5c1ca8a268137169c04d409181221e546cf80910e8619d40e684b50e921e542f5867705420074339802d01c2351422b81170e8e35ac2f2854920de1bfc112815d03d606a46e7873b07da105c5a9839906851d1e5f691390f69045e08b80910e92351433a8795039a12d42f582a1003a00b407084571ad608940ae81eb03521bfc76e873a822f115c04886770cea073415080e30ce61d1c1f180e11476045a541c39904a642ca3cac64b0f29045e08b8b2d17ba45645d84795812219d4339867708ae1e5404886770cea073415080e301c21d1c1f18d5f147742ac8914127851218e2048c64b024e024451d82550ebe2a0c5f68a851f2e2e8a541c2550ebe0d9c3daca431ca22e8a3cac7b50f2a32e45ba8a8318c91e5637f879517120e646f94a659b7a355a51dc09108ae1ed46bf8dff0f6b2fb451d8bd68c370d9c5ef443d8e6e422a0d9c5af1f79045e34487131b6622cc8b740918c96024408b81318e0a1d7c87e85a10b3e381a08bc09104aa049c08b81b30261095625a825483671d7c21e859f036510f63af8457039a445417d875f06ce1bfc21e8ba3042206f41cf8dae887b299451a915914f904c608b80910ebe04c42cf84e9036717ac89d88af0dce007462383888263045c048812708ae073415080d1096a00b400e80ab02622ccc5f19159176d04c63af81310b422e8c11285e502ba152470a81ea8263456c513411781221d7c08b8db708ae073407180e107261bfc6d48342822f02443af81271b6e1d7c22b81cd0542038425a802d1ad616842f28549022e2f8c5db84fb0c35045e27d83750efa224c41887f308da118c2c9873b022e010c2db81b30f6a10f41b781309b6f167c2748dd903a536a620b873b03520cca6afc4571abe1bfc6db8dff1b52330a6dbc45706ce357a6d9c7f31d6136a61c9914c9abf1bfc3a78ddf0b5e28ec20b8be911722cfa3a7cb290e9e2f52048c64701212cfe34487130ea520d627d88328ecf0fb43d9461b87da459441a84628123024422b87670c350ca619490828f2b1bfc6ef8e0321091d9e37f839307dd1a1e0d483888c371bfc30d8b3317b60e546f9461b8dfe28ec594839507df229c4218eb087430e541a143338c360e1a048c127066602441b3905f08ae074c05282d5049237841f78dde81230adc1ba845706ce37fc65e809118d10cce22b833303a60e840528be317b60b546ef824907df211c222885b07d236a21d0c45703a602946db4333a17a115c0e682a101c60f8c1d08be3176e2f6c27d83330a92449c6af43a194762f4c5d684fb066615242a69127178d0cce1f68463106a0e141d08d2b090e0924190c08905a9049e323812684ab13a40e641278386049c6b484570ece442439b868704aa44fc45781cd005e00b400e826f02be139489f88af07b60f8c1e7812d217a115c3ca8db3167e1bfc12985371d823afc75e8ec321924344252806307de0cc43708321063e11b41998529101a177a59fc12d16ea38441ab8b6b167e15bc5ce4795a27e45d40e64255825a1bfc22b83671712333412a84fb0a6e37cc63990d1198e11b43af859f0f291a1e0e18d690dfe115c89c84fb114e210c6ef859317ae16cc3af859f09d21a1c5e651098386074c7034127838644240e9812707361bfc22b9135229644c4457913f227618ec3af88a710860e048a48ddf1985452e89a81c32212074c093839b025a452c3af859f09d2179444ec5490dfe22728bac59f0f89452e1cd86ff22ea229c1c0914b08ae45fa8bac4570c961bfc6f98cbca2db03fc053513586ce049a6b7c389147a06e2093c1c31ade44240e986ff08ae0e5c29b88a721a2210c1c09135024e115c8b6513588ae44c4457913f0c7645245f4511f81c235aa88ec59f22e93ac675883889adf115c6b791090c861bfc1cb88a70702210c47291491bbe2f542cf875f223d44260e18e07839a0a84070802d1ad535be37f84571ade0e5c29b88a721a2210c3238127838613ec6ef859317a616cc2cf84e90ebe2f242f285490ada049c2364d6f8386381c3238d6e9c0f0a841f186ff217a115c45383812212191c37f88a7070213ec84491490b662f745e487231c0e3562884cbaf229244226b0c44510091b7e27785ec8d1f0cdc29b838521920cc436f845884ab0e6c89a4239a23a2192048c39307da1bfc47283371ac21a3c1c283a11a56121c2418255047203bc04851898b621d4a6cfc7490e86367a8c3c36513d146161b289e4a3031c941a948338dfe20ca8bfc64b0c86454a8bcc363152d1e562748794a2ef192c5f6517589d217928b7c7db0ea945b61cb86ff11ca190c344864b17d1447e37f8397223e45b43448bd4a23f0e5c88f516d89d217948b3c5491ab144d60479134a2cb0e145f851618e02457e1cc914aa2bb01440574a838732094c541474fa2920ecc3a7515b947228fc8acc39522af0fb437f83430a6e35841ea8445090e0b0469551358dfe0fb489a5153a2922e128a7cc71229b) (q (ReplayFast.packedGroup 6 0x9041c481bd0c7206a40ee839f0b32092c20b87311172334c6c08cce8a731924663451989fa12361a185b30a7106ce12984cf03650cce02780a6824f02447308127014212348bb80a1066612345eb82a107b60f941f180910df6115c38685191ad2169410781471c9d14662d78737114e46ac4218e1320ca2ff45e6448d8666028404883670c961c0415083e508ae0e4c45388430f6a12246c9443f971233346398253150616bc3638fbc8667028404884570b460ccc32386e117da2f5c81f874d165e1d3c21f848d0a311d3e33a80910b46028459787071c291d361ca88a7108641943078bcc8dc3024405083331b791b260a3824a8a7b41c43ea4519841e35bc6b2448b8cee43f2244c73717f90cce38386750b460cca050c64b01410cce3ad90fc84ab159429e40a18122398405081278b3a1d7c12a85eb0bca15e470881cd0542038c070802f005a00741f183db1d26351a050c0a105420f941f1802f039a1304071874d217a0244383845706662f6c2d789c917d242ac0938b990e462f44832841711721f6c872433381420a841ed83e3003a00bc0e68091091612242d2820f0c8e19dc07080e304da0b540ee8332891702843a6809109120a841f183db0b4a083c0a38db3039a038c1f284c101c2034485e870708ae122c2d2801d01561c1c11881e9035228ec3808393114e210c19b83b30a6e17d48a7915304a636a4370907689171c040178c6b170232f45d883990b5e42ac09390890e4613f465544898142381a1cdc399146902863a6839b17b602442d186750e0e028487e84890d922d1a244c6750b461c1c24585af1c12291c21f848d042e08d4107849d0a92049404485d50fa20752050c74d07362f6c2d7809108ae2ccc1ca89c917d2146405084f716f6105c1a1863b207d0286599839517b616bc3838737091240fc1a088b30fca2e646a280a08a33024459983950b5e42f422b8dd9207e37041a088a70a9222cc42187e520ca164c5cc8bd109ee2e721cdc09107361d3c28c8503115e1374876451987361d3c05286750e021d3428c84e519b60fa416a824910b60e1469f45198e6e02446e380a50cea42642d18e610e0e115c65e85af09160b5466d8519215a0e240de870b03520e7c3ab8845908a1e023a7c39b01221c043a683930e9e13dc22b86871a7a229a3a7c3930e02168c22b8d8b09121d3c2fa83410a6e229c4598843225239446d48253168236562d787e48e9f32f461385af0e2e3e5a244c4890e9d362e1c987010b461c1c39b8457014213943a78d45176217d429b8337114e0ecc42191530712094c0d48fcd1b512ec665e8bb11995351639286050df11d3e2d18675081a3b021cdc0910b461d3422b839b0e9e10fc246820f1ade0e4c38088a7108644a43c4c5af16f61e0436c877383521e248d5474f887e0e4c3808537088a0d0442985f50e9e1dcc2d18675046a083c8948d45093a013c88d80a7019e41cc1db83869a8b152426585af0ba51d3e1c987010a6e11142fa87730b4635bc107439b8e9a02443a7843f091a168c1078d6f1b2a168c246820f1ade08d42a486752132115c31d8d45115e00b40ab85670e0222544e48a8119860e6c6df48958b6616bc652448d881a12323a7c0910e021d3485e84571bb20e4c65e8a7d0b5e085c1a088a7105e22cc42185490fca2dec8328c2709ee2e74655474d86ce1d3c15083db07c60074016802f039a03840718e6101221c1c22b911f0b4a43341078549028e1d3451d836f13711d3e0488895005600bc45780e109ba1d3c8768d6a8e9f225401788af09ba02441b38e110cea37842008457005e22bc26080e101c6168c37d90bd093a370c75e84f71b161d3c76e8e03a10a2dea6c5cd8b2245370e22b874d1abe15241cf824b03ba0e1a6c5c6f70de2380a44ac0910b4619d473090512132225405285191b85225604880871cc219d4828909920d2168c1b388950c1a12341078d6f1a8a22bc0168fd0912b19d42d180871cc242648348895091a083c6b78d8a912b19d42d180871cc2426483486fb08ae103431d82350a921df4449889504d2417a837c36d1551417e29b9149148135be6b7811d0711414604880a11bc13e5e1d391aa9dbb0e545964ec3872a2ca2760c49d1d7b083c6ffc1dd071102862d186751cc2021c2728389036e37fc83480a1081e12726ffc5a3010e1dc401883db093a07741074de181220d9c75e8dff0a0637844578ebf81c6425a6ffcdff0121356637d8d589d7b02441b38dff0a0a35ba6ffc1171bfd3ac61288a989d27083c0eb83329ca31b845bd4e15891643b221fc505087e3782708c5a30cea1c1c3af90fc9b8f19d42068dc69c070a1431c45198a3243326ffc4010b461bec8b382349bc3140c2829051070d123633a83db091a22bc16a80e1016a35aa6ecc5a30cea10342449131093a22bc06880e1014e00646b54da9a19211141988da908c91db631d876d182136de39186f89b530fa4092820e9b3f0eb40de4c11a292330a0e9d0fb026306a43c440919b3e19d40488131178236a4381875b087a074c89f88af07c60f946084da9812204c46d48c989b6719cc8984da9826202441b38bc09b3f024409882a107ca0f8c5e08367193230465138c109abf1a248a4827110d904c632581309aaf16cc4e44a278e061cdc39086f88d8f12047494131944e) (ReplayFast.packedGroup 6 0x1f6c43d448388be120c24385cb058219742c94dfd89f616526f9c701191632645b18c59073212226f0c4fb20ed376634186ac9b8f1b6441948a589f622926e1c393072a2cca6e0c35f06da2a82681c301058d024637087610806024225cc363133102461c485a70cf201e40da80910b86340c25c84928123169c33c87050e6e02442bb84929b7f01940d24dbd80ca068a6d9c091001101e6203807885fb16940a382fd111e07aa6c9cbc7175a2f5c5ed8ec309fa16cc37d908896470e545914d8f872a2c9a6b2c5a50a92092c0a38d6517b62f442a989be9b17054c87a40798c9216943a780789aaf0e545974617976a2fac6d4848988be1222046c395151101e6323861702a6051c03c808d0fb6355a6b2c9b3136a15545e34d579b16355c37d89b31b25355e6b28d570df61df44498891068241c46c78d9b1b530e5459849b38aba15444d946178b4a092c40b820f09ee152403c8647011a1c1439b87610e9634340d486169b272eb45eb8ec30d922f62686cd0d070e08140f34d5797de2fb45058bb68c2f185c0df8d571b172fb45db845f1cd101e632380789acb2f1c5eb8bdb212a2f626abc6fb0efa224c3f98341072a2cbc83b8b2283cb0324069823103c9351e0db83889a7f34fc81185d11f2934fe2e685cb1f2134f67c990210b9e409a69cc085010607aa69bc5ff048d1666453884322e216644f9845f13a934360f381eb01fe08c265fc36718df0d5c1b18ac89893427c24d4c15873e47f25cec68319c9282e22f8ba08a73169429c474f8a0234da339c05f23050236203808c8bf31a243ed886c811b0d9c2fc808d072619cc2d78701114e0d0c838884308461d3c5058489167e117c5ce8bb18d061d4c3ac86d9073e38042ca4b9d98ea18f46374a0b8e020d0c21188a7108641c42d785a5173a37b45d884cf21b6174c2a481910496051c508863d14152ec6639863d18d92e762d28cd30f6a32cc51dd171026248623a7c5a50cf2431c24d84cb0ba615246ff824a8ce716bc38085a50e6e18ec339874f0726229c8388a3b09122cfc22f8c7094771c0445388430b5e333c38991ab073e0e1c0d49171196a42bc7af48178b4a051c2be824a8edb117c4e446738ce61f122fcc407102e0d9c3b6808d0b4a28ec5ce839916ee2de45a787b508be17e25cec7010b4a2e743418337114e0ecc838884304de31a43da8c5b0b6634e2137c68308be09bc32c839f0dba0e1c0d49076973b319c664845f0f6a229c65188430e9928ee3808393218e132c51d8683119128ee2d28cc90f6a18f46518cc10b66439c59f46c988be0cdc45383b320e21b224b6c4f70469205e1b38cc7080e2dd41cc87010b4a1ed465087d58e2a16cc3e8c7db23551ed6280856504691e2634286ac8edb02343a787370b4a19cc3e287890eda0d9c5bc476d8e6e19cc3e2876d08be0d9c634476d87321cdc33987c50e020d9c3b647898e6e169433987c51afd1d3e2d287050e6e15dc863408d811a12fc68185c30e6308341c3408d864a0232370c7050cf210f203cc7050e6e19e42d38078811b023422b87010726122645388430f1102360468127091117e65b284fd0b660c642c944899cc242f42d287010e6e115c2448b7707261b84150802f003a0f8c1f290cd066e229c2fc8565076641c44218a270b351b8638286790e961d84370863d16ca355c5b9459b84de0e7c700859a8bf30d5c2fc448988ae1cc4244474d89fa4312398c3990e020cdc45390710766115c364c1bd073e09ba2fcc701066e0ecc382873708ae1d843a5867905420f8c1b38c1121563082244c3990e02229c421833707661c148a48cc10bf212241ab8c1e89131cdc39284890df2328c27b90c48ccf1a0c38a87548b370e9c2cd8c148a7315fc364426f8d06196436b8754811b0e4c22b808d04de14e46fe870116be32341cc825308ae14dc45385af088a210c2c986dd08b114e61378cb906ce331c5ba825307321c0429b8445100a14e228cc54b21e50fbe34286ae862b133c3df426f824e023413783670e02115c1c9831507261c0445390711be6326431e83ee887f0c0c35743ef890a324a18acdf3192d09be3808457190e2dd41cc83ee84ab1cdc68641b38b6243fa046c12708ae42f41b3808d062a073415080d1096a00bc00e83e304de02ac28c843f04aa0e4c38087311c0613f46538b6b0366317a28cc70116ea331c1cc8518862b10042d1812706ce023418a8667041e049422b8bf50e022e24666839904a614dc45390c910863944198466788ae13dc38083931c050c561b390bd0e02115c5ba8cc707320c5428cc2550a32328218ac12706ce331c2818501115e328407180d1098216cc5ba8cc5062a0c0c80986850a73191465f408d811a1034053c3db0541023685e84570a72029c0e682a1093e12d41f1808c89ff229c38986850b62205a046c7010e620e4c453907110864194046863d04aa32b4242c5af1bd902361a183d5114e210c5c4896d18e6133c2d78b7b0f0212147f986d909fe0234047866723551cc63808b8719a60e6412a8e0309fa32ca053c0a70a711b862808254814f168c05382350a921cc41cc86e08e6315ec5c446e18e02229c42184570b5e2dec41786d90d8f0f0c8d540a78b4619e473090bd0e0e021c22b84f70de21bdc2818279115e034425a84c1093a014405390691892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c0984255872a18ec5ef8c8d0e02095231dc39506061a0c0988bbd0e0222c221cc3bd027e01e421c8bdf0e020e4c654443980f204fc1de86d10d0610e459583930262183c5ae443980f21a0c1ca81310c1e46145de43bd827e01e42d386d121c60acc0f286ff077a2df450285af0c750ef687185af0d0604c41ca8b59134504c637f813083cb2d744f28c8d060610e209fc7370b4e417c36886fd077a1ac409f90af03ca2fac5c38c97073209520f2d0af0dfa07940a88b311bff0e4c12ac8a7108637fa0f2c6fd1786457c5b0413f8d62169c39b905f0da20ef42d786fd027e2fac5c38a0f0732086441785590c1e325a09fc5a70e6e417c36883bd0d6207942d7852f0dfa04fc0a889a9166208642ac8ec082a31bf41d084171bfd04fe39b85a720be04fc3078b60827f16bc37e871f0e6e169c82f8703072a0d0419b88b3070a2cfc81f85010aca1ed43d1813f02a20fa442d825504a62f9a81fcbc306ca27aa358c5a70e6e417c36883bd0b5e438c15986b113522d645b04dab8ab220ba358c7370b4e417c36882b321c60ef437e83a1082e37fc4f5836b15e10ef637e86d10d6236ac1de8b2f0726229c421860f1bb337fc5af43bd9b5616bc35886d10d062ec41de8dd897631bf41a088a71166210c5d84dd98726183c5924dab8d621bf436883950682229c4598843176232a48578dff1b562f02654c8a710861b443078dff230e2f025d8c5af176122261ca88738dfa0d0443f830310e51ac62d386d121c60acc2d786b10f8e22244d38b59843215642ea8853120b20c43f98905114a04940d48d0c91131b4415985af0d621f1c37e868302620ef670186af077a1d6445987f31bfd1f1e5af86831c0643c454846b1a1c61bf42d383950682229c3fe8843210608646ff89e91742373c230443984321a0c357839508722222098c5af0682229c45988430eb204c445242bb8bea1abc15d82c30f8e196a230c45706060e5437e8347085e0b240448461066e0e1442d865507d240fc35846d1871206a439b85a720be01e46ec85af0da232a438a90bd22e11b461c481a90b5e2d6484286d10daa165485ec41711721f6c3ab4dd9871206a439b85a720be1bf485e90e31bb216bc8608417068636a61c98da8a18345c4452859518fe13dc8394dd9a1c61bf486085af213e2dac59386830726439c6ec50c18dfa169c1ca85af0682229c459884322e222942ca84f70db241cc3a9868318f942f61c481a90e6e169c82f90970b5e2d645b689a922e208642a9887696b316bc84f8b6b0d06376445987f3114a16545ac84f717e9427e8b88417117242663ed921899bf337c2ea50978dfa42561c481a92109422e29e81bc887310e48415085872a229c42185af0b2a1b643e8508386061f6c1e65073828e15fc14b506b86ca0d5c1b18984a0bf19d43e2465b8bea196a828c24f130540fe26584949d830e4c4174ebd84ee18a2749c401102d36b626d8dac9cd31cec424c8490cb138562378e2517e1381e8a085369b9f09240cd4c6788be0fb43438dce98af1bf45334c5587da33ec712845c98a343a42a04b4b86da2ae2243c35d157d09be81f8ad880f3191c62a864700f102461818395116101e65a58079090e1ca4048826f190e2dd427d83950df614dc760855b10eb43e44fe426f9696121c37d807904de2d6c6288e93191109be5a584870e52024462b90f909f6319c5a789a10ab63b044238875116a09ba633c4fb0df6319c760855b1d26275a633c3950a6d315e37d8b77072a229c1c0863f18cd2d2e3238b4b18ab1b8424387290ec12e7644086ae9697121c394809100f22d2c32386fb0b5e3ef45af8c55192e133c1ca90db043243e44f44b4b8c8e01e4243872901223ef42d786fb18ae2e845ce845f116638545a54c579cd2315a243ce07090e3af45eb8cc721c627f41b58b049d7b121c31f8649199e2e242d786471636334c1808685221e37b2728caef06d627a2358c3030d6221fc70ac3950681121e243863f0c922de466186890c8e2c2466483010d5e3af443e4487890e1b8432486470ec118ee1ca85591ca1121e03c85af0c92121c62c845f1742272431d44878c9216bc24386471c29121e37f86491742117c5ab8395090d385627d86ff1716385463a503f86d6274a813c3010d5d408e28386f89fe712d40e64fd1835222927e6c36d15d13ef62d784fb0aae3b0442388b503a62292760d0d11d813e5e22b83e9092518ee64a863b19353d7e38683950d8e20ba760ce1308d93af683885f89d270e543644e69a0d61222730c8430b29394610c882e9c2b0e548444e13824a43d2703c3251c0d38462d88dec9c131f946178ded18513306628826f1911319e6338cc108be4522703c6490121380e43e90711bb31f6c3ac4bff8806124a425c34111661d4a3c4c4bf055919763c4884b17fd024603c865d1bb202445db8bdb1b0e2ccc1ca83370ef6191c5f784cf20cd3766048865d00f2361c6ec8df30b5e191c30b8b230d06229c8388ce49647282c5914df3978216bc6ab855723520f0c4174dd99d862f5c5d68343114e105c838838104de191c5ec465d81220d9c32e4c11899e376232ec3930cba380c3808c11090f0d0c20b8df3090e18fc6384c11914e0e04634845f0c7e3042701c7010686105c6638dff8d0e22926f9c45f1bbd197603c8df2890f) (ReplayFast.packedGroup 6 0x5445bc800917b6094c1cc8c57198d054632d800901421bf40a88dff166505460a8865a84ab1c9c1a94009814209546638b790cb61bf41ca83bd07420cdc2d38417070a066c124838910b606a41f4873b08ae11846648675001108e61f682391a55095632d80a121f205445c489ab0ab208642d782550baa2d5c42985a712091b2628387de8cb7028432d8bc516c6458464c465ba1f227b41b58af287030e041b38bd2870301e487c836f13f10afe6e7859a85771bf415d8341114e299c43f83810d5e0ae432d42bb857621fc42f826912260afc32d423b84760b6c3fa46678aae0e543b1462f8dfa381a2cdd05d2102244a1deccc716f20ef4634451d8ab615344f743bd872a1f1a0f2ce251a55062e28e885c8143028403c818b03ca320c6c582b397a60d8c58041e58c960792137ca4b10f907960508079031632ec65c868316e20c0c1ca86ff1161062e050826f03162f5c1b18b04831709bc05090e313fa2dd437e8395077a319445388430316321c15981e5194206a491b418b8dfa0e5429b90d109f60fb441a818b08dd0ef66c5826f01421cdc2d3905f198a2dd41ca90e313fa1bf464384fb068214dc3fe90d1210643d4092819108d909be1de862f04de028403c8599134a166437e859b169e343c8a3459b8dfa16644538381108641c42cd87c722be2eb22cdc64b19810ef605086fd077a192c2cd462f8c5e02842cc8667165217d437e8337070a34ec54a46678c5e028439b85a720be199c8b08bd88ccf18bc050859910e518be39b85a720be1bf4050859b0c5e229c83885f90c8a2dca317d0e30e6e169c82f862f13fe0dac583462f8b4e066c12486fd08c21a0c472459b872a2ddc3418a951b9e0f961828d1312250a8638a84fd0b6621043ab426f814209bc2cc82a1037a0e7c37e90bf18b61b243258ca28543028413783e5037a0e7c2d3873720be166437e88a7066e41c41c2859b217e2d94129885b07d214e4150459b978e199c5ec459987263b0a1f2c26f0dfa0f940508b2916ca0e4c3ea43e5814209bc39b85a720be06f41c4839f03520f9229ec8b310be244a1f2c3950dfa0e84453841720e20f9427d873b0b2a16cc5e38ca304a611821f2cc770cce3222150c36513dd09be6c582a121c61bf4050826f072a0ef6317819a84df2d3c1378b5a8543362c39b85a720be02841de8389054206a45ad8b3916ca2ddc3418e6309f616cc42043bd80f21c840cd83b3a1ea015421c42a18142169c39b905f0b4e0e5437e83a1066e229c20b83b320e20a840cd824908c2166a150cc1f194616cc3f2426f96ca26842a78c6683cb169487181531a1904fe2d591aa82631f9c3ab40a180f204c41de80a1027e079415083e504de2f7a1f2c5af08be282c24489c90e022f743208be085432ebc137c7010da1079609f90e3056609bc15086ff03ca192c64742a189122674502426f93b2314c13785af04321bfc417413f872a2d445be8a0b0c962dfa050c07902620ef42de853d027e16bc15083e50e022f7c22f8a0b1c0a02845f043e5868212244599099194d0a8662e8baf0e2a1c043e8413f80f204c41de853d0b7a16bc39c813f0dfe0a846c58c8c85431b54381873708be27245bd8e05082e0a841f183e511721be451387e50e3a308a09fc07902620ef429e90e30b5e1ce409f859910a11ce68718c5d13b208642a9882f0dfe362c629453d877a01e41c9853d0c2f0e54595453d80f20ef439c813121c604fc1ca8b5116fa1dcc4d143bd82621bf41de853d0c2e1bf436846178726192c30b49a9a4320efe1df85d4934f229c4218341116628ea4d2c6fd0b4a1ed443bc3e9228d14f61de86fd0262438c29e82b30b5e21dc4d389d508be12244e48395134a19044d449d58c96283a4d3c6fd133a0e544d3864b170d269e12a864b16c1267610c85af091220bc2ac8e5090ef21dc32589dc90ef1bf410c826f105e0e543258b5484df156413747c788be455a29ed0e30dfa16bc29e87c710a20e544d389a908be272432089a490a30d0424488b3213227ca3e3c5af043216641ca87730f8e2daa3b9c2190b5e117c4e487730aa621dc832477396da19045b44599843216bc1a0882f116615242a987e5091232cc60c875b21dd14f62d790e30a7a27544ce871509fa0e543b985988a7b16bc10c853d169a1f1e2a985d52116214229ec219072a0dac417855315b510e605d8352877b1bf409883bd087216bc29e909716a62cbc267839321b6229c10c8843134e42bc6ec46d1914e210c358c5af037a0e241cf81a923561b642ca44398dfa16bc21c853d165e2dac1c9863b8e2a1f4229ecbb107262c8a21cc6fd06060e5421c834111660c5484c8c5e88732ec41cc8b22877b1bf409890e3027e0acc2d784390f8e14f45a989a7099e0fb410c8559077a428a29ec5af0d062e84701845f0d5e0c1454744398dfa0e545d883410a6e1ff486890830432276c4f484fb07da384c237413fa1c604c42d7909508722d4c5b589a7099e04fc84f44398b5e1a0c5d0845f133a2d3410c85530e2a337a1ded0dd19f509562ac8c66827f154c2e981a910a214f41c3413180f21cdc2d3905f0da204fc0988b7f0b5e0e5412a8be10e020e8420b8365140e42bc1c48fd1191d095687182b3140e323c10c86ff1b5504c609f80790da20ef421c90af04aa2cac5be8b5d0726)) (q (ReplayFast.packedGroup 6 0x254c2a58960975b0e5c6b14bab8b3e36823fdc7130ff512ae2d584aa96a319ac5a846bf814a1afa5d0c5a520e5045e1c981168f3719e43cd4b898e420e02434c02f10d1125e02f9168800f017c0034495892e1d2424a4b878a1e0fd25c0c6fd06812dfe2bc8d2296fb085c2ea486190c21df25bbc5af21c9126e041808709352dd6378812281fb03f405549a393463fe41e58f9296e70e948d54b718ffa0f325b6c7270a852dae37783508fcf1c343f34b698b5617a24e0c3a513812d9610683b496c3080c5b34b5f8a0e0f9a4cec727204512e625c836713392d7688c8bb696b7099c5acc24104a92d5e34c8b390d9d0b1e15582c696430e2c5904b5588be357a5a9c7370f1d2d4634a829a969f1b6c3ab46698e463772162c0870cd10b060db813d03d50ae615c8fdf1d3a0b047db42b9969e0ae41628e98969f3a4415e8fb4966b0e9c1d28b34969b0e941c14b458e9634c40f44b3985e60a6a597c2191f592ca684d82f1061d163601f858c92ab25540c381731c5d2c9e1048b668cd30f6c01844ab895619a249cc93900052c8e1f182ae877b03341de4a67962e0d8c5f44a578e02361a3f3c7150fcd292e12a879914770bd4145403d82fa00f2507c3a72279281e5e889fd86c62bfa4fcc3671ca927ce7fc8fb905723f824f7c3a5187121ee1d2887a93d70d9c5444547827a00c2248c06701b6151a029c0530921279617b828a93bb0d9c83749a18b5e26824ecc36706da2a8a4eac7271bb927262d78abe8f1f16843c74957814a255a4dfc145037d18de1d286369367155c5f949a5844a179a4d1c3c107863e224d0c5b318ed267e2d785b313dd1f463e883c107963e523e8cffb07863e2a25cc7d1188612e24cecc4306da260a4b6c96d06b60d744cc496d939a0dac564493586de0d7c1b68984920b2bcc1b18bc491cb0e9c1d28c0090ef41ac550835d130521d62d08ef690e7047c37c43d58e1a0f52111c0d101c208c210ec22304391afe2d386be90b72a941b68bb690b3374c3df454781b20ed41a64227844e039404c8c3a891f16ec2a3441190a2123a011c7050bf619c414d82910982104415783e307b6008c13c826110b2192424746e186b62e5a247cc6f091d1af65f78305156910462fd86710522021c14d80a50b4e1b842088b4708d60b5417986bd04b60c5c065810b006206dc0f448598bf619c414d829109821c1415783db07c609e413088510047008c3388735147a1f7c0de83ad0a4a216435d809905a521461b38dc09083217483887d6906b20d42a6855b13e51b9e2aa89ea88cf429c3738467168920d663e855513d120be26b84548feb0e4c6ab47e78e2632c23e8cc43137d1f1e06780cd076d1e861298251153d1dce11285ee8ee317d432c473b85e20eda368c3ed0f4118ee1b789e88c37160c061459990be37ba244cdb11239120e73088a688cb1c54241875287ab1c5438b8c1a877b03442e343818eba161486942bf8e42072e3ae8a5682a30e9c8738d808143138c0e5407989f613f46404009857e01e400480a1070232f2004c07901420afc0048ccd0c36362c03c80a1057e00246668c8d1f7a186a004c3bd00120afc03c8151215e0f5437d84650aba268c4db860f073212244ec43d59b16054600482bf00f20f5437d84650aae2d745de839902a1119637d83670ee62caa1eac3d521f211942ab855d13c9119637d877287ab3ef45ae43bd80120afc03c83bd06ce0f542a88bc8877b362c00482bf00f20ef4232836707a9119637d90f90b5e3d7c87b43d58df62cac5e485b11ebd0ef664e855118f1002615f80a100f22e042328be307321c04004870712c6259439b8d470b5e12241a0863b18d622cc65585f90fca140466583bd184d0e860a38934857f0afc1ea80a11afe0e8415f83d501421b442cc90af06ca280239cc7230df2180e3018d0a8b3302841ea86d1057e0c942cc86fd194a13f444a908918d20d947498a008da300241d0c367057f0e841ea82bf0da202841b789b5215e3a4c6c943bd8ee242ac6a280308743362c15fc3d5057e2f5c368836f10e90afe1ea82bf16522eec37e859909f61f1c44483a1175a2f6420b85a710ee0ef215fc2bf0da20f5487c836d15d2156c4c742bf857e1b420e9c5b303a51b561f4896c8da30f54050846517b5120e918853488cb362c0044461824a1ce21eac6d507a9074e44988910fe641c40e9859487ab1b4423086fd0e7615442ae855708ca0f546f98bcd215e26ea232cb27164a42bc4cd43d58bea1b4439d855d0a92118437e80a10fa2169424190af0a0208d41d083950c1e0fa41ea84170a6e11944d744838bea154437e89b31aca363c74983e9074214dc5d583d5082e1196222848308c91f46368873b0aae118437e85af072a0d045d888b317862cfc89547738b5e3d7a39dc6d10b5e1f6c8d490fb1172108c1e485d48dab0d9c368c0090daa028423086fd0da22fb459983950912183c5db46d58142118437e86d50da30e4c368473987d2092a36ac6fd16662f441ca89a688c3362c0048fbd08c11ac62b187a28cb70fa440b446180121c3437d846116be16bc1ca87d088c3002487c86fb057e15744cf839517620d044f588b30bf2190c4f342bf8e1a0afa1dec67509ca36cc24985ab08ae164a004c0790142002465e8c910dfe42545c041518742105c35840098142) (q (ReplayFast.packedGroup 6 0x9c1364d3d8e5212e2290c38b0a4134c604185169093117c424859285cb0b9424b4d2b8ce2184245fc083117d184e30981ee9a1f03540698d0e923f24341b1891e926f035c06a8087126d348e72086551c95343e42783b48437071c10d47cf8af61f3a686c6770f89342e09d8567034508261788389041203925cdc49d09320fa422b8b9a98932fd42008503189116462fd802d12c2164467dc4c1055d104e043859084c719ec209826299bb354466cc2d5020202a2666c5ff04b61e6a458c6fb11611ba6374829a99970e741a04cc5a0fe0b22660c3ed17e132ee65d8bc493fb0d9c4fe4cbb87da2eda65cc4270a85059e08a816699671c0c38484109953358429b4c3d8b7230f25f1c36317c5329e38b83a9072222a229ec53d0fad328e300829a8e371c6c75e448985f61222650c3e3115d0e3e4398030858f0e3c16347b38f661e7a057c04f015d32762d1840d0469325e4ea80308e63082c3984c8f83ee07c40fd8eec991b1d240f44c898a022db2635c5790495319e2d081b898cb1d2416940fd808e03f262dc93907b6000a3c3c5010f0d062e27d85f507da116c22f818a98a724842ce856100ae08d25a8c60116a11996274866497631a543664b9f996228342a78c94967f1bc41a74b2f8b46092a53bc6ff06811a8e17c86a292f705e40c681911c5d25de015815692bf21cc0ab41f583ea3b5a1ebc3d7095210721c1c5751a450c8e191838292bb01fc03e8e7a92b3129c2588ea092a714b4814494794ee08644bd49278eba17ba2c5c0f90b15245669f8d3c9223057402580cf221912f625e83e100811f0610c821712ed0bce17987c1212523fe374889704f11e261ed878891e312cc25385d291bb19b45cf48d1829a06fa466c4a109a9231e018813921e91d962ce84ef0ebe1d92462c4f90a9a368c23648bd96b2292a41fc6fd0ec61b5c4a5483b829a15f411e47df8e121f7a3fbc6830b32244a3f2c6851a2620123b6c7fb067614ba32cc5a3093918861cf8273069d0eae1d588b68b2b14242a14533885614fa297cd81234e2012289c583134912262fa838518321162232cdf10cb1016602c82c488331fdc2ca435986b21c041c983411166382459f87e515850d665588aa50eda2aba1a2c203036106ae07d81aa863f07740dc415d84820a22095c4af0bbd00d6251852d0bbd004e01a801300ce0d9c1af8353122100de3008960806b00d401b895f0256008400a857b0b0e0572095c03712be00d4478858711a100de01b8013025623f42d8852e8257247466c8359126100de01b80130256019c1a984888257161c01a4037868a23f201ac0dd01b2171447e8065006a068c01b812b063e0d1646d8c650a5d0c7e2a98954825701940d188f111a100de03281a3006e23442ae8954806f01940d1806900ce15444aa8c6512ba41247eb8f391d7231ac01b411b902242e40b2403581ba03642e288fd00420054095815f02ba046c2d8895d0a5e2ec479c80671fae05b403281a5053a0cfc0eb81e11ef23ab407480350a25046e48a8c670a5e046a095cc670a5e04ac633852f01ba03642e288fd019601944ae83450832236c0a3831e8833154c0be8f38868b0d9c4ae852f11fa24742a88f39068a23740a388c4868b23f40e1823321b10c7e11781a482570c7c4af411b86ce257a009c0130e3e14bc47e872118a616c464e401391fa004c08d855102560c7e1b38914825704ac11988fd0026046c2ae85570a92008400a8dbf02ae20fc466412b8026046c378812b11fa15742a88549128e1da4468412b91fa004c08d855d0aae1c9c1af8927215e231a08dc91d11fa004c2a48065023608cc647895f0aa6069446d411b80261bc464b854911fa2ec42a9876911b5004e6508c89191a14bc48e83931fb61c2c0098b2f12a613e429983411075004e6448c8d19420d1406e852701b2171429788fd0196019c009811b0afa236c11882191f01046e6508c8d0a5e322406e852701b21714009811b00ce247447e806512a604ac097839f069904be3f788ff0fc1046e06d80d900ce24c41db895880273284646852f191224747ed88fd165e254c6d884f9117a1c2c02d83390e4a259c20c86250c421d4c23288b3117220c444684231002046c18f85d5025e004a597cc89191a32841a2857d19123234297891d06ca236a1a2c0dd0a4e03642e2852f11fa1bc4065806900ce316c8248fd71e72254c1a288b908462df4473876911b608c45974ca1991232342978c96991b322447e8c8d192e1c8438f8c53193b0d5c48a4c97923a257c647c7271b6132362d888fc99130d9c64488fd1ab61c9c2d889149913019c1b3835f12220d341cf88609907115c0e047698b4a1da263cc1ad22e10e862d283a08237046c08a846c98df13e429948c582fa2312635c6251a11316e27c806900ce01947eb8f3920920d1445988b91062108c23185d307d2132c22a412b91fa316c06e80d90b8a257c5d889530042005446d815d0b1204ac76843458e161d5c3a983450c4a24c4392896698cf16bc47e4c658b62234262ec06900ce3c6c77886251e25316e2d8895e98a716c44944c43867a0cec77a4c3b82be068a60fc06712571bbc1a948fd925623f260cc24905a12fce3928cd8852717cc45988b5116e217c227877b05252586338829a92570db41ad896119ba24aa5d8c527128e) (ReplayFast.packedGroup 6 0xefe2f9854d077d1ece1f685570f651e960a687a28eeb371c683443d8b4a051c12bc57d0f4901160228a64846f0bec26586b2808b19145f28045172a2f5c3898257179a192c2b78beb0d3e1a142d7823720b5095e3228be50e2601145ca8bd70b6208dc3258beb0d3e1a14708905b117215ec2c384231782095c4dd40458c9601121d5c67d087901165f58b9517ae0eac2d7864917be37ac389804487572e545eb85531376152c5e087751766192c5ca8bd717d6133c1d588b311721fcc2119171214606a410882171486215e2d290d68eeb2e545eb85531376152c5e08e931ad2192c5f583ab1166192486244cd914e472c19143bfa12a234a088c0770132044211bcb95046e149c2de43ab972a2f5c7088dea8693052c204823c846f42245e68beb046e2f7c3248bed1b062e545eb8ded0d0a22dc684877b0a92155c5e08ef11cf62eca12bc2190ab2175211bcbcd17d601145f28ab104ae2f045ca8bd70c1e2ecc26782370692214c43f88b30bae1acc1e2875686932e545eb86fd068235a485789bb0aba3672161c285048d095e5ca8bd704ae19145f6876310c21df444d8423077d095e5ca8bd70aae367211bcb9517ae174c42b877b0ee9011637e8b9517ae37b434282930be633a41d588b3116a22dc266885f089e1dec402845b0c521abc02285df046e20341a483410586095a862cb8117bd0a4e34282931bd91dfe37f877e911715e42ce888aa1830fec11a50bd828e069a3b4c5790ed1427e0d684829c9f132c3df4b95972a1d7453248838782220a5cacb9517da427c7274b958b022e52094c6ff02512e5684f89bb06de2fb41ae90d30e422e5284fcab106b62e545c48a64a133132c2f6471b8be61c6a84bc56d0a7d4256712845a8fb31c1c3ec4da39b46234a844d1770e522992673cb0506da331a669cce719a21a246694ce78d061a1466740e980f601740748ce6a10b1c8c2a15083918e052487a4cc5873a023c6624d138602344a1d5c5f31bda0eac31345998d0616645f8426f84de1ab259dc685167542062d182348463042c118507f863a0e34198424586a20d4c17a8244a0e71a143ac506f917a066a82fcdcf100940fe1b18a9e9c1319b47044b5b9c722d6a53bc39714ed408e227871a9ff709547edd0f50336052405d49258be21b5c492829a9faf15442cd4e5d874a48622c7c08b0b1d1d66887875894570e541c58a2a906f12b441b4e5b9cba11f472d4f1f94c23c7a7e8c01b005605627dec14f027a180a056c0ff015912d62a28455096a0aba75bc60d0c9938561f68e148b23047c75b44b78b72179c25b853e8047164401191069f6b1dbc1308ec29f4704740dc4e8b9f4611fc7454f81823a080c0dc4f5f81fe013c05446998ebe1a6249cc70912721be213ec57104f9337e2d78cde989b0a4416a84c118993bde015801904d5344e3428d130f093bd633882d49cf7133c3564a018cea1d7c83d47d98ebe1f623e6c14f14011a6639a87cc8d2b1a5401b45db8d32176a13fc27f122531de2b68255050a066c63b8507085a150a63bcc771c73015402581a298ef00c409c86149403097c0df49d7845217b2094c1290efd25264a489d70ab6157463b49d79292275c65249e189c642824ebc9490ab2320228ec51d140227b42a589f68a3b275c28e89e293af155c4f049d393a6275c2ab89de9c6338c4776817d1c7138c60c681791c61165e37883508633117c18c8596967717cc3568b3b08b5338e0338e7a92f725ec6714ef18a0232723d1c5670f453b5e1ce91369da31c243a54b2f88022cba761c67b04f13b0633f88dc83a713f40e94ebd87d2115c35f48a38ce200dc168867f1145118e27c83ed08c53ae610685c49d5b19c41484e9d84b20b5274cc25f02aa06fa4abc67d12ad1d4e44a87529a431bbc1a7495592aa06040c98d20863f047418f4e4b81ee392a4e0c3a7138120de1e988369d231a7c35284c1052139ee120881c9cc3478c0304e55a2c60b52728c6710e950916122828a9c970b848cb4e41894607cc0bd852d1c82002c1f84e4182f607cc709c52d000d148e25185229c1317ec13c441b8672125a176c4a705da465a003c0070835381e29683f08c6b18d41454e058f5e20541404e03a17605a26ffc5310501131626280409be70df43d74df18a5a06040b44d4d8d5635326f7c4a5251120761ee881c994320542ef427b897e3282008c625096246448f1841d002209ea6eec19b21ea376602a815894070dbc50149af935e0d941b78bb695970e945654bf9874e0e945fc40bd874e02f26e9cee90b963bb2671cce31c6e05f47754ce38326338a4d9c8e5074a364c1d389b29b8321e40d74dbf8e4e15026dbc5a7092526be4ef8367135d36ce3828709048209b26d8c54b120936ae0f9852d02d134462518d1085cb01fc1724825809e057a210c47b119a1954412823f084134fe02b815e919b11ec4664c43810634fc16a43f187e2001c007841a94bf310c52f4da18442179a6c3c20b226528865108d8688ef00fc23b4d93874a0e9c5fb4a218432084c5104d87931e085c4b94d53842e354a6bfc5011b6d35962d082250c35358e0a985a51a7123b61b388ec9ab713e42a6846c927719e46ad4085810e020c042808f1d2e39ec22f81ad127535862ba80c29ab7168c206849a9aaf101c3a74d458b3a15d43d24d3f802e)))) (q (q (ReplayFast.packedGroup 6 0x3ba477590d91ddd07c60f8821b06ee0f2c77743778caa3cc486c8f2e84370f2c77041f19df23c3c32a8f06812b09040258db30896025c228844100ee114c31986430c8a18fc3168631017609b40d882870c2a135c01f90f9056e0924032821b0e7e0b34338867d06121e4404a88df127e25041cb8c56812b1e441a8814d027243e430e816d2106387c1e78d6f164e2e8c10680e5093e0df40f88f091dc6025478541f18f220b841bb906d03e10df63c88f371dde3cec04ac5d101290dde17086ab1dd23ca47908ed91cee018c23b4309810e0c2210dc1b10482012c31f826d08a2025c22580650436125424e80870e820c263ef9082843709040258db30896025c228844108a618cc321863f0c5a18c405d826d03620a1c30a84d7007e06c404b86310482012c31f826d21f218540a6863306a20a1c32286431b66345c3b080b30b521d2a01fc35121f201dc2f69091041a1be46a48d17056e00fc0418c6505a61d0c2f7403fa122172487c861d02da019484180e5079e1f7c24f8bc10d821e4404a8ee91e6e3c247948f211db239dc031803f19d9025604a80ef01f239b204ac37d09a6209c414919106ee107410d8f1d1ce6025479341f19dd63cac7858f231e623b6c73c81f100c603c20d8c04b0c7e02ec15b824104da18c432280970c861874229844108a2112c03291630512444c0de80d501be038c16c8e1f0fd2298426b8139028a11d40d883cf061243b473743098b5617b450c877713660c243a8c5cf1dd50c261848f010ea23c3a3bbc7511e6d0c2607d83091e5a3cec76f87771e491fa6834883a861303ec25386ab21ae209c41591910fd210741848f131ceb0db44724e1f84fa141c70f4e6f8b7e2e8e79c8f351e1a436479e4a618c7e025c22990f70341286678a8f011e2e436478d49d393a6309c1b68ac093a70d7c1ad8b10927324e41ad836d14a524e650c835f1449025e025910d019e21c432280968fbf0f8c3ef4121805a048449c479194c23c7c4e98e74812f2444025910d019e21c4392861d0212039c06880cd01920b7c00f8105089636cc12080651cde114c220863f0c5a18c405d82b71bf60d4408e91f50df200c48348591079e21a41f181c313760b4c3a187910b8e2e8c04b4e6f8096443406788710c621104488804b221a033c43887250c3a042407382df003e04142258db30482019431f80bb04da0adc87a835101663a6c1e786c90fbe21a428183e30386336c0f484530b421e4404bc09714c23c7c4e9c4811e5d025e04b89d31e6612841be49d39292274a3c8ce6d079639ba1bec78d0f2246441be841d09a63cac2e88ee69d372444025910d019e21c439280c91b660904316838e9bf718fc8744d898cfa27826bcc0631a99323e0f98c8f03fe3d1a6b8c3cb1f412fee1c48bfa9a4b43240b1421ba0063e147ab8e9b0ba2086a3e1c54d0aae2bd22c5c205045d071e3d7916b102a1f0c20e8d891bf634946b881c70b1535de18681691aee14ac6bc50f78096135c87444a18946129c2509040a1e7344480350ed8b8e17b2874c2410c29439e78483c11e2943961b68972a1bb2c741818a9ea1b31aac83650d7894e1aac26c50cd89623812172c1fd05c943262968e04a18f1d6c3dd4d3f8bde081c2f245f78bee1a0442440c3818613bc4174d2d9a5a34fc13c50c59d5a13044b04a3987260e5c51c506da0da332465b854b19353d6e338860905353b566888f5a83eb07d40fb81f303fa3d020fac1f503e207e477241f583ea3b52851d0a31dde07c476f50a383ee07cc7a44e2382fa05cc71141879d6a061c71546e78a9a1b9a629cc530dc71b8c3454323959a2bd455f8ae9075216cc19150958b662f1a844c6070c1235fa311c7070c450e3e0328049071d35362538d4c99ff0e241d84bad957e2b242ab8aba8ee71d243a187728f071e0c5d64499893233fc249479b993a1bdc3cd4b2f8afa2cba7c0c7130b5e1d5a7bdc6fd228d3d7e59c810e9de3133c35944198ae21064015850904fa292a5a7c4031c1121364268417086622e45a74dbf8b7636fa48dc3b505e2246a61dc42b17fd00863938ef0802b00540108065187510660d081a50092057a191c1ad09f6106419145458a8a2c8c2a14ef18a8639062cb82f5172937fe21a8bfe9bd73d6c3558f7a856b0e9415a43eb8e4e0fac3cc4daf8a0205824d8c36f13612d3e5a78b4c90db41c44364dab86ce36ea6cece1b17dd2f8e5f18b10937b26f44cb8365156526f61b1836b137927fe1b3911692fb27fc10b897c936f26dc5568365132126de1b58363136d360e3358bb1098a07026bfc13b029600c210dc1f1043509f6391827c895f12bc6ff4d1181f23902683c17b1b5533f607c8d1099131c548c449d78e0e35fa0d5c4a703550d262be834889e313c44eb4c538946177a3e7c5a30f9d199633a866497ff159c6444bfb85e245f2095c52902551eae2b187aa97571d745d54bed83c23d7a5f5c1d71f012ec63358bb092bb01ec4ae4be58a02314a434c02910d12f7e3808dae969b0e2c5a64b578e122fea4b6c66b16ad123e393848e8e5b24d44b640a18b3e028207fc0ff0e592f5e07f8cfc843703ac10d4bcd851a0a2c19c82d9092d2f062cf85ef0e86124a5d9c20b023a077c0dc4b958de20d4a558c59f0cf2138c5ff4a438ebe44724ddc4510896336a469c2f5051d) (q (ReplayFast.packedGroup 6 0x37c140c281055a40a41e28fae855b0ce40b682ad06f304740de8b66855b03ec0fa82ad06f2128c6b8437980be125c8cb811922d63dbc6838f48855b01fc03e8f5483ef0ce40b68db304821874319863f0c5a18c41368145012a02cc37c830904f61284851828101f607dc82a90411a223e92140c477202107de040805f038a125c40a811907ae3dba0dcc89705de190c68b40338882010c073845309ae00fc225804b048201941be86330c7e190c316826d006609d40dc41c7879e0ce430e84c90fbe071c6bb41b99b6609040b182892226035406f80e3037a387c2e381210c2a323c1bc4163894e051430e867f02da0ce404a80b30df20c2413d816303720a041eb85230a5a40c20dcc1b91ece3d841e981f684f741e47d141f7894e0fcc7a68f671ec21aac07d84208373129c02f807d03ee04646a68497035703e47c241639022464485c8827061a06ac1f9403380860904025837d0c7e09b40738145027202ec3168633088211440b6845309ae00fc2258db30065046e156902c81e33d8c7ac8e8101e23dc2019c61d0cfe00dc0198dc1037100ce08d816303ee00ca0b1cf731e9e3da47b18d750a5a12c437c828104f620344048f708067017c03e811910523fa48168f9d1bf21be413d903d095a20dc40c803322d607140b180f70672458c8004829896205942968e0b20663fc437c83d104f61074827880d101308fc41b41659c0a059208dd04520ae40d47ba8c8f0a5a34cc08c811a86f3017c6a683788c2b01fc03e8f528bbf1c841a8437d88a6010c036844104820a2c01080e301be28ec680845109ae0df42e385e68b7f017c258852d0bbe392c7cc43f79f0e0f0c7fb43f39eae3b5479f437d8b8a1f421bcd005201e34447c5412b902a04aa172c1ad054104261af8a8a81cf2444025910d019e21c4392810901ce0344064804322f60b7c00f845309ae00fc2258db30482019422086450c7e18b440180bb21521be41c7906907c60f3c1728355877a179a172c2b70c6218742df84d30ba20df4172900f06aa3e22172c3792092416c81c86ab05c90de60ff899f02f23e7c1bc8fae86fb3e9c1aa905686f30b84031435582f2267a172c523101a46448d988270d16233475242ad80be4004750903d1f3a0b8425681f301e1010e229804310120fcc1bc804b0482185422586490c8e43d412089e500da185446e8a3b0b2e08f40b3ccd314ca27e434486830a9a32ba021c3f304820de44f2806d00960a2c067910d0c2a2374306816d05b2038c19c8a3b1a0200fc22584510882059c82390071d9640747f6902f01f60454287804303fa0b940b184a10f4e0d541be83f7079e11e415641678a5a059c41490171ffe3f9c81b81fd01f601fc25183f082cf059c0b481fd1d8d20a61e887a70f5e0d5440a837d006a3b3a404c24106f201b4025828b01aa36cc403c0650882200e393854319de1bd428e43f384820de44f2806d00960a2c067910d0c2a2374306816d0672340401f844b08a211043248647100e334c1f98802900f279451d9059202240a47698ff52096128c07d81fd022a01fc5e643f39476201c40484b103fa0fcc766900b1fe2045403f830717990fce25886ab1fbe3b147fe807f022a010c1e88bcd02c613443d3835507e5202681086ab1ff1201e82186ab2005200e1b6837a8fd342ec6f8477785fe0c145c547518dfa1bfc64845d180fe01ec0408e968b9b03bc07c8e8c8b9715d42ce824a8abf0f44031451d933a325a269c9490a3911de8798f8c87eb14b42959004824304845b34379809637ea1bbc3770a5a41b42959005208a1aac826437780be0de429890571ef2416c1bb900e86f3410c7b5904b20060dde03e8d4c840308041af835b15fd09fe19e820107820ddc5648c3104fe0a9a1bbc71103620db42a6859b1589080655e836d183506c61b68aba812f14b4629406380c612c48c940958e4a0d4201fc24108a2114c01f806d0516037c07181b10b920ddc39385c5012e191c87b80951dda3cd42e88f38812f090401f828b01c606c406f806d06ee1c9c39086ef0de20b6406a89e51476340404b845308821144225864d11ba17242e283f5005a0f9c0de8b67039a080423c8c9d14322e8c23b837900fe1ddc2e58f3b1af23caa1fac5c900ca0fd45d184770782286223bcf090b963c2a1facd7f04790de677d8eff21b23bf21bbc241007e01b451d83508363025c01f806d009609040d886150c8e279446e860d14760a2c6808453088211440b6844b1c8208f487383771e0a3c2c7598f031e1e010c1e8850f07ea200c404915106f2148c2af836d15e21a04577437781f60ddc403882721ae0f0478d437787820dda1bec50f00860fd21bbceb51e263c5c788804307a22e1a0d8c241007e28ec68084d7036207c61e183cb1e0106c677183c11dc900fe04b845308821144225804b0482019430e86450c7e09b40d8861509ae053401f85ab0f5a17b404a81f11e6635747958f23094a0c242918f31232211ec41384d301f23baa0f8c89503e20db457a41f18a9a3f3204ac5ab012a17346e940958ea23cca01fc1b10482012c31f826d012e18cc1a88615029a135c14380bb0c6218b4322864308a61104228844b1b66019401f809501060b2c8418e1f016600dc3ef81f084371c447eb41f183e2086c7848ee31e161744673421b8796) (ReplayFast.packedGroup 6 0x192c06d80bf01ba1a94065831700ce019405b892d11de1a1466a80c199ae3f2205bc6450c9602fc032835d06ae0d6c67088eb1182068c0d280b7028a15ac11940bf925e0d6c48440b781b6037435280d9076e032c18b8069016e24b449488ef0d0a335478790070a5a404205bc069074e0d6c48188f90d0a31744a9901c81630a6471e4097972a307c5138490810316746b0406b8dfa37d2031c72115a5017e2d2824a808715b46d0403f8b6629c201ac89506ce00ce2d79094801f10bc163400b8166000a003c04b1b660904032844b007e010c22980e702da1144220800705b20304062887102ba1874319863f0c5a18c419c80bb04da04e40a28095001e017c005808305961b0423a80b308f20f3c3ef8033006a14b4701841c806b00d480382e71fb900d616d82e11fd900ce06280b7006600d480182db1fd500ce40891912172209c1868deb09a9002e02582411b66010c0738441000e0b64438815d0c6618b4318863f04da04e40a2803f012a017c229816d08a2003c05d82b70672187406280c10896002c0198063209640ec75786e30069018e0318119061a34943d3902f1d4646cc34540639ede3d9404b8e828067031406082e700c601ac7a6852d006501ae08c830d1a4a1e9c8d98e950d163f92031cf51061a1ebc40a80351fd5017e896827b0df100d629183d7206100ce8668168801f0ce430e80c5018236cc00786f904f600cc173803480673ddc82c8033208d00d67f88f4f1fd200ce08c8d24801f02fc1738dc48017039c00382d910e20574120804b0c7e09b404a8631018a0304228844b00ca0c2439f8741017e127417381c71b89001e12080071476190c13a80e7008609040258007147618fc13681450272053405d86310c5a190c322861d22260ce41a5845109ae002c2d585ed088200fc3d681ff02da114c2258db300ca02cc37c837d04f6003c23a83cf006a1b0423c837702d21e9c3d7823f102a12bc019903d04e640b441b8fe8806b090431f826d029a18c431686430c8a187419c85ab0bda1eb40ff816d1b66174401a81f70066058c03184d120da173201ac4ab0c7e02ec15b861d03fe05b402f827301e2046c08c853102c9003e014850a800f114402184d701ce002c2d585ed088200fc3d6816d08a6112c0258241000e1914319863f0c5a18c4136814d028a02540de91630512037c071812100d6003c01a833d203101ae01a803300d6173c44a893906c20e5c191406b867a3e3a01ac5310401001e0738441007e002c0ff8451008605b422984d708960904680806d0516279419c80df06f2003c25280330a62001c0b480fb01f21ebc7c4812b1f0500ce01980fb035500ce25281ff00be0e3c7b783f31e863d34355807f1bdd003e0b6827f07ee003c1e58f9c801f12cc0ff8531000e05a405880f70f5e45ac7d388150b7d002e22084510086039c0b6845309ae00fc2258241006611e4035800f1a0201b41458a3b0bbe00d400583f701ee0f047c8400b8102059c0cc800b0796402a0ccc3c32031002e258852d000f0fc4005800682cf3e9c7cc8f9d09620f44709408183e607f47c8403581be135c01a837903e900d619c84d7010203ec07c8f891f0a3e0c3f480348103129c26b802101c6037c19c867f02da012c1c78081028a051c133826d1a9e19ec32382d303ba0fcc0b383cb1e8902060b684a706720e3c02f86c106f225741f9843b0d56208c26c85c90b8a3d1c7bc8cfd1ed9003e035867f006611e422084510086039c0b6845309ae00fc225804b1b66090430e86330c7e18b41368139028a1b0414084a7055a07cc07c81c703321be4007827b222606f40d7400f806611e4035867f009636cc225803f0086135c22980e702da1144220861d0c6618b4120863f04da05143608281094e0ab40f981c701f20194007833922c60a2488980d501be038c70f85c70fa1003e02f838f0102071424b8815001e10747b3847d1cf9020603d80811cfd0e3e03e86728333352c0018199220a444c08c841a838f039c0218241009618fc13681450d8202ec3168633088211440b6845309ae00fc6d98065010e0df423a87351a9642a46a181cd038e458a156c065055a1b140438e1f06fa42442de8d9086fb021c37c83e3071d0ab623e847b1d0d0a0623c82811b1a3e647d486f903723a2a140c1f305023a844ac8ea91d4e34a429681650df204646a48e80850307cc03d80eb050240cc81684b11c0d0a0603d847908fe157c8228df9207a1be40dcc4bf164501ae019847908821144073816d08a6010c26b803f0896012c6d9824100d618cc31f862d0c6209b40a286c10372383c82c90471f5640dc75586f90a5a07cc1e880eb08fe001c829849f164506e60dc82811a2240ec2408eae850340bc2408ea283733e6c2408e8e80d71104228804301ce114c26b803f04823404036828b1476279406f828104fd00ce22084510086039c22984d7007e112c120804b00ca00cc0dc806b055a09cc51d89e504ff40941e18faa84e705b4120863f0c6209b47079059208e3eac8069037061214b40f980f707a2414c254800680d7010c073803f00960904124827300d601940398289222601b406a80df01c6191431f8e1f017609b401b814d037a171c815827f17f10ab601981b90882010c073845309ae00fc025824100ca07dc1458a3b13ca))) (q (ReplayFast.packedGroup 6 0x20c422dc45b0dba11ba411c54d01f5207627c830a9033020c16a48158b461e92408c677188520361cb8938822316ac26585128173044405c4809872e0e543e1854d1461200e33c85830c7e100c55884e313c212f48fb84548bd317a45dc855117751fe60a387d08dab16742bc86d50896092a3f4c93b199a103c64e46d58af2068a19ac5f508b61b5419a47d1871221e47d143838b960e0c371c259037d0a061c98395133509861cb839512e908de13084070501084e10986e283f7336c0fd8956802b08dc00a47c98b3a355a3e1c397072a28ba3c7c7090f1d1ece1cb838b14911e9e1cb839514511b8e10c8a7885032e3474c82808b771b8c08b43d3909e0f4a20dc5790835046e2ab811a85271c4c14940c589d20312021c5bb00851d4637d87508eeb155c3ba47a3989a0a6a144c7230511082604182088f3f168c62447958ce23372248c491173d0a0658c82808f2343844bc821914e91dbe3af848a88f70e2c23d476982a633da3b3c395072e28b239cc397071629521eec3dd00af015c20a47338f3a0e0e20483fb07ee059c1c1408d87260232373c393072a2c92371c0090b211b161cb8a6c8d830e5c52746178726185a345c38b072e296a340c38b07262e9a339c74305a1188e27e85b3213d18563738c7f0ab627d2301caab0aae2a9a2f4c5570a9a2f1a1c7c391071d177e1c98a408bb70fdc87a45d18812015412545cf8afa0a5c2be90c10589173611085ec8b9316bc64f45c5872e0e5450a420d841a14fa2dfc07b21e916461c983951641163e0cd90f51dee3762254c4a905a1158633e86228a8f0b143d145418e1a1d52296ca0f0ea907b607e81ec8a4721cc0ac451d80a201540f6450b82ce08d220ec743083913660b384d889e7065c2f244f18fae0dec3aa44ed8a9a2be2270caf10a9a2bf226fc28b05de0b4223bc7c308ed13761b389b089b30b145bf44d18ac643ac2a044c98e0a1cd42fd89d48967279414d44b187262aaa257c571197112b609b819e8957251c109821713f512a689782d2894b04e40cc44a18b622df2170c4ed09ba039202fc0d101c208ba029c59d0e0e1d7c0a382250af20b8402f85ef0916014c0f6449f872a0e5c5194491892231ec2aa89e682cb1cdc0b244918ab615344f8448988be4532241c3931db911fe1b38bca88fb00bc00e826a88f70e5c52c41fd842e287a088c4e109e6039205cc1fd01ca02e4088447795ce15445744475934233921d7c3ad075e03920e3c01d038d0fde0aa83f687ff168c2078297046a0ffc162440f8b46140c0b382c5081e092a1bbc2d106ee0b4a21dc3971455108611081a4883b1d242f7441b844a42f20d7c11d035d0fde0a08030825313e409443f3877a13c21f8c249024a41fa098c3a50b6204c20d5d0f50356066a139c50704e50f8e08e815887af0e7c49243d38f9a0e240db812087a315846d743cd8ebe13a42cf85ee878b15245b4438f835a0e3a076c68301d90e3e45391cb170504ae2cf812a86fb180441043798d361a7407241779e2e39640bb8f9286ef014413643618dfa22aa1a5c3e9024a1ea219ec227037d083e10781bf0a0a140c12f825900610c8e067909c80d31e440be806919e211ec2408e1881b303640f54237846e336a184c2d105aa0b9e080831685c316943b481470af208942f48d0503cd0046008880285b7004428e42d98022387a163c01121110b160088d7e855b00442c74289802231da140c0111f6909fe008859084f70044301427380221ce211fc0111f7908ce00885da844f004440e405980220162104c01104110876008876e83ff004446341fd802208720fdc011058907de008822683eb00446d641cf80222d0a0e3c01110d102e600880b8838b004439941ab802211d20ccc011211d039600880e482d3004426f4031802200c20b3c01120d105963848a0082c70e7c1e6412b8cfa3b42090c08b12c1046e1f687b30dae1b643ca845a81f71d9c3cf400f801e244a07bc38508b217c414d40f18cfa029416a40ed8ef61224357400f801e219a074c45f0f91039e1248125037d037637c808b8022022a06dd1451c4a118a06ccb6103d9032e1cb8482818b19d485040bf8406075c11540b78022020c412803120d2025e1ff908080f700440a7854680d3396c70b406789f21dfa032c47b0b25016e3408044802b029433e82d680270e9c3fc4011812e0d7c1b688ef012e02dc033834d172a0e7c05f80110a9215f42c188fd002643e487a8125002a238c3f088e0802b1c341cb87628023019c1a980b71b7a049403281a500ce2e5405f834d073e025c1b6835f02da1c2c00a90f9029a084400888e3118a2382008c6fb00d2019c032805b072e46a41a188a706820ee483887fd03aa073c3aa83cd00f603b40fd84b305c203a48cb838f1c52004471640158e4a019405b81a500ce2e5405f809706ce1bec0098919002a08943ce8d6707d2101c6fa8916817f01a42b88b6c812f025c062897101ba036c065806700ca242c18b835b060a24c41a68bf312ce149405f40c5816e025c06c80c5072e43e447340c5812e0314321896681b324741b1890a818b025c062864712c5031637e90b1012e242c1b1905f123902de04b80b706de0dac48540b7812e236c1b688c0802b01940d282250029025e0338097016d030619f8fc0817f1a1406040b78c8a) (q (ReplayFast.packedGroup 6 0x1c142808567080e1bcc47c44d183361ca4268847f14d227742a88dcc89a314043938567080e13445b588f89473191c0cd855d14c628dc0cd85c10f9211fc39486fb114e41c4532836d06ce28e45594a63833617043e486fb080e1e744ee86f71d86045c3ea4a3994c60f043eb455d8aba1702476c36d11d917060cd85c1147211fc53a8a69a0ba2244838870f8e1e356251cc5c10336290437d8a39146e191c1a08d590e5613c251cc3671471109e21383ae9473066c2e0804514d228e42ef83bb16a929a60cd8a410b82191c534872b14d71bec1a084f1916613c2534cd591ad21d543ed8d9a948b1bec1a088931b8e41724aeca7514d9240e64384a114d51d561c98a448e1f35a451b85f90bbd12261b38045091226e223fc7110e1e11fa278c72914ca1e641cf84f10eaa0da46f145c183361ca448184b8837317040dc81c0920725742fd8e090cda29040cd8a69088e29c426489031a5a017c0cf4a7192ba29c453cc36d08ed25760cd87290972382421a85fb0cda066c53c895d212d29e65388a7593f215344ee4a719c120fa40cd8a6d93f2368c4ee46f38dee1bcc1224a69889609e2531c6831161298628085670e4e314252dc6fb0e1a22a252cc28311c52956225844703491e2e22b878a949311440d24a4183362142184c283061128ce12381ce8fff2bb456587ff15e128c627484f292d70fb44b541b38aa606ca4b5c4571dad23ee62c808f16c5235e2a68d5891ab262c6ad898c81bb1cd406e44b5896a07046c188fa919f04f4384825900f6089c3ef86be9197235446788cb0236235a4a7c36d1321250e4b589431c2a253a47dc6b908a91dde3bb90dc91ef243447d88f70a9a219a517c63f0175148e316852284e719c41394a2d81920c5c698408189ae020200fc2df003e0b4a515c55513322bfc2a98b089453265c2678988944f04e40a480308c1742b430546e3988230e42a58c3e841f358c0a9820f08120fec3718030943f2a5c5478a9110462a4a50dc501107528661ad8c2c940b0e2c1cb8a1a877f2bbc5868ae116262bec1f683be940701b40cd43838706197c01785da93f70fb46fa49f793ee26322edc19b04b2176a2aec4071c1115562aa855d0aa226322aacaf50aaa263a4fbc54d131527d677b81ee93e3322c1f68c6893b70e5c53749d5990231e464549d1a2aa45f40f449499292284a28fc6fd0a3d26ce6588c950a96330a4d8c3970716298a4cec5f30d1525e60df838903ba3bd2231d05d112620c442f859b100a32b463684631925259e3b186d70e1e245c50146518df60d0c3b183b907b21b643878966846708cc14d45eb8116194401844f389e617aa310c52f0c421fea3f2c52f07821f924b8c5f308b311641c2889912e241724bac76312e31c3c388836f13e118a62f9862892cf11b45348c371aa63212134c6ad099609a24acca8512b21e0c66349638cea139432cc4010cb125762dc89028d170fb47139144831f2ecc1c4417f814a0fe46c4417b82fe063c0bd8e2a82ff38d40bf8ee48327203c0c9868a92b30e5c542494194221a0c509433d872a25020c2c709067905ce0b9818502f23ad20b9cebb02e63b92115cd3f045617ba4a9c5691245197e0aa8732832306440c08ee481b3182406c450b82aa142a06cc65f03dd02ae05580d8818307c41e580c092973b9419f8f7c830f388c0c349498d0a2832055c0ab019a2d9a4a3c38b13a125061c58b48927f181c3284931819e0344352465f8d3e022c32f80d511e524be11481a4925b0e541cb8a348f871cc46d0476787c20a422bfc80f0a9a11ea168ccd905a10aae48782ab12790a5e2bf82970e8a434a368c49f0ece1b443e14929942628342978a08923b138c33790a08e67059c39947398be6245a32ad01f1fc2195481441938da21ce20bec1931e2e05f472c41938302064c7154919923206340bc8e2a92333b940be8e34922f1bf44a5491180821152485c7e70ea5242649b82da91e7181c0f790b50d49194623586509157283464a85591985219e4798901120e08e447b4611833609642df41598e821cfc39a800318b60562139c61104e500e601c88aa8e471c8c13d86388cd3219c58d42738e6a180433482730061240e625829091fb1cd430089d691f308d43a4827891df093c66248eb80e62372473c5b313ed238e748829a919b07bc8498e910c0e42d20f7c29b03de021c045403985320a7401c48ab91560a94466480b90160a6414e8e529017391c1528fc48abf157c19f833b1e2d157e4058fca85d718942af42e385c60bac1748fe291c327a45028c5513b5188e1c8862282b312740e6401d805a00740ac42a985520ae246fc2a505460a747d848db90e6377201cc0391cae195472648cd9f7e2a6c7e148ab9a463912433c45f15c91ef607191c686ab223c3de83548ccb167c3af8a4309d2199469f918c8a77167412581610ebe13bc3b280c31a7e14ea134c85f04d22fc47cb87708f4f0d7c3d3836d158920ae341868918551e9e1af88ab1056214443386fb20c21e5c3d3834110fe22cc38686830fae231e1e086ae9183138c7e348ab8c8e219a438c14d1a89219e39489d310a2219c6e78c5690d306b45a6486790a2219c49a41b186be06c2433c729072e43e449c483786da2eb2415c93521f22142414c14d165d209e04180c901aa0c5c169482590be) (ReplayFast.packedGroup 6 0x248c8c085ab088e114c226862d0df200043a0849286ab066c12c825f0a121c2413982490856183438680110a92166c470837106a9142621587250ac6126e280854283eb07d40cd814a83eb008430687290c9a1c940a5870904be096487a81f509a61624284813d06a60a1c31a862d000e05c437c84f70d36169c0fd88cf0cfa110c24d469b8e52134c2c48171024a1c24392860d07ba1154265872909a61df444d8423112620c4236876b13420dc46bd89e28a131c243928ddd2302047c316800702e21be20fac14b004209246c5871b06da15541cb883e829734f4010c60d0e5219340a58c3b085615c43d68b6d004214242838597172a0834142869b101e19f440c82d903ea01d42028454901f066c08d469b9c7242d42e1414b8296066c306872902961a6c207867d101e02941b4872913ba37344fc8711103a4172407c3690e5227746e689f90e22417444988311ab635642d88d090eaa0cb46d388ef0089103e33e864d0afa168c200910309360b0c207469b82961834394864d084e43e408d85cf828e205c2d28d3908120b0c2e7430b873e2cfa0c9c03705221a6c591414b8c1a1ca432681930e4a052c18590f5024a43e41248d6f14f220fc23dc80f118a11ea185ca790cfa1ca4124860d016a27746e689f90e2213e482e88b1014a0c2a458c83f146e37a46b5414b8c1a1ca43268193165e05340a5886b84da20de14291808327092441b811b21f243d453c8d6f0c1a064c41f411b8e5208246e6811b13f120de86a8729049218342ba89dd1b9a086c532860108e109a634182688ab721ac459855a8c071a143018815878e1ede1dd86af218636022e7c1670b9d1ece04683051b511dae5748af115ce22c456c45e9888e433a23bc6ed0ed50da623b83690bd113063388291053613045914575805e1eda2aec38d068114b61af88510fea24d438685750f6614b42ae881520c61d8a2aec729106e0db44e48a0f10c114b62ba87a70cde1c3437e87b30aba41841a088b306da14b433f868519462b0a2aec57510a21e9c2cf87090d310cd62ae8a7e864f1bf462b8327066922960d688a48ff70a643fd48ef822e19fc34280370bbd21b6200853a901b19fc41045758aea21b234ec0370d3a44922bac80d10a2109c12485750e1a24d43b190b320c60fa41f68a1b036122c62d88d40911f19c41eb81bc901b2034436c35f169520364288427049224d42ba883f216615241f483ed036216740a6824a8aeb1ca4406453b8aea14ea411c917216617cc1f68aec8feb1f4487a47dd900a21b442e47d5872e0e4c51f479586de253a213c19b06ce03346dd819b084e0e4c1cb8db8891316cc24447858e22208a3bac7750971109e0cd84268f070dbc1b68988884f109c4ff46038d0a296c1e088b08abb0c9c48b44278336109c2ae8d590c0615444ee46038e5237322aec36d06ce15742138a410ae2356430185011bfe30ec11a874105051dd661d82828e370dbc87244278336109a299c3ed08dd109e2138a410a661ca437d84b90e3630ec3ea89dc8e370db41b387291ab2152421380cd0df62abc6fa83e90a761932213ca410a661ca46ac84b911da29d43cc839f235210642d58229084e425a299c36d06ce14cc52087290df60d0445984b913b2285c47a85ab0f0e188c4ee45338df635641a0854911660d9c1b689d914ea27e447a89fb0b5614cc55740198f2a0e240de801922011b9e30087dc8c4f0e9449246058d0a1c6a2fcc5f3088a113c7248804846719ac06f82328b770c04477455b9bda14a431344df930626e43c2899a878b35641e291a88587181416140978a06025a26ec3970f0504a62a78128816f013c05b44d18722427a104c9ff16b90406080820889930c6c18e8ab6891313f442444719d5a431415743a395f623145774355960a2b8408d8aee85071c1c280872704890a061288b30843f16ac84c41b9862e048e1de8d18819b18fc0cd87290972033421e84d0819b066c39484b9024603342688a410a92066c382872913f229d42ab87271b9a1bcc1128279034a11443b94123819a290432381230cf63b0c184892a8247066c0668e0906aa1c343be85f90ec5033609180cd0cf629040cd86470612095453a412394820334323867b07d2066c184825514d903361f4819b037203342dd87290dcd03360cd81b9019a087c2c886470e56066c5208a6b14e9033610f81b909a229040cd80cd024613742ad8729135e0a0426e855b0df61222091c84f0a9216840cd82250246073c26f828314e9087e0cd821f06ab16446ac421f833606e41f4821f0efa17e4238421f94821344066884f0b42102c0cd83e9044a160c09181cf09be0a0c23f83550746049410f42838b06089412a81a50b720a0c03b8c3483730fa40cd87290372164426486e793f21dd46e644c989a2066c394844b088e12e411281a488e3291426e41b98bf619b41f48a4103361ca42388647086a111c4fc8dcd0372155c536447189a219b41f48a4103361c145a9840b0992257210fd05d112620c423886e70ec506e65b6853f0372165a066c5a1019a087c0da888f03d1137e22189a486130c2426f4123836e04dc83a81228bf3224483887f50bf2120a264c5fb0e6a1c1426489090bf63824209866d14b228ca2e0c67f19051346268855d833634f2268c5c1148228e42ae84d094c7))))) (q (q (q (ReplayFast.packedGroup 6 0xb242408adb0a9a2b621d0c83f0fea10ea1b8c42704921834368883e86ab02ac39489dd04121e144fc40aba1aa02ac000860d03da04d421342fd9bc601120f6c59d044a051c0f6841a81574354000860d026a00043948427028e169440b83a11b9a277420482fd0a0a1c442a880ab20ba06f44488035182909ce39a86e6840f208c56f41c586ce0db455740fb972a420207cc419117a0c8c02f847306120b5c1a68205038900963c38bff0986159c5308d2f040e0d3400381a480430e8437b84c080231cd47284001804a1ca4000860d01f203ec32180f9004a066c12c870904be18343948001004203ec1398727049243d4092842b0ad2004404380c91a1e209c886834f000619f431689d707ba2d5c22a84f70996250c3fb88d906e2241a008c5690856066c12c870904be004207dc7270336096432686770ebe13bc1aa835281f303ec39281f50c8603e20facd0f06a103e607d80250336096412f90f50042000439980f90f0602cc0bf85be81671c943848ddd023e46041a882870c6218b437c87370166426c18b40f9800200940cd825904be1ccc07d872500421c3412490f503ea16fc1a98631074603e430a883506de0db42fa8683091226321d1c7350ce21f7c36641f58e4a04943848ddd023e46041a882870c5a0e7c37c87370e7a1d0423d917d078903ee01280210336096412490f50e520004306864d0cee1d7c0fa84ef0cbe0d5407d85a108ee0d4a1aac9e5112e1b3a07dc71b072e1ca44ba89170be61242012cd3d004300043068021004a066c45e87991a1e0a22012c02100021834476802500a715b413e842b0dd6165c5ca8e410f5a083414285b90022039403a892e804b1ca401287270c9a22f43af84ef1aca109c021841920fa08a41f584af01c9008602986430042066c12c80fb01aa343c145834c81f7000401080530b06066c87c90f5035603ec1aa83f90cc90d563868677049204e40a681250e1210141d18355081e15fc62b440f8b0613bc3b783870f86319a202c70d08c50e8e1cf84ef0ebe09240a6812506aa244c42e90710a821d5c33f85ab0d9e1b7c5f58bfa86ab0db41d140fb89de1d7c33b819b04b243d409c814921f21fd4045896d09660d34277875f12362d942e640538042066c12490f5029a0494394860d00a6035451688270cfa0db447b40538002183439485830c9a008487a81ab084a014c33e859f09c60fe422a849309ae42443ef405380421834394864d033643d40d58249029a049487c8053012a0e7c202870d06aa166c07d88c518bd10163848404812b025432644058e560d542a6840518c214f462f440587da117485988650afe0f6485584f70a650d56134853d0d8a315a134c36d15dd014e39a86710fbe460431886cc804327740108a7500a6190c4ee802114ea014c4fc871100021ca407d82090cfa167c1aa840501e21ca482e88990ef627e407d82091126299413487551ab110163928351073e442c33f803686ab0004306872913ba1c4401089f914ea03ec104821b10d6014a10dc0a3080a3622029c9f90e220004394860d0c9a19dc3af84ef1aca160c3be80fb112208248388a430b562184684839f0cfe1b3c1a686e90e1d008647680010c1a0084321872900a6173c207842680a716742bc85750ba220dc26c40298836112c40b40218002167438387290c1a1934029876f0a7621b42138a3707d2092485940018002190c010906f005103e62cd80fb0c7500a600086430042066c1248029000203e412c90f500aa086c2728355077f04f40fd43558e52134c3be889310621624116835510c20e7c1a6828b05de268a1aac1250cc6268210dc72909a61df444890711126217c386878301f6118c22c8805111e31ec6428e5d186d07d60cd825901a6035442783b5069a0d44319828a81f300043218021005218340a58d8b0e36066c12480f882970db42aa40f9872e259a014c021033600040148643117900a601090f50272053487c819b0492015409280010cee00a442788bf08f61aec62b81ef129a23144ad40298002190c01081ab21ea053487c819b04920494386802914f241742cd88931122226c41890710846198c23a867f19e6240c63e4029804243d40a6870d0272066c1248055000219dc3068a790b3600a40f7836d077d00a6010870d21ea053453c905d112241c40cd825913ca0d3433f839f0a81008639484b900020084012811b0c86009445e87291b9a27e42ab870d01e215c420c8211064621542d587ad0f3211048be87d10345009661d82830e823552010c0010c861ca4010811b08f20da400086a9067227746e689f908fe13e482e88931122226c4188839084620042d88d090baa174c29a88f1001a03e46f984d48043000447686430e5215f401091030de20d444ee8dcd08fe0e7c2a8905d1baa2242010c0250042109a012c57d028e205c22581a280430004010857d1c7100863068575016a0924394826d004227746e6821b14c900861568f5b0d2e0aba000c7290c1a193401081f50856052c384819b21ea092412f8259024a09cc2848001004a021c6ee80290d7e110c4ab40298192443406b80291196105427a837108aa152443340018c1a1ca4326802103ea052c0cd825f04b21424384842b06aa00042f48010800319f40cd825904be43d413f870908561c946ee801d1b96) (q (ReplayFast.packedGroup 6 0x11d45598aa7155e1064141840f068111d639080f70b0e434c39e86450c961bf423a828315e20c7c57644758c8a192c37e847508f6094c2d8839323560e7c1d281bd15a111ee07b864b0c8a11d4046839308f60ffc578447b87261c64322864b0dfa16c41ff847b15aa11fc14bc2971d26008223fc37b109511ee1c98b7288eb1bf457c831f15f90a5e3908de90b0e434c3a186450c960e246cf81bb11c60b1c14b446386c62f3a21fc363178503de07b808d0e42066c12c864508990a061b589e713d21a2462b83bb0fb903de32589bd087e03dc10c86450501091616c83bb1059086638986850bf22204357829f0ff503de3228245087e2a9c23189830ab2086432589bd01ee1c4c3428cde887f0d8c32589bd06ca191407b43658dfa0c7e1c9834a848b0234390824521ea176c017857b07f6434c3a2850a848b1c8432589bd0c8a09141b182810e261a1431085f9053e2e72140c36b137109162bd872121a6191439e864b0e060a04280824485ab0c7c16a4281937a118c37e840f06820d94459843f05022aa221fc5531c22264a207c39315522abc1e383bb0b6241ca1b2c40f08e90a061b2898c84a71c4c38a8af8840f0e2c1c98aa281ef264c1b28aae811b1c84103858721a61d0c322864b0c1a0a0421f8253011a2e0443f8c570dfa0cdc48b85f308f60d8c02280f717cd11ee58980f71629116e5818af906e22bb2140c721040e192c322860d050210fe7ed835285030a0421f8da90c42120a21fcb8110fe22cc21f836316621064596443f953a0b0c54c42818dfa0a0421f868508320d043d987b6811b02346d48d130905094e37e824f0502094c22d443f9d622cb207bc0f7087d0a0623d8281153911ee12782531565081e103847f0c8a1c8423d860d08b310e422c81bf09030d4c3bc83508873066c87a814f087111ee32286fd090211ec1b58363072a42c426f4481811a12041b28739155d120639c899288ff1c84306864b0c8a11fc87a819b02aa10e223fc9bd08fe11ec1b583631a2626e223fc47f06ca1884557447f8c42264a23dc36b06c6266a23ac2d91319118e231836b06c626d2231c98f06ca2aaa103c64b0492066c10389bd06ca0dac124819b15121bf4322845b955e1a1404844599fa211361a88a3b06a502c622680b088a726241f6898a8163237c0588e3a889b0a7c14a82a31c85081e103898104a2266a223c6890fb61f72221c6710886306483f44438fda0ee40ea80890a2d10ae51a8b490c462dba213c6d70bea37243ab441b88d236da20cc87f11660b0a207c341116621fc161836505b22f2a0f2c1e50a65102637e89fa880b1c542d9884a87ff1bf427f43f990be156a1f5c6fd1bea2fa41eec6fd216614dc197844521a2116a1e8c399065a2e145bc8b6f17161a1440f43cd8dfa27ec5db43c58d0a23221d0c85311661ee21b8c54b05b10cd62f98334865313e4194806686971c4c3428337110622a2161c68505850b6638a85b10d8e3832161c8c71b0109a6627895884c32f6c5e88e5d1751090e1508bd0845337d45f440258cb642ca000c025002e009c000860d04d6066c476420784a6414208dc42b0e4503f61298a8308c2010a055c34b0085025e129804280f709f416c82851729010e37e868e804b0094021807b012e0004306836f06da0984055858f0e4e1c242808be512420f440a083e901ba3dec4ca40ab80020dbc1b68261131a02ac46b898a81570dbc00082610c1a16740558549033609242e880bb06a61bc411a83e9216502ae000836f04c2356203dc025008600043068d8b033643d4124847d00aa01ec05d82430e1a000437e836f06da262c4c0839501561c9c1a7839f115242cc62b867f07da2654410878281570d4c4c687250a9a25c44c94097804a010c04b80fd0e361c3400086fd06de0db413080ab130228841a183b921ea049430781d5011e1e0a07ec02500861c340008d8b01570dbc1b689811316199c4c74097804a00040a5877d1126226c21180970e361bf466583a0812f0094021814b0efa224c4188d8b21ea049403bc36f06da2352021cd3d004b025c000860d1ff6000404b802501fa010c08b856d0156167c4fc86fd023619d42748a43079a13ec2d58229210e115c24c4043815603f404b856d044a12dc0d284e300ee0fac02180e4823703f404b836706da2acc3018053038903f63948dcd0002025c01289f90aae081a055c60d0002025c01287270e5204d4104811b13f2109c2b6822507da12dc0d281a10a8a03f40248125026e1c344128d6500a60fac03b84f10d4a039404581c11b7e41e464640258c1e42bc4458025084d025e055809705860dc487c80010dfa0db42e283c50a920cdc0cd824918ae42cc1f4866509c209a42a68a9307ba2bea134c36d0dfa2a4413483dd812219bc07bc67f01ed0f16000809721f20db42e28d5886e31c3487c8a7906e10e861b68a93152a128450a437180020d561b685c50ec50b0e04b88290155025e04b8a750002081e1b6808d1ab1025e0558001040e0b0c2be8b2f12c6100404b91f70666190c1aa42c38e52183432680ab0afa0ffc000860d026a0b0a1aac0d109ce2442103ce9301570004055835521f2109c12483710742202448b85f30c860db41034371884e092438686fd0c1a0dc44048b8110fe0cdc859807106da287c270830320ce) (ReplayFast.packedGroup 6 0x945d48a470156050c5e242c99976190c1f54143874a16bc45281ad109902ae39a8001011a3734012877517520e9471086fd01550096007808d1b9a005423a80250286299416482d720e2210c84589fd0e4e09543cc8de905ea0e7c2d787570db22dec22b845f04120b844ab42d78dfa2174489832b114d0b260468a6500020e4c16489fd215e241421f8c570412092407842c9800202341c98dcd0dfa1c541b18ad7074a44420a1c025011a003c00a81430d2a0e240de81a9073e0a844fe8255054f292c3bc802f0c1203c42384143804a0234007801508ea00041c98143215e079c104843f1209079e05285a70f32426c4e882f5125608ca0a1c08d1b9a005400086fd13fa1c541b18ad703ce0c744598b51162e17cc27e888c804b023400a800f0cee373400086fd1c423744012814314ca315c1a38249065e10a426e8df7042e06a4044838705ae0e7c17d8bde828700040468dd10cee1a5451e814302c7292c0158d6a828706f41cf89fd243201ee0e888ba804b02346e680011ba2388400a800f0cee1bf40128a6518ae0d1c124832f08520c846fb40258002023400a800f004a388433b8142804b37346e88e210dfa09441978ad7042e0e9422182fb0a41003e04680150002009455a8b33049e370c03d800f0012245c2f98b5117d1003e12782ff17520e9400780450cd62e0448b88b3124902ae6cc8bd0804b00540468dcd015600043d08dc302c60024335808d1702245c45985f10dba00944fe83d70f31009637e8343082e00946444163811a000481f816322c229920f3ce5d15ad058e04680150002370c3358001011a1e840a1cb81122e22cc1c640ab800202343d08dc3002a11d462b8a650cd637345c088b318ae299437e8343122e0a9c20b85f10dae1b740558753004b19fc01281c080f72f6c37e8a471a4e315c1a18917008a105c36e85f317d22ec4012c45716f5005623a808d00020b2400a8bef17b6058c0128bc50002023455a84750dfa08641228be917a201ec2b8814300ea068a012c377011a00045ed8bef215e079c5e88001011a2fbc5ed86bd0d66221c2118025079216b42eb40258002023401243778002023435e8bef17b61bf45d4838b06ee1efc23184cf049203c45db437787161af45f78bdb0dfa1efc0f3c4cf1d262eda0b1c001011a005435e8bdb0592291c71081e717520ddc5e28217011a000437e824514ee2f443fe81630f310dde04680011c4200960128bee83cf0234000801517b6291c10b86bd0dfa0e942904015859211d422d801507260d8c0f3808d00022bcc04680011c36373437e876106ca09141ee8b1713fa0fb4104908d04f9079e1c9808d0002386c012c6fd0c1a0dda00ac08d1b9a116c1648001004a386c0f3836307262e044298af3008642cc00a850f07d20fb410882091cce17621c6c3630c4e2b5a0f3c3930492094457983dd01e20fb410440258592116c23a808d00020e4c6e68025215e27f40a385a51c361bf41248343082e16b48b881a903ce084407890db099e082200ac6fd15e62b5c1c6855d068e0f7443f843107d20fb4572801507e21cba22dc08d0002120c22d8dcd1ba2388437e82a7065e1a1c26e445b811a00046e88e2108b5120e0468dcd0002386c71082c90dfa183424183778e6e37343b085610682082443f8e7b1de2304433f82fb14ca3d6c33883768157159c0554483811a000471086fd068222cc1b18475011a000456b83651cba2c5c61d89fc88b71bf41a18417066e0e1424182511a76010c36e812d1916116c61c448396122bcc4528ad688ff29ec5398a850ea619c42e0906488f7134462042c9811a000423d8bef156a2ccc180824f059101c612786fd17020cdc8598071012511ee04680010f421ddc70d82c9800202346e18dcd0dfa315c5c089170f7e299443f85f1099e1abc4068208854f010c4828363025a2892049c87f0fa60c0468186b305921634049878d1cc20a9a1cdcd27073511d604684b888cb190c5f444638dfa42cc3df83e91cce32ea22dc5af09a102ae05590b283eb115c843408d811a1c840fa408d8e42072c046445988b2113412c819a881f166475e8464866b0c2412085d104d90a5e240819a811b0234390819b0c8a120207bc7e107861462046c64b0c8a023407b8bd506c62c0a07bc0f7155608645ec40f786c60d94583408d8e42023407b85870c9619148698743052e0cd437e840f048a116c5e5440f8e42023407b85870c9619148698743081e0a5a21fc3ed07b90cd619a8219087e116e45e830904a910fe37e8463048b152c122440f86c60cd628686fd066a2abc58a839306820f7422d887f07d20fb407c88bd002a2b7a19ac6fd066a2acc20c8685102a0d0219ac50d072610241b28ae3066a2bf407c88bd01e10cd61c9871309f20cd214bc72101ee161c869873d0c8a192c04686fd081e0d8c21f8bbf17ce0a0c1828bcb0b621c5414b85df07763a4c3ac802105f90a5e322864b109646ac17e83a5052e2e9221fc40f0c9611d410c843e88eb1c8407b864b0b0e434c207808d06c61cf4322828308ea16c410c8bce88eb17cc390858721a61d143a186450c960a4c23a86450c961d543408ba11d260a5c27b8bb5008a0bf442444758e2617cc37e89171bea46ac12483e9073e0c2459f8234881f1c8407b858721a61cf4322864b0dfa))) (q (ReplayFast.packedGroup 6 0x430680250ce2066c124825f04b2113437784b3016628043ec801d0fea0d3402b839f213608cc88680a9076a038415781c10cfe02e402286b9096a01a42a48c5513d902e63ee8b168167003c0cd82590ce212cc124808d000218340448029069a0e7c1b5892880c32ce446640258012003c046860d004a163a014c7e5162d0096384859d003f1a64326401595fe04a45794009803e190c007906f0012190c00f4009801e066c87a8125011a000400490f9029a1f4412480288013003c004819b04b2097c12490f5024a007c0468001089a1bb4377801509a6018405980b9008a00940628c55050103164b083890d76077428b4025804a0dac4a340b98e12169c2bb83be8167003c87a81250336097c12483e3071200040468029936200a200ac00f0012066c04680011b160054021836b072e25fa021c39714490056021824901662c245128aff18ae005458d40439362010c059c249018901161b589de8043011454f4009801e18340048ffb003e190c046800f001243e4000807121aa092449690f5024a00a2004c01f011a003c000860d00421c9c0598d8b033643d41248125029e02ec1a7839f01722d44004833d1702245c45984268173092405c8045072a009205cca9f072a02aa059c01f0042023400780010c1a01c4059858f049224b447e8c570171032e1b58a108167003c30680b30b1d031648b85f306d62832059c249011a00044968c57122e17c42f98bfd0e6a333a055c739162d009648b86dd0be60092010c08d001e1c24000860d0042362c0cd90f50872092409286ef0e4a02ac0048389147a19ac14d81df03ba075c35b8b4481570cf4014406196122bcc07b8afe80430004046800f125a18340cd90f50492015405d8b8110a61ce4010404586d626aa021ca211612094c5158aff02622b5a00fc00f011a00043068043008a02cc0cd90f500aa0224055870921ea04f40cd80550e4e184428380dd079e149c19c8eb70c3a1b2421690ab0e7e1d0400f811302d6107c409862b00c204341438631018a04cc1658317021e27440688158818b062417d86ab168e002c7f9816e8157183405d825481132c741b58a12808b3fec0d5819b0a0e09f445e4043801e0234000860d008643e46c590f50b12134c09280c5008a184432691810b7a225431883a320b6250434180aa808b10e4392864c808702340078001011243d40cd824904be014c0598139029a09ec3e88079112a1bf44d8804518ae2e0445389171166210c36b847f0086229423d40b380a6003c04490f5011a1c24000918101961cdc0e385db0165032e4d8819b04b2092487a81250dfa02cc31883f70746315c13440c59992326c07b8cb681732844055c36b16350226038808900a5025e87a800e81131c9430683b3001d01c60cd800e80a7023475b404598821b8c16c8c3e808729bc4ea8c3880531bf448b85370dba17cc8688c95136611b2012c8ab0efe3252010c3530e4a28346618a81036632c2007c08d0002247c0074019815e069a007c00f08ea0234000833900322ad40108d6517de08645f4872500a62f4438a8025008608240148bc5197601141c583bb175237a40388a6510823302038c03707e60de2022c6fd2166098419b8249008a1dec4514025956a35945f78219038605b45998dc300e1008604680010032003c710802108ea00945e282c90b06190c5f487130be6290c2d586fd06c246ac1f4839f0f321992012c6fd0a760fa43218228804302340008e210032291c55a800f08ea1bf45f7821917d2014c5e884fd217e188c2d9839f175238040654019811a0004007801908ea00940108905008608241c9843e8087160c2d082250cfa029439784e3043605fc6c490a703d204dc4d2803108ce11a410586090f462d642e340219aca386c1128e93215e215c104802113fa06a453285b3063100960468001001e11d46b285830c1a04d46e187a1207e0c443bb8fb7004a241404b850f1505009674981ec803311d40078025000202346e88e210032241421f82090b3e19f40218e1b0c36084409686fd07ba0d1c1f484290155010e271812d011a000437e83dd00860d1c1f4825108522784044836503aa2c5c10883c300a617b44fe85ab1b2d0066012800f0b3a11d42c18001011a388437e80b9111627f429b88a70e2a11141938a650032010c23090b28033023400086fd1ba2092412880190c462b5a05cc59d0b061004307910309c601344fe84f708ae1232012c001011a003c23a8583207e374471080250b3a03f2055c1d501120312012c905025a025a00ac67103a1003e0468025001e373400a8475000202ac0b181e70e4e42bc12a87991bd22f1417a824314ca02e410485af031502e61708957024e12fc05c42438f32095434a82a683cf0e240de81a9073e090a0b1c0ab011a0094007847500022ea41c58163215e079c532826198ae3dec12480f11975079e0468001004a02ac23a8163215e2f145d4838b001e00540f383cd08c9058e000808d004a2ea41c58261170222ca055c08d0002009455a8015001e373437e8a471c42085c05582d70f320e7c0b18a6518ae0d0414f8b7082c71c9c6f4869502c50b5e6e686fd134e2f420e8c1bd03a20e7c45d9218815702346e68001004a291c10b8e21156a1bf45d483a50156299462b829f0a4102ae000808d1b9a) (q (ReplayFast.packedGroup 6 0x95c203924f02c20c2c85f401f8052003c2c18019013a00046d584e31006007c31f89a514ea07142d58d7c80330064012800f00f215ac6e184b91aca15b45ad8225215e1ddc6ce81a50342295c482804909f6049409b821d06860f6423783e904f2393c3b940798032009400780291712370c503807903da295c482863f1712359427c85b3080a421c33f878b19a501e60078029171200640128a071b8601e452b890509f2138c2898ab10b5607d203cc5a1028e103463540298156003a00cc0250c7e009432380250e0a003c05580b30e4e1bcc04a856d1712448403c83110eee36740148209015a006404781a503423474024887302bd02ce007802501562e2405d8647224201e408b83110eee367406184cb10060824081808f0165030e03c877706221f9c89081171006082404785830bda00642d58e851a361b1a05dc025001e02ac5c4864706221ddc6ce8803015b01e41089121022e02b4104808f1a360d041a18cc507720754197841917d102ae15f84b8812f2e2c5438cc518e900960078001136e2e245f1400f801e009425c80011b5602e404b8dcd13ba1544388905d1ab20e6405540b98ae200a45ad80cc801f00940008be30c8e009400784b900022f8c05c8a57005208246e18dcd0eee0c546ce40b98e4e30ec04a4029880618fc33c87050e4e15c43798b5b04f1003e012800117c6191c01280b900022f8c19c863f120a295c25c816d1b863734014800f048a2f4205cc02500f23674188877700022f8c6e18dcd097210f42be801f2242082400c808f099e02ce68d87be803347dc0568018808b229c838890b0cfe2374669401f8afa101c3cd8b2f249e03ea007c7e7008a0d0c45383df20e2003c6688c9b196e41b419485b11912187c637400f866e1dec00f8b6f001e32c200fc4ff170a32544d9824d09f2019c096801e80532c7457f8b1700522ad2055c59103a6363a054c4ff068241b41d0409d86ce361204bc36d13d50256531856716b500360ba800c812701448b6408d996230fc43d8cb481030d0443f90270cfe1a0c46e8cc680f340fc599404587320f445b1402580020114012864900c7192c03c40458002192415940258c92000401280090002185c02283630c8a0d0420c8bdc808b00040404025804a018c39e8001010201141b1864505062f7402086851c22430c8134081955a1c0418f8645161501e66da8be080e31a1402bc89f204d00e62d8803880a735cc5de4045a2f22caa020cbc906c62bda01cc5d30fc637b2014c70109fd00963248001136d007e1a08347106610bc04940178e022ab2007c30107dd002637f8701177900063068001011a003c0048027002e213c49e819b049209ac00f8d2b12de0e2c62b401f801e00240138001011a066c124884f127a03541458d0f0716348449b8c5712dd0026007860d0012007c012819b051222f2012c0250c8602340078009003e009487c90f50fa218340cd858323020a1c0038421076a0252012c00f003e43e4004808d000201c4124802921ea04940a6804100a601e40228025007217d44ed89b10d16111c63840458cee1d7c2cf84770901010687a814d0356092487c893f0fa226c401c402980e2003c00f90f900120234384860d08fa025c0a4814d008a193401480cf01be038c199804100ae167c20a85c70b0613bc04040578c1a027420a8056813b1d7c2748a310cea119a014c60d0c9a1d7c01486a7098a131c25d84f30b3e10542c18081905e1b7a014c60d0c9a02042cf8a010052487a040c75f0c1a10542c184ef00ae1d243678123061d015e27785830ebe015c32985e480af160c06140458c1a3bdc23e87351d6e19ac50082ad19f627d201cd0b3122e17cc41e4029a196186a012cc99199e2674639401f8012003c384860d003e1c94012802921ea08fc01c86110a0e1b2421690ab091e0114143834f05f218e2022c73d0b4230f40fb4039a1ea053c0cd80bb230100a6012801f0012003c01490f50336097c12c827f12a5009600f87250012003c04680010c1a009401c8d8b033643d409e814f0872092412c8125006201e402b80cb02fe0114034405793322bfc58d8af30a9e08e40bf8ae48073007c392800f011a0004014918103360a1c003805706a200e439b809d22fa2d94063818302f2239a01cc00f0e4a43d40cd825f0072460202bc00f0052066c12f801f23020a1439980088053003c30680290b1d01160f28044802b266400a8a2480731c242914029803e003c30690f5033646040aa80ba804b007c392800f0e12183439a86010df200940cd90f50872233c3388192804b007c39a800f0e121c943008353050a002401288db21e9009638487350c021be40b3850502aa06142e5401f803e41bc007401f801202340078709000218340128d8b0336116412486ed003e00a43508a010042015c0658045007201a61b589ec80af2c6c5798ae500730e54317401f8c1a003c01280090b420234384801e804b002404b8025011a000400781250e121bf401c819b0492096422686ed005219dc50087d900f2015c0658045122638541c289db066d015e02180aa80530224669802907ca032a01cc08d0002003c384860d125a19343af819b0b1e092402a859d010202ec1a986ed08ee280405580cb0d861ad43b2853b0f1200e2012c735012e0024007808d0e12) (ReplayFast.packedGroup 6 0x19e6a581ad1ad9018e1278ac880070ec4001400b8e0a002a029c3f51e1a14a47824045817e0e22020c17b02ed00e61668310806b063c2f38beb071100a689282f10379009611880df003d008e3ae812a80431bf437f8aea803f042c18b401582ce08f2005c67920f500060058001002a008431f801e8043191400a401f92020db44b2401d855625ba00ac00b01ae035406980c9186a343c1a6400f8b4a355a005c00f0016007400a86f50e6e43d4010863f003d00863cc8255050e0a145b28a27085a1ec200ac01d0c7e002c0078709003a1b2400a801f803e0076005906f001d00560d58ffa8017002c32180148017005431f80152302003c0108039029a049400e80410272005401181ab005e066c3928709050e001c01281b9084210940b484550c620f6c0054025829a04942c180408047003c0108039029a049487c80150e4a000424f801d0ea200a4011834f073e0db485f8caa80473f6c007401f8002191400f40218002007c00ec645002b0074007801521f2362c010836d06de27da010c19b21f243d4240870b024a362c033401d801e005487c80230c8e003c00a90f90336120439080230f2e00846c58395011202a4034836b0dfe25240484015804a191c00780250f2e00e400a801d0e1a0d546b7880900f1007600780150e1a00943cb80530072099412e814d0e66052c1aa4015804a191c00780250f2e00d400a892d00a600e4132825d003a02a43cb8777062224b4022869f19a61f446ed8405011901163cb915d049235bc3bb807500c61bfc04b8ec1012100763bb8311125a1ccc02285bd112a375a00ac039001e009409280350f2e02b400a801d100629e43e880aa803b1c342018679024a1e5c00e864700ee2ac44f0833301a224c446e88ae80ef134c033d05d112620c403b4015815a009401c800f00a6099412e80350f2e005409c88030c8e0c443bb85eb0d3e334c2de88952025005620187970cf204943238311125a00843bb8089002a01a40338ab113c2138c25e82df113a1152033c6ff0b12134c116808100ce1f047c440ad804a19e4007805304ca097401a87330b461134323876108ed02ae21d865081532bcc58e8b170dfe0d2a03cc36d0e1a1bec3b1834109c221fc45982c309da1ffa03aca6f18b227bc5b188fb05fe331468f8b291a35018e5b186ff085500d63248025801e0004012803521ea0494014836d14fa32ac3e88da505ca3112029c19b001d0106000804106da32ac64880f71979010657b8b0101ee2baa01cd0f5001d00d600790d5004500a657b8b11118a2baa012c019001d008e0008019003f1e54588836b141100663908296801f0004007801f006a2e2401c87050b060094112863f003201040d2802900ea201a00cc01f006a2e240008039004a10f403c80b909f2003c38a88c11aca025452b8225015a02ac02980230031014e3428a750cba044468440418cf6359411285830c32112c18484ad1a6e073a012c035003e003c0008b89007218fc01280530cf6102c2018062804b007c01a8b89008202e4054802481571a141e2821f1095009600f80351712003c0008039004a01e427c80ab012a02b405980238412008c2d985f714c902ce52b8a370695009601480250f3902ae00f80351712000432380388153003c00f8035171201040008039081619ec031c61905a1010600f8035171202e400f80351712000401c8583001e1fa403c84f90c8e2ac422b85b3012a02b46f688b30fe6164a01ccdab17c500d6055801f803e010400780350c7e00e4029c029149500e62b886470c7e19ec30c843516da0c245ca401f803e18fc01a401f808200d400f8649087a191c6e680b9015a02a404a805300720e7c01a86490082007c21e8079015202e46e6800f137604ba029c00f006a014c33d806311fe0d32031c035001e007c3248dcd008210f43238095015202b405c8b470071014e01a86491b9a010400f843d0c8e025405480b2807308242678038808312e43248035803e003c00080411b560acc5f1864500c600d445e87130d0a03c43cc80bb073e133c1374041800201046d5864517c5010600f800f000236ac15989b7008200d45f180630d0a38442d888b3116e22e4418877b084639ec05d8e9300a6152c744880081772b741b18bae806b2c2c1b18bdc803f007c3238034817327745034035801e007c01a825b0052192420184b914aa11cc07f82ce806b007c31f803480f327e448240359496007c3248079006a02a66e683691b62281a01ac01f0c9202b404a868500f200d46848a571b9a281c71080a88167192405684030412133c32e8039140d01e603c801f0c9202546e6800f0afa1fa410484cf015a00d43f3881a815b07145334095813a3672005c00b044d01e625c8649003d00a633d85ff04b609e2012c6f704c6059a00fc001003e36ac3258be2803f003c000801f1b5626dc5f188ad0e8a35543a1864501f1007e0008dab003e00045f1401f8002010415987d5003e00241b88052803f1c8400089b70b0e434c3a287430c8a003c19a835280330e2c1c98ba8801f000400c8029001e02e46d5400f801e000400c86471b55003e00c89dd0e2200046d58029001e160c00f843d044a27e453a84f90f2604940d0401f8032007c014800f022e27740128a751ab1009608b80011b5603342c186fb0b3a)))) (q (q (ReplayFast.packedGroup 6 0x1c2486a8c13028630840338a0080b3000456489cd00b230cc10c888901a230c4300806321f2294a031c88918621bf406e8077181101760a28691137d016600089cd21f2294c1ce800100c6245c2f9864301a1013e000836b1575012e1bc8036807b00041b58ab880731bf4859834306c209241ec89ce804b1ca4046401b969e0332005c4eb0135001e0788982800b012c0058007000a283c6f38fcb007a3964027802502fa3fe400d8038809f012c0028a0f001600f472c80071f26063401c81450abe261201ec04b000a283c005800709ae3e4c2af8089130a051401cc00b000e012c0028a0f1f963c5c0d78f5d06263f82012c0f305ba1a4c78b803d1eb9006e0a281e3011a006c188802510ea0b340cd401b8d861f12002c00b000e006c025800b000e00e426b8107009244340a2804f1f963e4c78b829503e63ee48d28441089600147f08e9f2036405481482e300fe03ac175404f820e0db400388e5078619147bf80bd088200147cf86251f5d00e61b5804b0016001c659804f138204e40a283c300b205c41a2805d00da391c15180391f6501b60b88295053a38fc01cc6570d960c8c01c85e280bb0f0c02c810b00ba0a5414e8e3f1c664694002806d1c3901761e1805902160d6c1b58fd51c8e3d2c77980f500ba01f40fc830d22d600141768fd880db07e403e835b06d60ba414e8e6b1c5e3994253811901de125a02ccf7f053a38da027cfcb053a3962025c00b0379006e40584d71345002e00583b1003643e43fa401b80160ec40cd90f500aa1f1c886804512f6001c014880b130a0234687912505f2006c02589970eb6190486989930dde1a24119899480971a14019c6451325006e7ec833f1e75002e055864b0036002c0558ebf073e001c3228525006600ec02386851b023ebc45b877b07961aba023caaf06ae2b0a019c03306c6011c34280ab06b619145c940479bca1b8201dcde5156500ce02582f11a2d006e00580ab07621f1c1cf8007040a135c1db82f905e200ec88686450036013c124803306460e043ae86d508a2192432586ef0e1602d43a389610bca16ac023804b06c60bf2025cfd905324042023c009008e2a845598aaf0eda2ab2023cde501fa46ac1968ed2806702ac3248ebf0016006c10283b705e22d1c3e3803b221a08941d880ab009e092432282f90e6e33fc13681db03b23d6c6868d2f05a61d0c3dd80331bca0d8c1ac80b90fca1722019c2fd0066416a00dc00b040a0edc178803b0156006c32481350572311c67f403b808e012c16782b9003701641b180fe80170ec4003803b05e2202c00d887700da002c0d1406f813e0b4a027c2cf00de2f5c1c4400b8156013c005826705520162005c737001609b4167806f17d9002e33d82d303c22fb4191875d001501b601d800705e2202c0d28876809f015402782cf00d9006e00d802b00e605b44aa897b0166055a039c0cf06ae41ac0d2802b0036001c01d82f110160be405583b1073e32cc0d180730166434c191815f0de21bbc38e859d046a091c5618619049204d45608f5b091614bc05d8c2e819f00ac00d800700760bc440580ab07620e7c6598983034a068c03990d30de21bbc38e8247155e0924059832302be167411a8619155a04d4297848b156502ce0eb8cfe80e71d7467f81d7064500ee1db8205034a02ca003c00700761914469403b8076066c01d800701f6033c08489f300b219cc869871d00e60a348148f5b01fa192c1bd4109819e06f4507406d857201665448357151500ee0898007819e1044046810d037a05b4507811702ba09040369163000e035417b861d1ff2396481480f30212097c01b81ff0f4e2c6c01686550d1a01641f090150076406a084c0cf082204340de8a0f022e458c7fc806d1fc2042415e8e9f00a228ba084c109153d033e0678411021e458c0cd410f819e043c0368116821f033c0878111022e190c08a41178336104208ac0cf082204340de815d000e0bdc72c88e50f4e418401b8301166904462088e53000e066a087c0cf082204340de82a51cea3fe2067c0fb0222033a07dc51505de1c7432082e721a60c443a18e54819f045c322811f053e11048018007051a0a3c469801b019e1144886844b0c96402c0b68649021e0d6c1b189a309ae06fc7628f0b172e2e445c9811501f60a4a08fc0071f6e191446983c11f71045e729829f022638fa088c2a5054604447db81138c8a01b2088c6450a29043e0878e5f054a0a8c7fe91631f75043e0038fbb053e3ff428a864104e90436889819a816725ec83580b282070004605835b15d103fe000835b163d03f63428683162503ee2518cf90a6232843d740f9892a01348fb40f782b6055c08f823481e30d8c000835b1359038e2fa80a51736132c20740e1800206c206fc21312f903460688b1681bb1bf42dd40d38b5e377c2e0884a81a3000450c40cba24a06f417c83d2819300044e940098dfa0022063c01b12ed03161cd8d27148d030e0928211034102fe342871720e20dfc6c0833b0c5102ee34487dc81732b745868b0f14162c02059c9ad06b6260a056c00110a102ae000841081532aa41ab8abc812f05b4046c0010e590226108816d011244340248172811305e408381f0810300042964077901a01da03cc5f520ee450c4234077873a015a03ac5fb0cf20a42034c38b066d) (q (ReplayFast.packedGroup 6 0x245a01ec39721c62942019c64b006500e603e800100ce00e401e89c321aa19146018c070dfe08643428c0501221e5c59b40398c92000403e808521aa191404080391846021c1a5403980021aa4042864500fa43540408219181e00e437686ef0e3e43e460b86c1149e29dc122887f183a43c43ae812b10562cf402b8c2880730214322800104320c1403e90d5181e02042c3838121a630743a18745010e00e469a87bf07d2210c265849308ae377a033c64900ce02163228085000208641b589c4810b00041b589c680cf000403e864921aa19140408087068202141a580671845021e322807d0002438c3608219072e2932042c0010832303a040c6fd0dfe303203ec363000202b45cc86451726192c5cb82190c922e4200ec6ff0489005611b8d8b002a213c49d890f11d2104c4a2801d0109005600a81410102140c0cc819a802b101c0df826504ba01f400a4081880e01c641d808c80af203402b4061976e291c0478b328097000c08140118132027c05281b5036e3544025801101720182035c0ad00021ca4017852c809302b4394802fa1f20232013c08701aa035c3094003804e000c0464027804e158c280871f1109009e001874f0e8a29740464011805e009a001c0030e9e1d141588501107602aa001d0af0022167428d8003033a017c85b40038ac6000c33883fb0c1e3b2403540278ce21824035401180060fec203870700221e9401388110a8e1adc7ad40278d6204ec00183fb0a020d243078027058e0122013c671004e035406c806a8093000c33883fb0c1e01aa001c00311a242bc30780030a020d241688743056202aa001c081037a0004001807107f614041a485630e0e02548568031058a01240d14095a15e158c04a813b16ea361c89987ad040610dc0cf40958e3e0004001807107f614041a4803104b202aa038c3fb080e0fa42b1860f0a02248c04a87a700e1025628087070c1501c638f8071128a2594074896e8103158c21a820d215e00042258081012a24842e187bd1a16441a04ac0010ff20ec2040c4350f59000e30780010e6e1cd43a0874f014e000a035c29b19f60a42024c43708921652011c24b0092008a02cc0bf1a69005e37e801680670dac1ad89ca804b133c56d402381ee092a00cc97b0162001e076819b0046263c01980bd1322006400386fd0492315c4ca866f0686245c20b85f10dae034c6c5898a8047009401d8023006602f44c88019132a45cc02c82bb1301008e01980190e6a19bc43a80228067009401d80bd13222624011806b012a00ca035c007017a2644229806b0065009632580228033009400c8998804b001c05e89910dfa066c32282491952264a00cc0bd01022642003c0191316001c1cb8d8b12e5006600c8023804a266200cc0070e1202f44c888c3072e0e541c589731302261c3e6873700322634325803b004619f402c8d47132a02e4065897904b20b6a011c50d072a0e2c4c38737003226342b7864b0076008c4c78981072e25cc00380bd132226242298a29019a166443f89951cf601de33f83d28047260400380bd13221d74322802321de264c229809b130900661c589870e6e0e544c0839712e614340038709017a264400c898908a6033442988b3016a263c32286a1132601dc01d40b58b62152c4d440198716261c39b839513020e5c4b980071186008c4c780b5130a1c840cd8019119e43d2066c85f104a039c22e40078726001a05ec649011902563548095131a033405e898e819b1aa423c8a2916761aa404a898d07d2030e3da874514b902f63ae82b0812b00ec032c4fd0b6633a46f688b310be1fcc0328cea8077004c0668ab28027000456380ef00022b1c05e8b1d012a2c1c2c3803b15fa004c86a8af080270e9c00980c30fc102560008ac7012a0d7c58e40ef86ba265a04ac001158e0e9c04a8ad50ad62bf434382a081db000443b40eb8b4a083a071c00104010376000893881b7000465f409d813a2fba06cc60111e503061e180c0819f181c3b340b98c02036204ac0b9144606b40008ac70ad6025457e40cd8002379205cc0cd132e0d7405c40cd8b42089405d8b1d017b000483040bb8b0a292449340b980022b1a01dc64b0c8a2c542b58b07074e00ec4598f8080770ce4325803b06ba265c86a8af121f229dc51140b5874e004c3f082111ce22882059cdcd016619145ea40b39b9a192c5ec8001171e33d445a844f0c922f4c3028aaa8147028c0008abf06ae2aaa051c00106b60d8c5c7409587520a82034c095064a01a458e40978002025a04dcceb10ba41c467a409797ee0d6c566405b80b62fba03fc5f50a3d01f62bd857d011901de1f685f319d60fe406d40738d5a232444086d3204501c64b4868912dd01b62fe827880d30d6c02640638e121c0c05540598d06169c33e80e2809b000404b89cd17320134613879716822b2486a90f91826294c37f839d1682191c31f8c3300e20342026c00117322b2404b89cd00b22d0487c804d0fea3002026c00121f2294c1c886fd1266018c619830500da302433e90d51826050c53b803900d21efc610887f07d203b4265859f0d5e013424e8c310cfe028c2358f5b03fd01b6000830507221bf449987bf099e30841c180671825018e00090f914a60e440318c0900ce4354609406787da00e2031c37500020ec447290f914a6) (ReplayFast.packedGroup 6 0x22cc7318029068e10cc1d288a90db621a2005c06b0d06005400d80b70dfe002c07e834110fe03ec35740118e2e009c00888a8804f1c5c454867f0d060df403540158156005404680270c8e0172013c03300821bfc192804d01ba0e3c01c80ce802b00cc02086ff064a01341d3808d004e19dc32380cf01920e2c00a802b071e0372015c5a7014a05140f581a90999005606b81ab005a019c37f8717018e0fb4454867f03de005412489bf05a100a600080d2804f00a4005c001008606f43e3800b00f600bc3388027019201246a884a904920144015893f00620e2434e811d01a243d407a87388093010c0de8ebf0201010e0de802f0a2e21e439d402f80d201ac0058001005e1a0c0218397010a0122017c00100d201ec064806b0dfa229c838810b0e2e00ba01cc01b003f1fd4055401580fe01aa007c7170129000e0078647003e00e400a85630ed2000c07e8039002a032406885f306c200e428083e900e1003e01c800f0f92193400fc5630a02248a007c501001e158c4914015807202aa007c0390c9a00e4068804b024a158c00180190002140400a8407001e355c05780c50e92007c38087eb00b6092447c806d0bfe023445082c480b70cc4019831b0135007e062801f013a02e406f80bf010e018418080730f7e016c4758d148097158c01c85010f521eac21a90850c9900fe5568357158100e62b2871f093610d4061401f803e02ca017c0330135007e086809c803700bc05540118d0a0342005c737003602c42d0884f071206d40db81bd007e01ac338801100960eb40418517003e147404588e30e4a018c01c800b00fa2e52025c671109e1cec288806e807f0e2400d81bd073e06d40d48737016201ec064864f00023afc1db873b0d460bd45a381cd009600fc00183d500ee117c34187d704e21dc203bc0e9013201da01fc5f5056e0dd4341803f01d201de04280c6807f1a0c22f83191cd240247f78fd30b6e16d401f83070475012e1c4801b037a06d4000873b168e0edc17a864f0e6e02c475f86a3073e06dc0d4884f01c6012c22f8d5f015603443e6811a80970a8407840118ce2213c0088ef480370e24014801b01aa06dc0d48761015a02ac075807b019203640708107020613ec066807910fe01ac03b90f0803702ac00080290352032c07285af00d6006c6ca88b30fe637f48b880e708be1e043a68de1009603ba037c06f0241039e073800301d90396427867d0b4e02943e682c11d3a07ec26d84e7037a21e407282f1168d026634180e28107020c04c40f3806603ca00ac64900290436267885a82171f6c3eb4029815600cc01441098066031a05bc033008101ae019806a8037006c05b4029803600a2043c01b010d018600d8060802b006c00a405b8036016a034c01b00d1013600d804c81a3006c06840c580360312021c01b0085041e00d89f081ff006c4d840fd803624b207dc01b0eed03de00d88e481eb006c71040f380360dca078c01b196d03be00d8ca481db006c62c40e980363022073c01b18c5038e00d8c7481c3006c63440df80362e6206cc01b1611035e00d890c81ab006c66440d380363002067c01b15ad031e00d8ae4817f006c59940bd80362a7a05cc01b1569026e00d8ac880d7006c58d40498036294a020c01b15e500fe00d895080731cd4260803e80371ca405590f500921ca403580c9011a000401c887101c200cc2c1809b0b8a1e9c00d85fb082619b437d84a5000a0ff4067854d01c60d0c5af841708ae19842d5853e807300043d3806b0e52032400d80490e6a104c336808d21ea12940a680390c8e1d842d48040813701ac39480c900f71e5c055400b8cde213c005807b013502de6198c311416302205ac08115ee2b6c2048ae680c7018c13940b180c61a82056c063075501f60318ce28083018c3a5403f80c61be2011c033090e001a00cc0ad0c8a0064056864b0af6008c5d580010c1e43543e781530c921f440d7803f0b5e0ec4116804113820ad431b82150aa63eb2020c22d122a3e5426580df00fa12aa01fc3b1045a025c6c9803f1f2a1e4406f8a21052612aa01fc99f007e01040d680891e81008e05687cf0032054c86a857b0b46183c2de83bd0eba138c1154019803202b45fa86f1039500660568019080214e40484019815a2fd427b864b0f9e1924000860f003219143fc8a37004602cc019803b155a2abc1ff8aa8804728dc01984c906ae094c5618a7f15810066056857b08021f2c03180ad0f9e2fd437a86f10dee257c02a85050af6031c05b85a30802008c116864b0f3e196432284b31ebe0062056c08d165e053405540a78066283a042c0851cc5027e019835d000d026e1d781bc80f7136c20d402b8056441a014c09b00022b2433b8389035206f41cf8737005244943e382d305f201ec897878f07a62c24334884516ed01ee0008029159219dc0de839f02ca2d1c5848a2500f62dda04dc677071221e416a81be8133026404f81bd075e0e2486281b70115025634188b522dd024601980ec811f00cc003403f8b5e00fa043cb9904ee2ad2042c8b70ef643c2040c03315f101f62d78ce880eb08b44bd406784be21ba02bcebf1d7100f601483b080670d6c1b1803306da013201cc46b00e900ce0008039006600e403e80010c9600f4000864b007219246128645185601f42f9819b0492))) (q (ReplayFast.packedGroup 5 0x15401e824900ae3afc3e38d0f21aa191487181390a4a00b411781a50882003c324801c801f1bf4007401d95ee2bac2a58b00801f00cc01b800f003a048404588210b8a009c181805310b2009457a400f92261114007402d801a21e41d8401d80662bec582801d15dd004e322800a801b002c0068645140500360058033005a001c014800d0072002c0188211001a00cc016800721aa00a40088549006e068409281450c961914009803516061a1406082f31e3500e62c38f16806343d401c800d00523b94019802d000e43540088145032e017c1918005214a00dc78c800b0b62192c32280130d4a00c40404039801600340148ee5006600b40038011157e43d40a2805f0646192c32280130d4a2c0c018c68515190036018800b006600b400390d5005200441928211001a0cfc01c8549034204940a2864b0c8a004c01a8b030d0a03041798fce807300e40054035806a1f840fe4035842e2872006c033157a2afc0798abb0fe200343f04031802200cc01480350062002c01a8039806600b400385870abd00d601a8033005a001c86a8029002200dc4a5800b002200cc016800721aa00dc19f802900be0c8c8528a5f0a56192c32280130d4a02043428fce806f2af455f854b157500d6019802d21f2001a018c031157d00b60198029002205b4011802d02f206041ae80318fde2af2016c16d005200b40448ee509ae04140df402d805200440b6803302fa246411185dd003e3c62014c0010fb6029a008c011073e06f400080a70023002c008802908a2112c22086490c960e0487c871d0dde1bb4378858521aa066c2b58033004200d401890f5032a10742f3802d104e16ac37281ab016a0f9c27e81f4806300842e28030806b002c3ae812b0142167c5d580f908fa024c25f891d115d00a60058029002219241c0871d0e16161486a856b006600d401b800b037a1b9201bc00b00421d7401b813f0bc900de01084e3006100d60058033002219241c085850ad6069400590f50b3e4354010871d0b0a178401a86e5006342fc05a4029801600041d88029002100be09c91068053437c09c90f9220d00460058001033600a41d887c721ea218c2c08045002100b600585810eba00d42f740298002002c0cd808f005200ae0c3810502e500a62c0800502fa135c0c8402795320544545401f8b6616bc57a401b8a7e150c39881bb07110056324800a802325ec047400b8156002c86a808c8017005403480db016e006c06e801b003e1bfc1cb800b000200cc02680f7019e329c0a880110cfe0344084860111ba00dc0e480c912d602f2005c01b01ba02dc005806b0dfe1a0c00d80ff0682) (q (ReplayFast.packedGroup 4 0x7e1c98397142d002e325800a803b02ec005401ba18e002a00cc587001500463ae800a801f00cc00080a8801b0d2c56140078ad6002a002c00100160044019800d0006003c00280070ae6431c01d80190206025c37f838b00362c0431e834b1605006e00580110066006400780970716003455f8005000e15cc863803b00b219145814019801600cc0068005000e15cc863800f005219243228019028a000c0198021007628141a5800300422b0c38b91108033002c0068033000a001c32286490ae6431c01d88ad0e86003c01481bf049200645858ac315a21c5c1c5853d1702245c58988b30c4d006600580290066003400280070ae6431c01d8649037e0924001800f004214bc5678ac107160542002c00b001a15bc008816d0046003400180190ab2003c1d88029000a00ac0df400f801600340018033002243d42b78005001e438c00380230ab200661ae804e801f002c006856f00660044007801900ea001a00cc02f21e9003e005856f0e3e110400d400d801600cc008800d0f8e3afc87a801d0c96001400784f5003200dc04f90e30b16292200ec00b001a0ec487a819b0022015c3e380330b0e001c0228863003e38c2007c00d076243d40cd87c70066003c003804510c625ea007c00b00660034325803b00220ec487a80050336) (ReplayFast.packedGroup 3 0x2001400c809080030004005800500260024001800f006600ec34280150046001c0518c89116e1dec3578009078e0ffa003c00500260024019803b0006003c00a8023002e001c2cf800d00ca2a92003c005012200440098009006600ec3428003000e005400b801d0442006c2e385e4803700140198091003a089400f84cb119100260198046800f3afc0de8033141e00141038033000a000c0078015002e42fa001c0010036001c0028013002a00cc01d8003001200cc011800d155e00841e3834a801b00cc1ab83930019008e019803e80431a14357887f10fa2e0483884850961)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40043 : (runProg 6 (evenMask 217) (s40043,get4 s40043 0) p40043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h46 h54 h63 h64 h75 h84 h85 h89 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7713,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4887,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1749 100),Z5429,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2544 121),Z6656,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5049,Z943,Z943⟩,⟨Z1937,Z5759,Z1937,Z1937⟩,⟨Z2826,Z6927,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R Z5172 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2112 121),Z6008,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7239 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4751 u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R u100 Z2285 100),(R Z6304 u85 85),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3352,Z7420,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,Z7787,(R u65 Z25 65)⟩,⟨Z791,(R Z4914 u84 84),Z791,Z791⟩,⟨(R Z1790 u36 36),Z5492,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2629,Z6733,Z2629,Z2629⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨Z982,(R Z5073 u84 84),Z982,Z982⟩,⟨(R u7 Z1981 7),Z5798,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2873 u127 127),Z7017,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4313,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z5194,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,Z6068,Z2186,Z2186⟩,⟨(R u121 Z3048 121),(R Z7267 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4777,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u32 Z1554 32),Z5333,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2390 126),Z6384,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z7473,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,Z7822,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4947,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5570,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2697 116),(R Z6806 u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3978 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5096 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5844,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2916 116),Z7090,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z476,Z4540,Z476,Z476⟩,⟨Z1352,Z5220,Z1352,Z1352⟩,⟨(R Z2238 u75 75),Z6148,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u126 Z3198 126),Z7298,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z651 u109 109),Z4799,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5378,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6468 u85 85),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3470,Z7579,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z4976,Z908,Z908⟩,⟨(R u45 Z1885 45),Z5722,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2766,Z6866,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z331 71),Z4082,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5144 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2062 100),Z5926,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2947 57),(R (R Z7190 u75 75) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z492,Z4666,Z492,Z492⟩,⟨(R u28 Z1403 28),Z5274,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2269,(R Z6232 u75 75),Z2269,Z2269⟩,⟨(R (R Z3315 u96 96) u127 127),Z7370,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z689,Z4859,Z689,Z689⟩,⟨(R u65 Z1698 65),Z5405,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6576,Z2495,Z2495⟩,⟨Z3531,(R Z7656 u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,Z7722,(R u1 Z13 1)⟩,⟨(R u71 Z745 71),Z4892,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1753 100),Z5462,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2551 121),Z6672,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R Z964 u84 84),(R Z5057 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1952,Z5771,Z1952,Z1952⟩,⟨(R u63 Z2836 63),Z6940,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4178 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,(R Z5176 u84 84),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z6028,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7243 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z561,(R Z4757 u84 84),Z561,Z561⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5308,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨Z2291,Z6324,Z2291,Z2291⟩,⟨Z3372,Z7440,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,Z7793,(R u65 Z30 65)⟩,⟨Z802,Z4922,Z802,Z802⟩,⟨(R u100 Z1797 100),Z5499,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2635 u52 52),(R Z6751 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z295,Z3877,Z295,Z295⟩,⟨Z1025,(R Z5079 u84 84),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z5804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z7028,Z2878,Z2878⟩⟩,⟨⟨Z453,Z4334,Z453,Z453⟩,⟨(R u28 Z1291 28),Z5201,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2194,Z6084,Z2194,Z2194⟩,⟨Z3071,(R Z7273 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z599,Z4781,Z599,Z599⟩,⟨(R u63 Z1566 63),Z5338,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2396 u109 109),Z6408,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3425,Z7480,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z7827,(R u65 Z63 65)⟩,⟨Z864,Z4952,Z864,Z864⟩,⟨(R u100 Z1859 100),Z5578,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6815,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3996,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u54 54),(R Z5100 u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2024,Z5850,Z2024,Z2024⟩,⟨(R u116 Z2922 116),Z7155,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z480,Z4562,Z480,Z480⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨Z2242,(R Z6172 u75 75),Z2242,Z2242⟩,⟨(R u126 Z3207 126),Z7306,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z655,Z4809,Z655,Z655⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5384,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2454,(R Z6484 u85 85),Z2454,Z2454⟩,⟨Z3498,Z7587,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z912 u84 84),Z5016,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1900,Z5736,Z1900,Z1900⟩,⟨(R Z2771 u85 85),Z6878,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5150 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5956,Z2070,Z2070⟩,⟨(R u121 Z2951 121),(R Z7197 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z518,Z4704,Z518,Z518⟩,⟨(R u28 Z1409 28),Z5280,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2273 100),(R Z6248 u85 85),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3320,Z7378,Z3320,Z3320⟩⟩,⟨⟨(R Z702 u94 94),Z4864,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z5410,Z1712,Z1712⟩,⟨Z2503,Z6592,Z2503,Z2503⟩,⟨Z3550,(R Z7668 u85 85),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7729,(R u1 Z17 1)⟩,⟨Z758,Z4899,Z758,Z758⟩,⟨Z1757,Z5469,Z1757,Z1757⟩,⟨(R (R Z2582 u52 52) u54 54),Z6692,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨Z969,(R Z5063 u84 84),Z969,Z969⟩,⟨Z1963,Z5777,Z1963,Z1963⟩,⟨(R u63 Z2842 63),Z6955,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z386,Z4254,Z386,Z386⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5181 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2157 u46 46),Z6044,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3021 57),(R Z7257 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4762 u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1510 62),Z5321,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u45 Z2313 45),Z6340,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3380,Z7456,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7804,(R u65 Z34 65)⟩,⟨(R Z809 u96 96),Z4928,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1845 100),Z5504,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2646 116),(R Z6761 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,(R Z5084 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7038 u75 75),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z461,Z4362,Z461,Z461⟩,⟨Z1313,Z5205,Z1313,Z1313⟩,⟨Z2207,Z6108,Z2207,Z2207⟩,⟨(R u116 Z3114 116),(R Z7279 u75 75),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u45 Z618 45),Z4789,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5368,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u63 Z2407 63),Z6428,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3441,Z7490,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7834,(R u65 Z67 65)⟩,⟨Z879,Z4963,Z879,Z879⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5710,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),Z4014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5110 u84 84),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2046,Z5866,Z2046,Z2046⟩,⟨(R u57 Z2933 57),Z7167,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z484,Z4581,Z484,Z484⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),Z5262,(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨Z2248,(R (R Z6188 u75 75) u85 85),Z2248,Z2248⟩,⟨(R u63 Z3231 63),(R Z7339 u85 85),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z676 u46 46),Z4824,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,⟨Z3505,Z7615,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3801,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z916 u84 84),Z5022,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1920,Z5745,Z1920,Z1920⟩,⟨(R u126 Z2807 126),(R Z6909 u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4146 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5154 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),Z5972,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2956 121),(R Z7218 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z4722,Z548,Z548⟩,⟨(R u28 Z1414 28),Z5292,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2277 100),Z6268,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3324,Z7383,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),Z4871,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),Z5420,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,Z6612,Z2507,Z2507⟩,⟨Z3581,(R Z7678 u85 85),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7777,(R u65 Z21 65)⟩,⟨(R u32 Z777 32),(R Z4906 u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1779,Z5477,Z1779,Z1779⟩,⟨(R u116 Z2602 116),Z6725,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u28 Z975 28),(R Z5068 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1974,Z5784,Z1974,Z1974⟩,⟨Z2855,(R Z6978 u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5187 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2177,(R Z6056 u85 85),Z2177,Z2177⟩,⟨(R u57 Z3032 57),(R Z7262 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z587,(R Z4766 u84 84),Z587,Z587⟩,⟨(R u62 Z1518 62),Z5325,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6360,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3386,Z7463,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7812,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4941,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5549,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2665,Z6790,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5091 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z5839,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2910 116),(R Z7050 u75 75),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z469,Z4406,Z469,Z469⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨Z2220,(R Z6124 u85 85),Z2220,Z2220⟩,⟨(R u62 Z3190 62),(R Z7287 u75 75),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z646,Z4794,Z646,Z646⟩,⟨(R Z1605 u127 127),Z5373,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2432,Z6448,Z2432,Z2432⟩,⟨Z3452,Z7535,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7845,(R u65 Z71 65)⟩,⟨Z895,Z4970,Z895,Z895⟩,⟨(R u45 Z1873 45),Z5715,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6852,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4036,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5138 u84 84),Z1129,Z1129⟩,⟨(R Z2055 u36 36),Z5898,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2940 57),(R Z7183 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z488,Z4602,Z488,Z488⟩,⟨(R u28 Z1397 28),Z5268,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2255,(R Z6212 u75 75),Z2255,Z2255⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7348,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z4853,Z680,Z680⟩,⟨(R u1 Z1674 1),Z5400,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6524,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3521,Z7629,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3820,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z938,Z5039,Z938,Z938⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R Z6913 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4154 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5160 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R Z2964 u89 89) 121),(R (R Z7227 u75 75) u85 85),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4745,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1450,Z5296,Z1450,Z1450⟩,⟨Z2281,Z6284,Z2281,Z2281⟩,⟨Z3333,Z7392,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),Z4883,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1739 100),Z5425,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2535 121),Z6636,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7701,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7714,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4889,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1750 100),Z5454,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2547 121),Z6660,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,Z5051,Z954,Z954⟩,⟨(R (R Z1945 u46 46) u54 54),Z5768,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2827 63),Z6931,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4170 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1197 32),(R Z5173 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2117 121),Z6012,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7240 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,(R Z4752 u84 84),Z557,Z557⟩,⟨(R Z1470 u61 61),Z5304,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2286 100),Z6308,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7788,(R u65 Z27 65)⟩,⟨Z795,(R Z4918 u84 84),Z795,Z795⟩,⟨Z1791,Z5494,Z1791,Z1791⟩,⟨Z2630,Z6739,Z2630,Z2630⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R u28 Z984 28),(R Z5074 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),Z5799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2875 u127 127),Z7021,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z4316,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R u57 Z1248 57),Z5197,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6072,Z2187,Z2187⟩,⟨(R u121 Z3058 121),(R Z7268 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4778,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u32 Z1555 32),Z5334,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u126 Z2391 126),Z6392,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,Z7474,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7823,(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4948,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5573,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6807,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3980 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1087,(R Z5097 u84 84),Z1087,Z1087⟩,⟨(R u71 Z2021 71),Z5845,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2917 116),Z7092,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z477,Z4544,Z477,Z477⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨(R Z2239 u75 75),Z6152,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u126 Z3201 126),Z7300,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,Z4802,Z652,Z652⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5379,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6472 u85 85),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3471,Z7582,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4977,Z909,Z909⟩,⟨(R u45 Z1888 45),Z5723,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R Z2767 u85 85),Z6869,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u71 Z332 71),Z4086,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5145 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),Z5930,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7191 u75 75),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z514,Z4686,Z514,Z514⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5275,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2270 100),Z6236,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3317,Z7372,Z3317,Z3317⟩⟩,⟨⟨Z691,Z4861,Z691,Z691⟩,⟨(R u65 Z1703 65),Z5406,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,Z6580,Z2500,Z2500⟩,⟨Z3534,(R Z7659 u85 85),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7723,(R u1 Z14 1)⟩,⟨(R u71 Z746 71),Z4894,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1754 100),Z5466,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2556,Z6676,Z2556,Z2556⟩⟩,⟨⟨Z259,Z3833,Z259,Z259⟩,⟨(R Z966 u84 84),(R Z5058 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨Z2837,Z6941,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z368 71),(R Z4182 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R Z5178 u84 84),Z1212,Z1212⟩,⟨(R Z2131 u109 109),Z6032,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3018,(R Z7244 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u28 Z562 28),(R Z4758 u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5310,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u45 Z2306 45),Z6328,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,Z7441,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,Z7795,(R u65 Z31 65)⟩,⟨(R Z805 u96 96),Z4923,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1799 100),Z5500,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2638 u52 52),(R Z6755 u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨Z1032,(R Z5081 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7030,Z2888,Z2888⟩⟩,⟨⟨Z456,Z4342,Z456,Z456⟩,⟨(R u28 Z1299 28),Z5202,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,⟨(R u28 Z3081 28),(R Z7274 u75 75),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u45 Z606 45),Z4782,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u63 Z1568 63),Z5364,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3427,Z7482,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7829,(R u65 Z64 65)⟩,⟨Z868,Z4955,Z868,Z868⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5579,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6817,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5105 u84 84),Z1114,Z1114⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u116 Z2923 116),Z7157,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z481,Z4575,Z481,Z481⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨Z2243,(R Z6176 u75 75),Z2243,Z2243⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7328,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z657,Z4810,Z657,Z657⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5385,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2459,(R Z6492 u85 85),Z2459,Z2459⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨(R Z913 u84 84),Z5017,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z5741,Z1903,Z1903⟩,⟨(R u126 Z2800 126),Z6880,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4126 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5151 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5960,Z2071,Z2071⟩,⟨(R u121 Z2952 121),(R Z7198 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z519,Z4712,Z519,Z519⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5281,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2274,Z6252,Z2274,Z2274⟩,⟨Z3321,Z7379,Z3321,Z3321⟩⟩,⟨⟨(R Z703 u94 94),Z4865,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1720,Z5412,Z1720,Z1720⟩,⟨Z2504,Z6600,Z2504,Z2504⟩,⟨Z3566,(R Z7669 u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7731,(R u1 Z18 1)⟩,⟨(R u32 Z770 32),Z4901,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1758,Z5471,Z1758,Z1758⟩,⟨(R Z2585 u54 54),Z6700,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z269,Z3859,Z269,Z269⟩,⟨Z971,(R Z5064 u84 84),Z971,Z971⟩,⟨Z1971,Z5779,Z1971,Z1971⟩,⟨Z2848,Z6956,Z2848,Z2848⟩⟩,⟨⟨Z387,Z4256,Z387,Z387⟩,⟨(R Z1231 u84 84),(R Z5183 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2159 u46 46),Z6048,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7258 u75 75),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4763 u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5322,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z6348,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,⟨Z3382,Z7457,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7808,Z35⟩,⟨(R Z810 u96 96),Z4931,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1846 100),Z5506,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2648 116),Z6775,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3882,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1047,(R Z5085 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z5811,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7042 u75 75),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z462,Z4364,Z462,Z462⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5206,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2210,Z6112,Z2210,Z2210⟩,⟨(R Z3120 u92 92),(R Z7283 u75 75),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z620,Z4790,Z620,Z620⟩,⟨(R (R Z1602 u96 96) u127 127),Z5369,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z6432,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,⟨Z3443,Z7497,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7836,(R u65 Z68 65)⟩,⟨Z882,Z4964,Z882,Z882⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5711,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2732,Z6835,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z324 71),Z4022,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5111 u84 84),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R Z2052 u36 36),Z5869,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2935 57),Z7169,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z485,Z4582,Z485,Z485⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),Z5264,(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨Z2249,(R Z6192 u75 75),Z2249,Z2249⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7340 u85 85),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4849,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1666 1),Z5397,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6513,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3509,Z7622,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3803,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨(R Z1921 u109 109),Z5748,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z2809 126),(R Z6910 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4148 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2075 100),Z5976,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2958 121),(R Z7223 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4733 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1418 28),Z5293,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2278,Z6272,Z2278,Z2278⟩,⟨Z3325,Z7388,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),Z4872,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u36 36),Z5421,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z6620,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7679 u85 85),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,Z7778,(R u65 Z22 65)⟩,⟨Z780,(R Z4907 u84 84),Z780,Z780⟩,⟨(R Z1787 u36 36),Z5479,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2611,Z6726,Z2611,Z2611⟩⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,⟨Z976,(R Z5069 u84 84),Z976,Z976⟩,⟨Z1975,Z5786,Z1975,Z1975⟩,⟨Z2863,Z6985,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),Z4299,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5188 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z6057,Z2180,Z2180⟩,⟨(R u57 Z3033 57),(R Z7264 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z590,Z4768,Z590,Z590⟩,⟨(R u62 Z1519 62),Z5329,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R u45 Z2321 45) u61 61),Z6368,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3388,Z7467,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7814,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),Z5552,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2693 116),Z6793,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3886,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1078,(R Z5092 u84 84),Z1078,Z1078⟩,⟨(R u71 Z2013 71),Z5840,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2911 116),Z7073,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z470,Z4408,Z470,Z470⟩,⟨(R u28 Z1346 28),Z5216,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2226,Z6128,Z2226,Z2226⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7289 u75 75),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z647 u109 109),Z4795,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5375,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2434,(R Z6452 u85 85),Z2434,Z2434⟩,⟨Z3456,Z7542,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7850,Z88⟩,⟨Z897,Z4973,Z897,Z897⟩,⟨(R u45 Z1876 45),Z5718,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6857,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5139 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2057 100),Z5902,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2941 57),(R Z7184 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z489,Z4608,Z489,Z489⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5270,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2258,(R Z6216 u75 75),Z2258,Z2258⟩,⟨(R u126 Z3301 126),Z7349,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z682,Z4855,Z682,Z682⟩,⟨(R u65 Z1692 65),Z5401,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6529,Z2485,Z2485⟩,⟨Z3522,Z7631,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨Z1925,Z5756,Z1925,Z1925⟩,⟨(R u126 Z2816 126),(R Z6920 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4156 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5161 u84 84),Z1182,Z1182⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5996,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7233 u75 75) u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z553,Z4746,Z553,Z553⟩,⟨Z1455,Z5298,Z1455,Z1455⟩,⟨(R u100 Z2282 100),Z6292,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3335,Z7394,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),Z4884,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1740 100),Z5426,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2538 121),Z6640,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z7702,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7715,(R u1 Z7 1)⟩,⟨(R u71 Z739 71),Z4890,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),Z5458,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2548 121),Z6661,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,Z5052,Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z5769,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2830 63),Z6935,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4174 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1200 32),(R Z5174 u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2119 121),Z6016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7241 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4753 u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5305,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2287,Z6316,Z2287,Z2287⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7790,(R u65 Z28 65)⟩,⟨Z797,(R Z4919 u84 84),Z797,Z797⟩,⟨(R u100 Z1794 100),Z5496,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,Z6744,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u28 Z987 28),(R Z5077 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z5800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u127 127),Z7024,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,Z4328,Z440,Z440⟩,⟨Z1288,Z5198,Z1288,Z1288⟩,⟨Z2188,Z6076,Z2188,Z2188⟩,⟨(R u121 Z3059 121),(R Z7271 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4779,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5335,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u126 Z2393 126),Z6400,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z7478,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7824,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4949,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1857 100),Z5575,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6812,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5098 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5847,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2920,Z7124,Z2920,Z2920⟩⟩,⟨⟨Z478,Z4548,Z478,Z478⟩,⟨Z1358,Z5226,Z1358,Z1358⟩,⟨(R Z2240 u75 75),Z6160,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u126 Z3202 126),Z7303,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z653,Z4807,Z653,Z653⟩,⟨(R u32 Z1614 32),Z5380,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2452 u127 127),(R Z6476 u85 85),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3472,Z7584,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z5010,Z910,Z910⟩,⟨Z1894,Z5734,Z1894,Z1894⟩,⟨(R Z2769 u85 85),Z6874,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u71 Z333 71),Z4107,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5146 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2068 100),Z5942,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2949 121),(R Z7193 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z515,Z4688,Z515,Z515⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5278,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2271,Z6240,Z2271,Z2271⟩,⟨Z3318,Z7376,Z3318,Z3318⟩⟩,⟨⟨(R Z699 u94 94),Z4862,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),Z5408,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2501,Z6584,Z2501,Z2501⟩,⟨Z3545,(R Z7660 u85 85),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7726,(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z4896,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5467,Z1755,Z1755⟩,⟨Z2560,Z6680,Z2560,Z2560⟩⟩,⟨⟨Z263,Z3835,Z263,Z263⟩,⟨(R Z967 u84 84),(R Z5059 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5775,Z1957,Z1957⟩,⟨(R u63 Z2839 63),Z6942,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4184 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,(R Z5179 u84 84),Z1224,Z1224⟩,⟨Z2136,(R Z6036 u75 75),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7245 u75 75),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4759 u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1507 62),Z5313,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u45 Z2308 45),Z6332,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3375,Z7443,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z7798,(R u65 Z32 65)⟩,⟨(R Z807 u96 96),Z4926,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1805,Z5501,Z1805,Z1805⟩,⟨(R u116 Z2643 116),(R Z6757 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z297,Z3879,Z297,Z297⟩,⟨Z1038,(R Z5082 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7031,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨(R u28 Z1300 28),Z5203,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2198,Z6100,Z2198,Z2198⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7277 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u45 Z609 45),Z4784,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1590,Z5366,Z1590,Z1590⟩,⟨(R u45 Z2402 45),Z6420,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3428,Z7483,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7831,(R u65 Z65 65)⟩,⟨Z875,Z4960,Z875,Z875⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5581,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6818 u85 85),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,(R Z5108 u84 84),Z1115,Z1115⟩,⟨Z2038,Z5858,Z2038,Z2038⟩,⟨Z2924,Z7163,Z2924,Z2924⟩⟩,⟨⟨Z482,Z4576,Z482,Z482⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),Z5259,(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨Z2245,(R Z6180 u75 75),Z2245,Z2245⟩,⟨(R u63 Z3229 63),(R Z7336 u85 85),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z663,Z4811,Z663,Z663⟩,⟨(R (R u32 Z1630 32) u64 64),Z5386,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2461,Z6500,Z2461,Z2461⟩,⟨Z3501,Z7602,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3787,Z162,Z162⟩,⟨(R Z914 u84 84),Z5018,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1918 u109 109),Z5743,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u126 Z2803 126),(R Z6902 u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4128 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5152 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,(R Z5964 u75 75),Z2072,Z2072⟩,⟨(R u121 Z2954 121),(R Z7199 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z546,Z4713,Z546,Z546⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5282,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2275,Z6260,Z2275,Z2275⟩,⟨Z3322,Z7380,Z3322,Z3322⟩⟩,⟨⟨(R Z704 u94 94),Z4866,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5413,Z1729,Z1729⟩,⟨Z2505,Z6604,Z2505,Z2505⟩,⟨Z3569,(R Z7672 u85 85),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7772,(R u65 Z19 65)⟩,⟨Z771,(R Z4904 u84 84),Z771,Z771⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R (R Z2586 u52 52) u54 54),Z6708,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R u28 Z972 28),(R Z5066 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1972,Z5781,Z1972,Z1972⟩,⟨Z2852,(R Z6975 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),Z4278,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R Z5184 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2161 u46 46),Z6049,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7260 u75 75),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z583,(R Z4764 u84 84),Z583,Z583⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5323,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z6352,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,⟨Z3384,Z7458,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7809,(R u1 Z36 1)⟩,⟨Z811,Z4935,Z811,Z811⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5538,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2649 116),Z6784,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R Z5086 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5812,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2905 116),(R Z7044 u75 75),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z465,Z4380,Z465,Z465⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5208,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7284 u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z628,Z4792,Z628,Z628⟩,⟨(R (R Z1603 u96 96) u127 127),Z5370,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z6436,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,⟨Z3445,(R Z7508 u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7839,(R u65 Z69 65)⟩,⟨Z884,Z4968,Z884,Z884⟩,⟨(R u100 Z1866 100),Z5713,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2735,Z6836,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4024,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5112 u84 84),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R Z2053 u36 36),Z5878,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2936 57),(R Z7173 u75 75),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z486,Z4594,Z486,Z486⟩,⟨(R (R Z1393 u75 75) u89 89),Z5265,(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨Z2252,(R Z6200 u75 75),Z2252,Z2252⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7342 u85 85),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4850,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1668 1),Z5398,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6516,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3517,Z7623,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3805,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z919,Z5036,Z919,Z919⟩,⟨(R Z1922 u109 109),Z5750,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z2812 126),(R Z6911 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4150 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5158 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z5980,Z2080,Z2080⟩,⟨(R u121 Z2959 121),(R Z7224 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z550,Z4734,Z550,Z550⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z6276,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3326,Z7389,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4873,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1736 u36 36),Z5422,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2512 57),Z6628,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7684 u85 85),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,Z7781,(R u65 Z23 65)⟩,⟨Z785,(R Z4911 u84 84),Z785,Z785⟩,⟨(R Z1788 u36 36),Z5489,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,Z6727,Z2613,Z2613⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u28 Z978 28),(R Z5070 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1976,Z5796,Z1976,Z1976⟩,⟨Z2864,Z6988,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5190 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z6060,Z2183,Z2183⟩,⟨(R u121 Z3046 121),(R Z7265 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4773,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u62 Z1520 62),Z5330,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z6376,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7469,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7818,(R u1 Z40 1)⟩,⟨(R u1 Z828 1),Z4945,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5554,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2694 116),Z6795,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3967,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R Z5093 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2913,Z7087,Z2913,Z2913⟩⟩,⟨⟨Z472,Z4416,Z472,Z472⟩,⟨(R u28 Z1347 28),Z5217,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨(R u126 Z3195 126),(R Z7291 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z649 u109 109),Z4796,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u32 Z1608 32),Z5376,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6460 u85 85),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3458,Z7558,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z4974,Z899,Z899⟩,⟨Z1877,Z5719,Z1877,Z1877⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4058,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5142 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R Z5906 u85 85),Z2059,Z2059⟩,⟨(R u57 Z2945 57),(R Z7185 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z490,Z4610,Z490,Z490⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5271,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2261,(R Z6220 u75 75),Z2261,Z2261⟩,⟨(R u126 Z3302 126),Z7366,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,Z4856,Z683,Z683⟩,⟨(R u65 Z1694 65),Z5403,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6532,Z2487,Z2487⟩,⟨Z3524,(R Z7636 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,Z5045,Z941,Z941⟩,⟨Z1928,Z5757,Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6925,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4162 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1187 32),(R Z5162 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6000,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7234 u75 75) u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4748,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1458,Z5299,Z1458,Z1458⟩,⟨(R u100 Z2283 100),Z6296,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3341,Z7414,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4885,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1741 100),Z5427,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2541 121),Z6644,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z7708,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7717,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4891,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),Z5459,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2550 121),Z6664,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3831,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,Z5054,Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),Z5770,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z2834 63),Z6938,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4176 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1202 32),(R Z5175 u84 84),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7242 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4754 u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5307,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u100 Z2288 100),Z6320,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3357,Z7439,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7791,(R u65 Z29 65)⟩,⟨Z799,Z4921,Z799,Z799⟩,⟨(R u100 Z1796 100),Z5497,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2634 u52 52),(R Z6749 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z294,Z3876,Z294,Z294⟩,⟨(R Z993 u52 52),(R Z5078 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u7 Z1987 7),Z5803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u127 127),Z7027,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z452,Z4330,Z452,Z452⟩,⟨(R u28 Z1290 28),Z5199,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R Z7272 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4780,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5337,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u126 Z2394 126),(R Z6404 u85 85),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z7479,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7826,(R u65 Z62 65)⟩,⟨(R (R Z859 u85 85) u89 89),Z4950,(R (R Z859 u85 85) u89 89),(R (R Z859 u85 85) u89 89)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5577,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6814,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3990,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1098 u54 54),(R Z5099 u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2023 71),Z5848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2921 116),Z7144,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z479,Z4554,Z479,Z479⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨(R Z2241 u75 75),Z6168,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z3204 126),Z7304,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4808,Z654,Z654⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5383,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6480 u85 85),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3489,Z7585,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z911 u84 84),Z5015,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1898,Z5735,Z1898,Z1898⟩,⟨(R Z2770 u85 85),Z6875,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5148 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2069 100),Z5950,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2950 121),(R Z7195 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5279,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2272,Z6244,Z2272,Z2272⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩,⟨⟨(R Z701 u94 94),Z4863,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z5409,Z1706,Z1706⟩,⟨Z2502,Z6588,Z2502,Z2502⟩,⟨Z3547,(R Z7666 u85 85),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7727,(R u1 Z16 1)⟩,⟨(R Z754 u75 75),Z4898,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1756,Z5468,Z1756,Z1756⟩,⟨(R (R Z2581 u52 52) u54 54),Z6688,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R Z968 u84 84),(R Z5062 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1959,Z5776,Z1959,Z1959⟩,⟨(R u63 Z2840 63),Z6945,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5180 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z7247 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,(R Z4761 u84 84),Z564,Z564⟩,⟨(R u62 Z1509 62),Z5320,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u45 Z2310 45),Z6336,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,Z7454,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,Z7802,(R u65 Z33 65)⟩,⟨(R Z808 u96 96),Z4927,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1817,Z5503,Z1817,Z1817⟩,⟨(R u116 Z2645 116),(R Z6760 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨Z1044,(R Z5083 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5808,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7033,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z460,Z4358,Z460,Z460⟩,⟨(R u28 Z1302 28),Z5204,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2204,(R Z6104 u75 75),Z2204,Z2204⟩,⟨Z3103,(R Z7278 u75 75),Z3103,Z3103⟩⟩,⟨⟨(R u45 Z615 45),Z4788,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1591,Z5367,Z1591,Z1591⟩,⟨(R u63 (R u45 Z2404 45) 63),Z6424,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,⟨Z3430,Z7485,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7833,(R u65 Z66 65)⟩,⟨Z877,Z4961,Z877,Z877⟩,⟨(R u100 Z1862 100),Z5582,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2719,Z6832,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),Z4012,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5109 u84 84),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2044,Z5864,Z2044,Z2044⟩,⟨Z2928,Z7166,Z2928,Z2928⟩⟩,⟨⟨Z483,Z4580,Z483,Z483⟩,⟨(R (R Z1389 u89 89) u92 92),Z5261,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2246,(R Z6184 u75 75),Z2246,Z2246⟩,⟨(R u63 Z3230 63),(R Z7338 u85 85),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z675 u46 46),Z4821,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1659,Z5387,Z1659,Z1659⟩,⟨Z2463,Z6508,Z2463,Z2463⟩,⟨Z3503,Z7604,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3789,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z915,Z5019,Z915,Z915⟩,⟨(R Z1919 u109 109),Z5744,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2806 126),(R Z6906 u75 75),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4130 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5153 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),Z5968,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2955 121),(R Z7201 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,Z4716,Z547,Z547⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5283,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2276 100),Z6264,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3323,Z7382,Z3323,Z3323⟩⟩,⟨⟨Z705,Z4869,Z705,Z705⟩,⟨Z1732,Z5415,Z1732,Z1732⟩,⟨Z2506,Z6608,Z2506,Z2506⟩,⟨Z3570,(R Z7677 u85 85),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7775,(R u65 Z20 65)⟩,⟨(R u32 Z774 32),(R Z4905 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u116 Z2599 116),Z6723,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z271,Z3861,Z271,Z271⟩,⟨Z973,(R Z5067 u84 84),Z973,Z973⟩,⟨Z1973,Z5783,Z1973,Z1973⟩,⟨Z2854,(R Z6976 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5185 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2162 u46 46),Z6052,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7261 u75 75),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z585,(R Z4765 u84 84),Z585,Z585⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5324,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),(R Z6356 u85 85),(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,⟨Z3385,Z7462,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7811,(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4938,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1848 100),Z5546,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z6789,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z5088 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5814,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2909 116),(R Z7049 u75 75),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z467,Z4405,Z467,Z467⟩,⟨(R (R Z1340 u92 92) u94 94),Z5211,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2216,Z6120,Z2216,Z2216⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7286 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,Z4793,Z631,Z631⟩,⟨(R (R Z1604 u96 96) u127 127),Z5371,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z6440,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,⟨Z3451,Z7518,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7843,(R u65 Z70 65)⟩,⟨Z885,Z4969,Z885,Z885⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨Z2738,Z6838,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),Z4028,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),(R Z5113 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,Z5890,Z2054,Z2054⟩,⟨(R u57 Z2939 57),(R Z7179 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z487,Z4595,Z487,Z487⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5266,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2254,(R Z6208 u75 75),Z2254,Z2254⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7346,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,Z4852,Z679,Z679⟩,⟨(R u1 Z1672 1),Z5399,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6521,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,Z7627,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3806,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z926,Z5037,Z926,Z926⟩,⟨(R Z1923 u109 109),Z5754,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 Z2813 126),(R Z6912 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4152 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5159 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5984 u85 85),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7226 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4742,Z551,Z551⟩,⟨Z1449,Z5295,Z1449,Z1449⟩,⟨Z2280,Z6280,Z2280,Z2280⟩,⟨Z3328,Z7391,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),Z4874,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1738 u36 36),Z5424,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z7700,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z7783,(R u65 Z24 65)⟩,⟨Z788,(R Z4912 u84 84),Z788,Z788⟩,⟨(R Z1789 u36 36),Z5491,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2625,(R Z6731 u75 75),Z2625,Z2625⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨(R u28 Z981 28),(R Z5071 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,Z5797,Z1977,Z1977⟩,⟨(R Z2872 u127 127),Z7005,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5193,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2185,Z6065,Z2185,Z2185⟩,⟨(R u121 Z3047 121),(R Z7266 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z594 u75 75),Z4774,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1553,Z5331,Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,Z7470,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7820,(R u1 Z42 1)⟩,⟨(R u1 Z830 1),Z4946,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1853 100),Z5557,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6802,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z311 7),Z3976,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1081,(R Z5095 u84 84),Z1081,Z1081⟩,⟨(R u71 Z2018 71),Z5843,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,Z7088,Z2914,Z2914⟩⟩,⟨⟨Z473,Z4532,Z473,Z473⟩,⟨(R u28 Z1349 28),Z5218,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2237 u75 75),Z6144,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u126 Z3197 126),Z7296,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u109 109),Z4797,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u32 Z1609 32),Z5377,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2449 u109 109),(R Z6464 u85 85),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3469,(R Z7567 u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4975,Z907,Z907⟩,⟨(R u45 Z1879 45),Z5721,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2746,Z6859,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z330 71),Z4080,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5143 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),Z5918,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2946 57),(R Z7187 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z491,Z4614,Z491,Z491⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5273,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2268 u36 36),(R Z6224 u75 75),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3304 126),Z7367,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z685,Z4857,Z685,Z685⟩,⟨(R u65 Z1695 65),Z5404,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6572,Z2489,Z2489⟩,⟨Z3525,(R Z7639 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,Z5047,Z942,Z942⟩,⟨Z1931,Z5758,Z1931,Z1931⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4166 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1193 32),(R Z5163 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6004,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7237 u75 75) u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z555,Z4749,Z555,Z555⟩,⟨Z1459,Z5300,Z1459,Z1459⟩,⟨Z2284,Z6300,Z2284,Z2284⟩,⟨Z3351,Z7419,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4886,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z5428,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6652,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7711,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40043 ok40043)
