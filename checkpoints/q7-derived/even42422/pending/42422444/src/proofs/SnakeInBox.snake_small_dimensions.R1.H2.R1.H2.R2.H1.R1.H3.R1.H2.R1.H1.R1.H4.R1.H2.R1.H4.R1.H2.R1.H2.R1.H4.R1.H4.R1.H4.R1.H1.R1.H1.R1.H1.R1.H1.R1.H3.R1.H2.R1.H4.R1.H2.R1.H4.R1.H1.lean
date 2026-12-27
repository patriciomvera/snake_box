import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s34292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 10805829789) (lf 1144008871808516140) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171361) (lf 6125039683181291503624) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584176538181550126) (lf 8781442902787499622436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3020136461) (lf 139646432870411) (lf 3020136461) (lf 3020136461)) (node (lf 10994520702000933650442) (lf 981884780365283382) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988130267224) (lf 936853188446388286) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 136348502523990) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 123158187917376) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 855785093665898508) (lf 48934106603593) (lf 48934106603593)) (lf 3211543)) (node (node (lf 120409073901723) (lf 8486457122796149047324) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 101164197568520) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621381278) (lf 7674584207470803320854) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3547567))) (node (node (node (lf 1335431) (lf 100064618266635) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 102260353220660) (lf 2617548835) (lf 2617548835)) (node (lf 1745091) (lf 7010510420318724866056) (lf 1745091) (lf 1745091)) (node (lf 16040927409) (lf 7305703377987562766374) (lf 16040927409) (lf 16040927409))) (node (node (lf 81605370723245044590002182) (lf 102263910105146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926672416805) (lf 9150620988537844842550) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 828744804203675660) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 8560181067388035842110) (lf 2089087) (lf 2089087))) (node (node (lf 14295474325) (lf 1117019160754192486) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 15033090120) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 8781559983183671934988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 9372062967922403770396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 101166210834470) (lf 12953559197) (lf 12953559197)) (node (lf 1013430876934635680) (lf 8560145016600784257046) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 123155771523083) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 139646433034292) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 8781442887394336833544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 7969885243834116915238) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 123158187737099) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 8043735281518988918842) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 6051252709085342334988) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 10805764233) (lf 6863008536317934354460) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957911) (lf 1117009263874195540) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 7010483405318030360596) (lf 6241869853) (lf 6241869853)) (lf 3309867)) (node (node (lf 8117288054694580748428) (lf 9150404810258172526636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691405471) (lf 8559919828922833928200) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805324288199) (lf 7305766421785276301338) (lf 135805324288199) (lf 135805324288199)) (lf 3178841))) (node (node (node (lf 1630343) (lf 123156846141484) (lf 1630343) (lf 1630343)) (node (lf 7046750245) (lf 1117019159478976564) (lf 7046750245) (lf 7046750245)) (node (lf 12101532535098593320968) (lf 8191246156226359771144) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8523800663) (lf 891813893100847152) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 139647037456456) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 9150620990736868098106) (lf 7449600047) (lf 7449600047)) (node (lf 14564368533) (lf 7453232280287582666764) (lf 14564368533) (lf 14564368533)) (lf 3178765)) (node (node (lf 972865490509791368) (lf 9371783744745506291740) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925142) (lf 136354475212886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418591) (lf 8560081965106489327636) (lf 69825364418591) (lf 69825364418591)) (lf 3522871)) (node (node (lf 10805829787) (lf 954857684640268332) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588751548574) (lf 5903633718300100444168) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1908967) (lf 1044936279357980704) (lf 1908967) (lf 1908967)) (lf 3211631)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 1035951071141085228) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118368) (lf 8560009900915381501960) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1958095) (lf 972878685588357156) (lf 1958095) (lf 1958095))) (node (node (lf 6346382602072256233604) (lf 954863182198259723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550774955) (lf 8486457137089800208438) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 7010429357724455305228) (lf 5302214727) (lf 5302214727)) (node (lf 136905708339384) (lf 972886383511928902) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7748434236364146507923) (lf 1035947767908483083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1008926176184057920) (lf 11879686289) (lf 11879686289)) (node (lf 1549287205854937160) (lf 999900281742016524) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326231)) (node (node (lf 8043618172539944263818) (lf 123155771998236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 693631316683603980) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212065) (lf 7674593214670058078230) (lf 123710025212065) (lf 123710025212065)) (lf 3260743))) (node (node (node (lf 1335443) (lf 126452897726475) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 1144016568389681204) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 8191102041038283653128) (lf 47833655337027) (lf 47833655337027)) (node (lf 15973810352) (lf 855785095410728998) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433745) (lf 123157785034759) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786292748) (lf 7822284280641524072506) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 8781325796003048243212) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902398014) (lf 8560289153779092930622) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47830836371475) (lf 7822194192156302082076) (lf 47830836371475) (lf 47830836371475)) (node (lf 1387172460461703204) (lf 123159932780616) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 8781650055176219508748) (lf 121510733373595) (lf 121510733373595)) (lf 3277089)) (node (node (lf 103914654638235) (lf 94562832252972) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244535) (lf 1071975466825269336) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 8560226081394077073430) (lf 61029942616135) (lf 61029942616135)) (lf 3178833))) (node (node (node (lf 1155205) (lf 1144000075715018763) (lf 1155205) (lf 1155205)) (node (lf 6912598055) (lf 1117009263874179124) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852103) (lf 972878683709308936) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023603) (lf 8191291208715307974694) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 9328836680) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 9371900854828492554298) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 7305631306099873546252) (lf 14698569875) (lf 14698569875)) (lf 3293443)) (node (node (lf 14563860617) (lf 819740899860201500) (lf 14563860617) (lf 14563860617)) (node (lf 101717107859607) (lf 9371927890719907987540) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 6493992585651732906004) (lf 15101305051) (lf 15101305051)) (lf 3440941)) (node (node (lf 8117414157133615890572) (lf 7822257251347178405932) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200686117047) (lf 6051198663690790535176) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143297191) (lf 8560181047596826542106) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 9731907717) (lf 100059182432267) (lf 9731907717) (lf 9731907717)) (node (lf 3288637449) (lf 7822257256844736544822) (lf 3288637449) (lf 3288637449)) (node (lf 14698504387) (lf 7969930263337716285448) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 8560145030894435418160) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252833928) (lf 123159530496084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 105558888218688) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 8781397853597086302220) (lf 52232775721031) (lf 52232775721031)) (lf 3293453)) (node (node (lf 972878685320413320) (lf 9150449837458353291292) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526455) (lf 1144050653250650198) (lf 12953526455) (lf 12953526455)) (node (lf 105785658223678075989245982) (lf 8191246162823429537812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506491)) (node (node (lf 10671579287) (lf 1035922479140896812) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 828744803935240200) (lf 1581121) (lf 1581121)) (node (lf 16040681643) (lf 6494001601647080685604) (lf 16040681643) (lf 16040681643)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 9371981911925203976236) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 7305649318299359805448) (lf 1597507) (lf 1597507)) (node (lf 17114718415) (lf 7969885242734605287460) (lf 17114718415) (lf 17114718415))) (node (node (lf 774704907278172292) (lf 123157517230134) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6862972516324592599178) (lf 1035927976699150390) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 7969660049559096819724) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 1044946176573243466) (lf 1007707) (lf 1007707))) (node (node (lf 29139004465157) (lf 126458870415371) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 9150620994035402981440) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 8191210129628363997196) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 101164466003980) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890961617) (lf 828755799991205910) (lf 123709890961617) (lf 123709890961617)) (lf 3424585))) (node (node (node (lf 872488965) (lf 819740897712504843) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 981890277923356724) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7969759126551875895304) (lf 56630687899719) (lf 56630687899719)) (node (lf 958515) (lf 972878685722574886) (lf 958515) (lf 958515))) (node (node (lf 1302663) (lf 1116994971229945914) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 9150449853951027707962) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206673) (lf 828747003226963980) (lf 15101206673) (lf 15101206673)) (node (lf 140204310257855) (lf 8191327255104513048646) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256777044239291965446) (lf 8486276978811053899804) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 126458870415432) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 828747003763834900) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)) (node (node (lf 103914386186381) (lf 1035922479140732972) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956063) (lf 5903588682303826657288) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808136231) (lf 828750302701420570) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 1105927) (lf 837764092583575563) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 136347495612468) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 7305766411889671651336) (lf 48933166964745) (lf 48933166964745)) (node (lf 958549) (lf 8560289140584953397286) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 15032975371) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 1116994970223034426) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 6493992581253686394892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 12416360585) (lf 9371765730346996776988) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841239) (lf 9150621005030519259220) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 6494001592850987663380) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 4228128799) (lf 9150422824656682041388) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 7010429355525432049672) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108013067185733798) (lf 828752502127362080) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3211615))) (node (node (node (lf 221195) (lf 116553870114827) (lf 221195) (lf 221195)) (node (lf 1333122667527847972) (lf 9150422830154240180278) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6241787917) (lf 8560262102494514708488) (lf 6241787917) (lf 6241787917)) (node (lf 17114783975) (lf 8560181059691454447664) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422724115) (lf 1144030862041055243) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 1144019866924679232) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7453250294686092181516) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 981870486714122268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 9150621008329054142554) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862863) (lf 8191327227616722354196) (lf 140202833862863) (lf 140202833862863)) (lf 3309887)) (node (node (lf 14966579351) (lf 8043735273822407524396) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 8191029983444245594120) (lf 175926222913568) (lf 175926222913568)) (node (lf 1654954) (lf 8560036937906308562980) (lf 1654954) (lf 1654954)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1035927976698888244) (lf 15101075617) (lf 15101075617)) (node (lf 1728707) (lf 8560027915313891016712) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 8560262117887677497380) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 1144014369366392843) (lf 647185) (lf 647185)) (node (lf 59926672416811) (lf 9150566945342316298294) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 5682272791614206427148) (lf 14966989007) (lf 14966989007)) (node (lf 893021) (lf 1044953873154637912) (lf 893021) (lf 893021))) (node (node (lf 10182981046450943836164) (lf 139653010219134) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 123159530078280) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 8560181039900245147660) (lf 52233044189211) (lf 52233044189211)) (lf 3391773)) (node (node (lf 18143888187405) (lf 1117015863360159772) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 1071933685383413772) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714764496) (lf 891813891356016662) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 116553870278708) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7305703361494888349704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 7969849215037097885734) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 954868679756480523) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 123157785149498) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 140204243140798) (lf 8191327260602071187536) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 819742003734659206) (lf 954848888547082268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 1144040757645852744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 7969687075554907602964) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411)) (node (node (lf 121506840682637) (lf 7084369473998944649260) (lf 121506840682637) (lf 121506840682637)) (node (lf 96111964126363120197550110) (lf 7305541231908302716936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118569510) (lf 7969714100451206758426) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490133))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 581639) (lf 581639)) (node (lf 1035927981531652230) (lf 1144034160575987764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 8560145008904202862600) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147495) (lf 909828291207708714) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 136347495497735) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 9371927876426256826426) (lf 4228243499) (lf 4228243499)) (node (lf 14564368595) (lf 6272640659568023879692) (lf 14564368595) (lf 14564368595)) (lf 3211529)) (node (node (lf 14563942537) (lf 837755298369716252) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322647) (lf 1035947767908483158) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909938767) (lf 7969741118750436147220) (lf 52232909938767) (lf 52232909938767)) (lf 3506485)) (node (node (lf 6375596059) (lf 864785692227010604) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 8191020976244990836744) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500755017) (lf 828753601639006240) (lf 66527500755017) (lf 66527500755017)) (lf 3342687))) (node (node (node (lf 1269899) (lf 15032811527) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 1008911881861595190) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285802479628) (lf 5534689831825006821388) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2039929) (lf 8560262124484747264048) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 15033090059) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8486457142587358347328) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8781415867995595816972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178773)) (node (node (lf 120407194837147) (lf 1144000075715379228) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 1144050659827368056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621479630) (lf 6125057705276382412822) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3408193)) (node (node (lf 10625612834976808796176) (lf 981879282807259180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 7674539163777948139528) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438291535) (lf 7305703376888051138596) (lf 69826438291535) (lf 69826438291535)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 123705863954589) (lf 1008926174841880620) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 6493974564656153624584) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584176538181550126) (lf 855785095276511268) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 80999653353768227677749252) (lf 837769590141796363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 123157516714038) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 6272559594774731063308) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 972881985465417790) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 139647037456470) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 1035933474257289280) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 891813890684928012) (lf 66526426882133) (lf 66526426882133)) (lf 3227927)) (node (node (lf 120409073868947) (lf 9150539909450900865052) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648939) (lf 972852294557827080) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144036915530023070) (lf 6494001593950499291158) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162439))) (node (node (node (lf 1597575) (lf 9060286475) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 123157785034804) (lf 2885984291) (lf 2885984291)) (node (lf 1745029) (lf 7305658325498614562824) (lf 1745029) (lf 1745029)) (node (lf 16040730801) (lf 7969786164642314584102) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187979) (lf 954865381221548043) (lf 1187979) (lf 1187979)) (node (lf 59926403915789) (lf 9371981917422762115126) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 7010438364923710062604) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 8560226103384309628990) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408773) (lf 1144040757645852683) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 126450683002952) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 8560226075896518934540) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178785)) (node (node (lf 10478164982626875768844) (lf 819749693805723692) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12684992669) (lf 972868787232243750) (lf 12684992669) (lf 12684992669)) (node (lf 1908901) (lf 8191246163922941165590) (lf 1908901) (lf 1908901)) (lf 3440973))) (node (node (node (lf 1122437) (lf 1035913685262712860) (lf 1122437) (lf 1122437)) (node (lf 11611185285) (lf 116554004594740) (lf 11611185285) (lf 11611185285)) (node (lf 126457193447558) (lf 855785093397463048) (lf 126457193447558) (lf 126457193447558)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1035933474257109003) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123812) (lf 1008922877246472250) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 6125039685380314759180) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 12416458903) (lf 7084369465202851627036) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091751) (lf 1144030862041071700) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 7305631310497920057364) (lf 761941) (lf 761941)) (lf 3326251)) (node (node (lf 8117414157133615939732) (lf 9371765739143089799212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200686117051) (lf 5534689829625983565832) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805324288167) (lf 7453340374375221149722) (lf 135805324288167) (lf 135805324288167)) (lf 3277145))) (node (node (node (lf 1122313) (lf 123156845395979) (lf 1122313) (lf 1122313)) (node (lf 3288653833) (lf 1144040757645852724) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 8560181037701221892104) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 972878686393663536) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 139646433034251) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 9371981919621785370682) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 7969741114352389636108) (lf 14832803989) (lf 14832803989)) (lf 3195149)) (node (node (lf 972878685320429716) (lf 864776895194464284) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076626847213796245654) (lf 139653010145366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913148743045081579550) (lf 1044936278552674324) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359035)) (node (node (lf 10805829783) (lf 94563771940908) (lf 10805829783) (lf 10805829783)) (node (lf 9371810785588751483038) (lf 6051207670890045292552) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16712016103) (lf 8560181050895361425440) (lf 16712016103) (lf 16712016103)) (lf 3260783)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 1117015864433901612) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305052832) (lf 6125057697579801018376) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1958063) (lf 999900283352629284) (lf 1958063) (lf 1958063))) (node (node (lf 702640716170477700) (lf 100064618528822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452195) (lf 9371900852629469298742) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (node (lf 136905708208312) (lf 999907981276201030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1220629) (lf 1117012563415990362) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9371927879724791709760) (lf 12953460881) (lf 12953460881)) (node (lf 1549304248486510676) (lf 1044936278015803404) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3162395)) (node (node (lf 8043618171440365453450) (lf 1116978477548617756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 747674512212148236) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 7969741119849947774998) (lf 123710025179345) (lf 123710025179345)) (lf 3293511))) (node (node (node (lf 1597587) (lf 774704900767711243) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 105557948629044) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 8560036922513145774088) (lf 56629748359235) (lf 56629748359235)) (node (lf 15973613744) (lf 891813892429758502) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695889) (lf 123157785034763) (lf 1695889) (lf 1695889)) (node (lf 11068532857727317475340) (lf 864793388808405050) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416017) (lf 6051225687487578062860) (lf 5436416017) (lf 5436416017)) (node (lf 14093884496544365527102) (lf 7969930297422576746566) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47832447049751) (lf 774704903586414620) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387172460461703188) (lf 1035947767908483144) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 8781695091172493295628) (lf 122610245066955) (lf 122610245066955)) (lf 3326241)) (node (node (lf 121506840682651) (lf 954857684640104492) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823350956091) (lf 5460866824533992112136) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 8560262110191096102934) (lf 61029942616103) (lf 61029942616103)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 94561490010123) (lf 11074183301) (lf 11074183301)) (node (lf 6912663591) (lf 1144030862041055284) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874311) (lf 999900281473581064) (lf 57729796874311) (lf 57729796874311)) (node (lf 1728691) (lf 8560226090190170095654) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 119855827861576) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 981886979388653626) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981901281160872082) (lf 7674566187574735667212) (lf 981901281160872082) (lf 981901281160872082)) (lf 3318163)) (node (node (lf 14564139159) (lf 1008906382558543900) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669479) (lf 1035951073825439828) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 828752501322055700) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 1302559) (lf 837764094462738476) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 6124985639985762959368) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108016365787996358) (lf 8560226083593100328986) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3473755))) (node (node (node (lf 79174032212100) (lf 102258474123275) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046832165) (lf 837769592020877366) (lf 7046832165) (lf 7046832165)) (node (lf 981897982089117834) (lf 8191291192222633558024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114800375) (lf 7674737344151785357360) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 123159530528852) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 981890277923422272) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 828755799320117260) (lf 52232775720983) (lf 52232775720983)) (lf 3326221)) (node (node (lf 1269787) (lf 9371810766343270563868) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 1035951074228093018) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 8560181044298291658772) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)) (node (node (lf 12819095707) (lf 1116987273641525292) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 7305586267904576503816) (lf 35738356162593) (lf 35738356162593)) (node (lf 1949898) (lf 828753601907441700) (lf 1949898) (lf 1949898)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 9372062976718496792620) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 7674584199774221926408) (lf 5033746499) (lf 5033746499)) (node (lf 17114718383) (lf 8560181053094384680996) (lf 17114718383) (lf 17114718383))) (node (node (lf 139275) (lf 123157516566539) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 1116992771199778870) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8191020978444014092300) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 972891881070067792) (lf 1007675) (lf 1007675))) (node (node (lf 46732801187861) (lf 136354475335800) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 9371981922920320254016) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 7453376395475658784780) (lf 16711950553) (lf 16711950553)) (lf 3293467)) (node (node (lf 18143888236557) (lf 9150566931048665137180) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 855760903269236748) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890961569) (lf 7305676347593705472022) (lf 123709890961569) (lf 123709890961569)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 837755296490422283) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 123158187737140) (lf 12013854883) (lf 12013854883)) (node (lf 47834057990211) (lf 8560054936911655288840) (lf 47834057990211) (lf 47834057990211)) (node (lf 1007735) (lf 999900283486847014) (lf 1007735) (lf 1007735))) (node (node (lf 1433735) (lf 1144016568389681163) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 954865381221662778) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751184) (lf 7010456379322219577356) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773386943) (lf 8560262136579375169606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546408279781031942) (lf 9150359765465805717532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 136354475212872) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 7010456383720266088468) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309863)) (node (node (lf 121506572230797) (lf 1116987273641361452) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148527) (lf 6051162634893771505672) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 7010483408616565243930) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 139646433148980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 7674701293364533772296) (lf 57729259986953) (lf 57729259986953)) (node (lf 958517) (lf 828759099868315690) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 15033524296) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 1144016568389910586) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 828752500785184780) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3547567)) (node (node (lf 14563844233) (lf 7084387479601361141788) (lf 14563844233) (lf 14563844233)) (node (lf 100617327796375) (lf 9371981933915436531796) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 828753600833699860) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 6375612447) (lf 9371783753541599313964) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866551) (lf 7305577260705321746440) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266164902) (lf 7305649331493499338784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244383))) (node (node (node (lf 352267) (lf 9060401204) (lf 352267) (lf 352267)) (node (lf 1333122667527847944) (lf 864791188845625398) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 7315529741) (lf 8781623031379431981064) (lf 7315529741) (lf 7315529741)) (node (lf 17114783927) (lf 7969930285327948841008) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570207763) (lf 119855827861590) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 954868679890862144) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 7969759128750899150860) (lf 65427317907479) (lf 65427317907479)) (lf 3260687)) (node (node (lf 85232590957989897477251082) (lf 123155771883548) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 8560262109091584475156) (lf 140202833862815) (lf 140202833862815)) (lf 3326271)) (node (node (lf 14966841503) (lf 1008922876306948140) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421881) (lf 8559964864919107715080) (lf 106115691421881) (lf 106115691421881)) (node (lf 15973564586) (lf 828755800930730020) (lf 15973564586) (lf 15973564586)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1144014369366392884) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 8781388844198808289288) (lf 13624729795) (lf 13624729795)) (node (lf 17114718415) (lf 828755801064947750) (lf 17114718415) (lf 17114718415))) (node (node (lf 253963) (lf 864793387331960843) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1035951071812173878) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 6051207673089068548108) (lf 16040730831) (lf 16040730831)) (node (lf 1711434936395595868) (lf 1071975470918910040) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10537312403) (lf 139653010145291) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 1035944469373550664) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 8781541968785162420236) (lf 52232909840411) (lf 52232909840411)) (lf 3440925)) (node (node (lf 10477894764999764770828) (lf 1144037461124431900) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685107373) (lf 792723702222815268) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714764448) (lf 999900282413105174) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260747))) (node (node (node (lf 2483200005) (lf 85767678558219) (lf 2483200005) (lf 2483200005)) (node (lf 3557072931) (lf 5771952180) (lf 3557072931) (lf 3557072931)) (node (lf 98531217821735768226848774) (lf 7969786148149640167432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007699) (lf 8191210143922015158310) (lf 1007699) (lf 1007699))) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 1116994970222919738) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 7969687071156861091852) (lf 5704933443) (lf 5704933443)) (node (lf 140203706269886) (lf 8560262142076933308496) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805764245) (lf 123155771719708) (lf 10805764245) (lf 10805764245)) (node (lf 11437512780695877238806) (lf 1144050653250650184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 6051252713483388846100) (lf 1810525) (lf 1810525)) (lf 3195179)) (node (node (lf 103914386137229) (lf 819749695013699628) (lf 103914386137229) (lf 103914386137229)) (node (lf 96114251522628260181950494) (lf 7674476113383164837896) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805726957799) (lf 828753601236353050) (lf 135805726957799) (lf 135805726957799)) (lf 3539285))) (node (node (node (lf 1122439) (lf 94567060389932) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 126458870415412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 7453376393276635529224) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147479) (lf 999900283755282474) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 136348502523976) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1035951072080609338) (lf 7449468971) (lf 7449468971)) (node (lf 14832804051) (lf 6494001588452941152268) (lf 14832804051) (lf 14832804051)) (lf 3227913)) (node (node (lf 14564139169) (lf 8043618171436002656284) (lf 14564139169) (lf 14564139169)) (node (lf 135801968320663) (lf 1117012562409111638) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 8560036929110215540756) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 4228112407) (lf 1008911881190506540) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 8559955857719852957704) (lf 140200551833759) (lf 140200551833759)) (node (lf 8121032807) (lf 7305658338692754096160) (lf 8121032807) (lf 8121032807)) (lf 3514795))) (node (node (node (lf 1400971) (lf 15032811531) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8486367065097252634678) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495254456089526284) (lf 5682263784414951669772) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13872496543863466164312) (lf 8560289146082511536176) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 15033524310) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 9150539929242110165056) (lf 4362477615) (lf 4362477615)) (node (lf 103367511405016791359471638) (lf 7305703363693911605260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195157)) (node (node (lf 102814874558611) (lf 954848888681562140) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957843482) (lf 9372063008604333998182) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008928926708908190) (lf 6272631657866327261206) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440961)) (node (node (lf 1297054836638056464) (lf 123156845740076) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115691389089) (lf 7969687068957837836296) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438291503) (lf 7674638258362913259556) (lf 69826438291503) (lf 69826438291503)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 12953329823) (lf 9150566939844758159404) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 7305631303900850290696) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958119) (lf 891813892295540772) (lf 1958119) (lf 1958119))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 1144014369366540342) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (node (lf 136904835801273) (lf 1044939579503476798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013756563) (lf 139646433148939) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1116998268757917760) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 909828289194442764) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 6862900449933387776138) (lf 9371900838335818137628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399583387) (lf 1044909888193232904) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212121) (lf 828753600967917590) (lf 123710025212121) (lf 123710025212121)) (lf 3211591))) (node (node (node (lf 1204363) (lf 9060401163) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1035930175722176564) (lf 2886000675) (lf 2886000675)) (node (lf 14228668548) (lf 7674593206973476683784) (lf 14228668548) (lf 14228668548)) (node (lf 15638077617) (lf 8191147093527231856678) (lf 15638077617) (lf 15638077617))) (node (node (lf 1187975) (lf 102260353220619) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 9372062982216054931510) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 7305586270103599759372) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902529118) (lf 8191327250706466537534) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954848892909928580) (lf 6715389547731715719196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 136347495612488) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 8560262104693537964044) (lf 122610379350219) (lf 122610379350219)) (lf 3211553)) (node (node (lf 88521223397525) (lf 837764092583641132) (lf 88521223397525) (lf 88521223397525)) (node (lf 864795044787617948) (lf 972886379418288198) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1900708) (lf 8560181045397803286550) (lf 1900708) (lf 1900708)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 10000375941) (lf 10000375941)) (node (lf 94569074278532) (lf 123159530078260) (lf 94569074278532) (lf 94569074278532)) (node (lf 126457663250566) (lf 891813890416492552) (lf 126457663250566) (lf 126457663250566)) (node (lf 111830139851395718072385586) (lf 8560181054193896308774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 8486457139288823463994) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 828750301761896460) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 14563942551) (lf 819740898920677404) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091735) (lf 1008926177526235220) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 7674566191972782178324) (lf 6241820701) (lf 6241820701)) (lf 3375405)) (node (node (lf 8117414157133615939724) (lf 7084387488397454164012) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691372719) (lf 5682263782215928414216) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608413863) (lf 7969849208440028119066) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 4899086345) (lf 1035922481355735084) (lf 4899086345) (lf 4899086345)) (node (lf 7046832167) (lf 1144050653250650164) (lf 7046832167) (lf 7046832167)) (node (lf 12175256455500754599946) (lf 8781541966586139164680) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798679) (lf 1044936280431722544) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 139647305891912) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 9372062984415078187066) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 8191102043237306908684) (lf 990910679573217428) (lf 990910679573217428)) (lf 3244301)) (node (node (lf 972878684649324680) (lf 7822284264148849655836) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651826838) (lf 1117019159478976598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357382577569822) (lf 7674737328758622568468) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3391803)) (node (node (lf 12819112095) (lf 981879282807144492) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588483047582) (lf 6124994647185017716744) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712016103) (lf 8560226086891635212320) (lf 16712016103) (lf 16712016103)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 1144037462198173740) (lf 12953329821) (lf 12953329821)) (node (lf 869299194036617376) (lf 6493992579054663139336) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114718439) (lf 1044936279626416164) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 100061329932299) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550791339) (lf 981884780365398070) (lf 12550791339) (lf 12550791339)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (node (lf 136904768684216) (lf 1044943977549987910) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 29139004465171) (lf 1144034160575987723) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 1117015865776078912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930389) (lf 7305766414088694906892) (lf 136904298930389) (lf 136904298930389)) (lf 3195163)) (node (node (lf 8043618172539877081226) (lf 1144000075715493916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 765688910721662988) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025179297) (lf 8191102048734865047574) (lf 123710025179297) (lf 123710025179297)) (lf 3342663))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 954868679756480564) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 8781397851398063046664) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857454665904) (lf 909828290939273254) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1302667) (lf 123157785698362) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786243596) (lf 1008911882130030650) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513254010252492816) (lf 6125012663782550487052) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140204310388959) (lf 8191291226307494019142) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256632915856606773254) (lf 8043555121041219354652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11363716796102272647188) (lf 1117012562409111624) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 6051225691885624573972) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 86322065875085) (lf 94563771777068) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 5534653800828964536328) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273252903) (lf 6051252716781923729434) (lf 57731273252903) (lf 57731273252903)) (lf 3293521))) (node (node (node (lf 1220741) (lf 819749699241558060) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 119852807929908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1044936277747367944) (lf 44535120453641) (lf 44535120453641)) (node (lf 16510501042) (lf 8191327237512327004198) (lf 16510501042) (lf 16510501042))) (node (node (lf 5435957257) (lf 119856096297032) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 123157785264186) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 12416458901) (lf 8486322014807327686684) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669463) (lf 1117015867118256212) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 7305649324896429572116) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 2214846491) (lf 1008908582655574060) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 6493920521460625080328) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108016365787996326) (lf 6125057710773940551712) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490139))) (node (node (node (lf 1138699) (lf 105557411659787) (lf 1138699) (lf 1138699)) (node (lf 7046733833) (lf 1008908583326662710) (lf 7046733833) (lf 7046733833)) (node (lf 7315529803) (lf 8560226073697495678984) (lf 7315529803) (lf 7315529803)) (node (lf 16712130791) (lf 7969885249331675054128) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 1035944471588290644) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 123158187802688) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 7010528436916257636364) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 50031738724379) (lf 954848888547246108) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 1117015867520909402) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 7969930269934786052116) (lf 140202833862875) (lf 140202833862875)) (lf 3162431)) (node (node (lf 14966579355) (lf 1144008871808401452) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 7674521149379438624776) (lf 175926223028272) (lf 175926223028272)) (node (lf 1949866) (lf 7305658340891777351716) (lf 1949866) (lf 1949866)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 100060390408244) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 7969732104954111623176) (lf 1630403) (lf 1630403)) (node (lf 17114718439) (lf 7969930278730879074340) (lf 17114718439) (lf 17114718439))) (node (node (lf 253969) (lf 1035927978913873974) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 1144014369366655030) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8559955859918876213260) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 1044949475108126800) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122309) (lf 136354475212811) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187619) (lf 9372062987713613070400) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007636) (lf 7969885229540465754124) (lf 136354476007636) (lf 136354476007636)) (lf 3326235)) (node (node (lf 51129505521691) (lf 9371927859933582409756) (lf 51129505521691) (lf 51129505521691)) (node (lf 846779546229620890) (lf 891789700288266252) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890896033) (lf 7969786155846221561878) (lf 123709890896033) (lf 123709890896033)) (lf 3490121))) (node (node (node (lf 2483101701) (lf 864776894657298443) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 1035933474257109044) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 828759097586614280) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 1044936279760633894) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 102260353335354) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 140204243271902) (lf 8560289158177139441734) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12282159251) (lf 9371720694350722990108) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 139653010145352) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 7305604288900155785236) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375401)) (node (node (lf 88521223348365) (lf 1144008871808237612) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216705591) (lf 6124949611188743929864) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 7305631313796454940698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 188423) (lf 94567060275244) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 123159932780596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 7969849198544423469064) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023543) (lf 7969786166841337839658) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 126452897726536) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1008926175781404730) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 7305649320498383061004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3383707)) (node (node (lf 14564139157) (lf 837755297430192156) (lf 14564139157) (lf 14564139157)) (node (lf 105015642742935) (lf 9372062998708729348180) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329564) (lf 7305658332095684329492) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3424565)) (node (node (lf 2080595991) (lf 864785691287486508) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 7674512142180183867400) (lf 140200551866543) (lf 140200551866543)) (node (lf 1108016365720617126) (lf 7969732118148251156512) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151))) (node (node (node (lf 614411) (lf 5771788299) (lf 614411) (lf 614411)) (node (lf 1333122667527831560) (lf 7822284278442500816950) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1495254456089575498) (lf 8560289124092278980616) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16577781943) (lf 8191291214212866113584) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 119856096297046) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8043735284817523802176) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 8191120057635816423436) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 1035913683047874588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 9372063002007264231514) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 8560289130689348747284) (lf 140202699612367) (lf 140202699612367)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 8486457131592242069548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 5903651732698609958920) (lf 106115691421873) (lf 106115691421873)) (node (lf 892973) (lf 7969759141945038684196) (lf 892973) (lf 892973)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 102259413696564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 6494001586253917896712) (lf 14161600707) (lf 14161600707)) (node (lf 17114718383) (lf 828759099599880230) (lf 17114718383) (lf 17114718383))) (node (node (lf 385035) (lf 102263641669690) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 1117015865104990262) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 6272568601973985820684) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 1044957171689521246) (lf 1810621) (lf 1810621))) (node (node (lf 14295408787) (lf 1117019160485757030) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 1117009263874179144) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961290) (lf 8191264172823892541452) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3473693)) (node (node (lf 10478164982626875818004) (lf 9150620974244193681436) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12685107357) (lf 101166076616740) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714698912) (lf 1044936278686892054) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 9463472261) (lf 9463472261)) (node (lf 3557138469) (lf 15032975412) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768159698950) (lf 8191147077034557440008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007667) (lf 8560145025396877279270) (lf 1007667) (lf 1007667))) (node (node (lf 7600842271574581133446) (lf 105558888153099) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1144016568389795898) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 8191048000041778364428) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 8781623070961850581072) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 1116978477548339228) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091763) (lf 981901273039814740) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 6125039689778361270292) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 121506572181645) (lf 7822239236948668891180) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405495) (lf 7969624018563054534664) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407277777095) (lf 7010510430214329516058) (lf 131407277777095) (lf 131407277777095)) (lf 3359063))) (node (node (node (lf 1237127) (lf 94563771711499) (lf 1237127) (lf 1237127)) (node (lf 3288653861) (lf 136354475212852) (lf 3288653861) (lf 3288653861)) (node (lf 12101532535098593321030) (lf 7674737322161552801800) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8121147447) (lf 1044936280029069354) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 136347495497739) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1117015865373425722) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 828753600296828940) (lf 14295916693) (lf 14295916693)) (lf 3260681)) (node (node (lf 14564139145) (lf 1008908581581832220) (lf 14564139145) (lf 14564139145)) (node (lf 7010591510958326464662) (lf 1144034160575987798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 7305703368091958116372) (lf 69825364451407) (lf 69825364451407)) (lf 3359031)) (node (node (lf 6375596055) (lf 9150449846254446313516) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 8781316786604770230280) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047274569) (lf 8560036935707285307424) (lf 7047274569) (lf 7047274569)) (lf 3457383))) (node (node (node (lf 1663115) (lf 15033524276) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 9150449851752004452406) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495254456089575436) (lf 5903624713299868942348) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 1693419988264583272) (lf 891817192172601406) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 126452897726550) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 9371900858127027437632) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215052822) (lf 7969786150348663422988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227925)) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104749883086422042) (lf 666607519493423112) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479582) (lf 6493992586751244533782) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3473729)) (node (node (lf 10625612834976808796176) (lf 1035922479141011500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 8559982879317617229832) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648378493358686254) (lf 7969786163542802956324) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 9371927868729675431980) (lf 15100813471) (lf 15100813471)) (node (lf 869299194305118384) (lf 7969714090555602108424) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2089199) (lf 936849888569327652) (lf 2089199) (lf 2089199))) (node (node (lf 95118293049477) (lf 100064618414134) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 1008922876978036790) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 828743704692031500) (lf 7449747535) (lf 7449747535)) (node (lf 136905708339416) (lf 936857586492899398) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 123159932780555) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 1144019866924793920) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 972878683977744396) (lf 66526426865737) (lf 66526426865737)) (lf 3293463)) (node (node (lf 8043492070650799079562) (lf 981870486714236956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 1044909888595886088) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212113) (lf 7305658333195195957270) (lf 123710025212113) (lf 123710025212113)) (lf 3227975))) (node (node (node (lf 1335435) (lf 15033491467) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 1116994970222805044) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 7969741112153366380552) (lf 1630279) (lf 1630279)) (node (lf 15973810384) (lf 8560081975002093977638) (lf 15973810384) (lf 15973810384))) (node (node (lf 1302673) (lf 981886979388424203) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786292772) (lf 864793387868880954) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 7453160222693544607756) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 8560262132181328658494) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 774704902646890524) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 139646433149000) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350171) (lf 8560289126291302236172) (lf 122610379350171) (lf 122610379350171)) (lf 3244321)) (node (node (lf 88521223397517) (lf 864785690750517292) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 972891876976427088) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7969930271034297679894) (lf 1892455) (lf 1892455)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1035944469373550644) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 936849886690279432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 7969930279830390702118) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 9060401224) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123788) (lf 9150539925943575281722) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 3285391)) (node (node (lf 12416376969) (lf 7822239228152575868956) (lf 12416376969) (lf 12416376969)) (node (lf 135802505339063) (lf 9150566961834990714964) (lf 135802505339063) (lf 135802505339063)) (node (lf 761885) (lf 7969714097152671875092) (lf 761885) (lf 761885)) (lf 3391789)) (node (node (lf 8117414155484147122316) (lf 837764093523214380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372703) (lf 5903624711100845686792) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941351) (lf 8560145018799807512602) (lf 135805726941351) (lf 135805726941351)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 1035922479140667403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046750217) (lf 837769591081353270) (lf 7046750217) (lf 7046750217)) (node (lf 14698537163) (lf 8560199052099731406856) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 7969849220534656024624) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 116557292945492) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 954868679756546112) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587207) (lf 8560036924712169029644) (lf 48934106587207) (lf 48934106587207)) (lf 3260685)) (node (node (lf 972878685320429704) (lf 864776896133988380) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653868811560468630) (lf 1144040757645852758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357382309134366) (lf 7969885233938512265236) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3440955)) (node (node (lf 14966595743) (lf 123156845625388) (lf 14966595743) (lf 14966595743)) (node (lf 9371806279240076607646) (lf 6493929528659879837704) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2040041) (lf 8191327234213792120864) (lf 2040041) (lf 2040041)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 9150620983040286703660) (lf 15100813469) (lf 15100813469)) (node (lf 869298094524989600) (lf 828752500516749320) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911055) (lf 7674737337554715590692) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523466) (lf 981884780365135883) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12550758563) (lf 123157516828726) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (node (lf 1040507) (lf 972888582535184458) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122323) (lf 126458870685798) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 1144037463540351040) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 7453340366678639755276) (lf 15101272277) (lf 15101272277)) (lf 3244315)) (node (node (lf 1286173) (lf 1008926173768138780) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 792710508083281932) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025113761) (lf 6494019608349008805910) (lf 123710025113761) (lf 123710025113761)) (lf 3375433))) (node (node (node (lf 7158066364012550996100) (lf 819740903148535836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 105558888153140) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 7305676339897124077576) (lf 56630151028807) (lf 56630151028807)) (node (lf 15570960560) (lf 936849888703545382) (lf 15570960560) (lf 15570960560))) (node (node (lf 1433739) (lf 1035930175722176523) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8486367067296275890234) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 6272586616372495335436) (lf 15101206735) (lf 15101206735)) (node (lf 140204310388927) (lf 8560226107782356140102) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256777031044682629126) (lf 1008900885000323100) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461588500) (lf 1144034160575987784) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 6125012668180596998164) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 103914386186389) (lf 123156845461548) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956079) (lf 5682227753418909384712) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808365639) (lf 6125039693076896153626) (lf 61029808365639) (lf 61029808365639)) (lf 3342673))) (node (node (node (lf 1351813) (lf 819749693805658123) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 15033090100) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745223) (lf 1071957875511640072) (lf 57730333745223) (lf 57730333745223)) (node (lf 991349) (lf 8560262118987189125158) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 15033491528) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 1035930175722405946) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230546) (lf 6125057699778824273932) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3449251)) (node (node (lf 14563942549) (lf 9150404801462079504412) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841255) (lf 1144037464882528340) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 2214846487) (lf 8486340038001930223660) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 828743704423596040) (lf 105015911309487) (lf 105015911309487)) (node (lf 1071984270166769830) (lf 6493992592248802672672) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3539291))) (node (node (node (lf 106507) (lf 9060286516) (lf 106507) (lf 106507)) (node (lf 7046832137) (lf 8486340043499488362550) (lf 7046832137) (lf 7046832137)) (node (lf 5436432397) (lf 8191327221019652587528) (lf 5436432397) (lf 5436432397)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1035944469373550603) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1116998268757803072) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 7305676342096147333132) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 85767678918684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1144037465285181530) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 8560226080294565445652) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)) (node (node (lf 12819095703) (lf 954857684774584364) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 7969669054559328321544) (lf 175926223028256) (lf 175926223028256)) (node (lf 15973564586) (lf 7969741127546529169444) (lf 15973564586) (lf 15973564586)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 123157516566580) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 8191093033839028895752) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 8560226089090658467876) (lf 16040911055) (lf 16040911055))) (node (node (lf 385041) (lf 1035927976698888203) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 1008926175512969270) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 8781316788803793485836) (lf 14027448519) (lf 14027448519)) (node (lf 1007709) (lf 999917876880851032) (lf 1007709) (lf 1007709))) (node (node (lf 10182836931262867980292) (lf 136354475368568) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187603) (lf 116554004594760) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 8191246158425383026700) (lf 1794139) (lf 1794139)) (lf 3375389)) (node (node (lf 15944730714125) (lf 1035951070067343388) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 999876091345354764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622460577) (lf 8560081966206000955414) (lf 123709622460577) (lf 123709622460577)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 85770967253020) (lf 1409392645) (lf 1409392645)) (node (lf 801734203301724323) (lf 1116998268757737524) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 98530627489893313900199942) (lf 7010555456314998652936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 1071957877524906022) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 105557948629003) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 981886979388538938) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (node (lf 140204243271870) (lf 8560262138778398425162) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12282224791) (lf 85766739230748) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1117019159478976584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 7674539170375017906196) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457321)) (node (node (lf 103914654638221) (lf 6863008545114027376684) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705583) (lf 6493884492663606050824) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214755541699262988326) (lf 7674566195271317061658) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749))) (node (node (node (lf 319495) (lf 94562832187403) (lf 319495) (lf 319495)) (node (lf 1035927981061849222) (lf 1117012562409111604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 8191210127429340741640) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523817079) (lf 8560081977201117233194) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 126450682888203) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 9150566947541339553850) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262711230484) (lf 7969732107153134878732) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3178761)) (node (node (lf 12416458889) (lf 7822257242551085383708) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322663) (lf 123159932780630) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 7674593213570546450452) (lf 1826911) (lf 1826911)) (lf 3473717)) (node (node (lf 4228112411) (lf 7822284272944942678060) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866527) (lf 7969660047360073564168) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 6494001599448057430048) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 1155211) (lf 119852807651339) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 864791189785149494) (lf 1400875) (lf 1400875)) (node (lf 1495245659191197708) (lf 8781695088973470040072) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1144050661371723958) (lf 8191327243009885143088) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10134659219) (lf 15033491542) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1008922877649125440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 8560054939110678544396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326223)) (node (node (lf 102815008792731) (lf 1116978477548503068) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909034) (lf 1117019166458445926) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612319) (lf 8560009908611962896406) (lf 140202699612319) (lf 140202699612319)) (lf 3375425)) (node (node (lf 1318945) (lf 9371900847131911159852) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 7305604282303086018568) (lf 106115691421857) (lf 106115691421857)) (node (lf 1957999) (lf 828759099465662500) (lf 1957999) (lf 1957999)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 954865381221548084) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 828753600028393480) (lf 14161633475) (lf 14161633475)) (node (lf 16040927441) (lf 7010555472807673069606) (lf 16040927441) (lf 16040927441))) (node (node (lf 647215) (lf 102259413696523) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1144037462869262390) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 6493929530858903093260) (lf 14966972619) (lf 14966972619)) (node (lf 1802428) (lf 1071984267011932264) (lf 1802428) (lf 1802428))) (node (node (lf 10537312389) (lf 1117019159478976523) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 1144030862041055304) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961242) (lf 8560199054298754662412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490077)) (node (node (lf 10478164982626875817996) (lf 9371981903129110954012) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559213) (lf 101166210785318) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 8191210135125922136086) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 123155772399644) (lf 10000343173) (lf 10000343173)) (node (lf 3557072901) (lf 136347495497780) (lf 3557072901) (lf 3557072901)) (node (lf 113263053914246) (lf 8560081958509419560968) (lf 113263053914246) (lf 113263053914246)) (node (lf 811091) (lf 7674737338654227218470) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 981890277923356683) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 954865381355978810) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151123) (lf 8781343810401557757964) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 8560289168072744091736) (lf 3187075) (lf 3187075))) (node (node (lf 14563860629) (lf 1144000075715215388) (lf 14563860629) (lf 14563860629)) (node (lf 101717107957927) (lf 123159530094676) (lf 101717107957927) (lf 101717107957927)) (node (lf 761947) (lf 828750302298767380) (lf 761947) (lf 761947)) (lf 3260715)) (node (node (lf 6936696433977169445004) (lf 1008906383632285740) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691405487) (lf 8190984947447971807240) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777063) (lf 909828290133966874) (lf 131407277777063) (lf 131407277777063)) (lf 3490135))) (node (node (node (lf 1368199) (lf 981879282806915083) (lf 1368199) (lf 1368199)) (node (lf 2617548809) (lf 139653010145332) (lf 2617548809) (lf 2617548809)) (node (lf 12101532535098123534344) (lf 7969885227341442498568) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8523800679) (lf 855785096081817648) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 139646433034247) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1144037463137697850) (lf 7449468967) (lf 7449468967)) (node (lf 14832836821) (lf 7305658327697637818380) (lf 14832836821) (lf 14832836821)) (lf 3326217)) (node (node (lf 828750302433935496) (lf 9150422815860589019164) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 126458870415446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364418639) (lf 7969786154746709934100) (lf 69825364418639) (lf 69825364418639)) (lf 3408183)) (node (node (lf 6375858207) (lf 9371810775139363586092) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751548590) (lf 5682272789415183171592) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8121032777) (lf 8560081971703559094304) (lf 8121032777) (lf 8121032777)) (lf 3162479))) (node (node (node (lf 1155085) (lf 126450682724363) (lf 1155085) (lf 1155085)) (node (lf 10994520702001000833034) (lf 100061330079798) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 909831590682116158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 126450683002891) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 981890277923536960) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 8560081960708442816524) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 120409073885339) (lf 1008922875233206300) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 666607519896076296) (lf 105016045559979) (lf 105016045559979)) (node (lf 9371954918371161129118) (lf 828752501456273430) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522881)) (node (node (lf 1297071879269629968) (lf 1116987273641639980) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115557171377) (lf 6051252706886319079432) (lf 106115557171377) (lf 106115557171377)) (node (lf 1648386740299874350) (lf 8560081973902582349860) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p34292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111e03084468e231c4414050338b1a3eb60f385809f030e6c1c9473f8c0e1aea388c73f0e211dc63eb87708f3b1a7420347338eea1e72385c8030e151bb67c0824c8d93004c36487328d7f033c03a8fad0d7e1bb2818c0ed025940be03c81ed12a540b607c802ea057078c05e5029826a0422813c0a70156160a379c73b0501028637980a09f5b12047d64fff81ce125c05e495381ce250624c80bc8e0725041d689528de3014c05080530de21fcc3818fff025940961f581f8a04701cc7d750218f061b5a366c05300ea1b34806501f8e1a1e12222c05f0b8a11127eacfd503fd40762098464a037039c80c4799900a1e6280cc07b05c602f280bc30901793e5e0508f97025d1e1e05086ed0de2200c3f986d70f0e019c00384369df33be4256501580be0b9405e501383ae01c4809500980a64022809c0f5066a3eba37ac0a10dea40463eb87e70c014036240805308264032807c053201b113421c500b8b2e12ca804c00700cd1bde37b80a0a00f1a8c1dd500580a604ba801c3e9061940061d481f89fff0cc41294ffd8dda02823b7c76f01411fbe40587ef0c893fee183840a8edf1bcc3f2876e9f0f02847c381fe9ff30a4c1864ff79f321c3a3a0c7d70e811e363ba878c9feb011c15b8ff3845a0912377c6ef01413e3e1ba80a11f1e05ba77bc0a1095a3bdc3764ff185d2189a7f7cfcf07e13fb606c830c9fd70c1c1634f9584563e527f4c0530182020c03386db0dc93f9e07a812c84f70dd413d4f7980be3de27f2c1eb1fc70b9c1f14fe180e609ea7efcfc504e21cdc3fe4fc58c9e3f127eec2fd07e13f6e1d583ec9fb320643b2c80b0ec93f5e02980c9039e07e40968fd59f321c9a39fc7e50e7d3f4e27f859a887f018424b8415087d1ba63a087d70dd13f4606c82bd06193ea603b80d9057a3ea27e7c7f90ef51b263eb86c89f9b0b941294fcb8cfa3f2634d87f7101620227e3c7570e6f1fac39b46d18da21ee27bcc2e51ef13f1632b867c9f8720643e3c80b0f8d3f0632e867d066e09941f64fbf9f321cf23fcc7fb0ff13ef637a80a08f67202c3d94fbb8ca60c4c1954f5987da1d8e7ac87629f730c4c1944fb783d60f9a40ac817102a3d8a7dac49b01793eae32983131f553e3613e873b81423e3439d473990061ce27d9c2250b620932397c7f30e5d3ec639386db8fe61b6a7d7c05501423e5c0994fad81a602827d5c3291e9e0de2371c8170ec5023603b808c8dab201437146a98daa1aa27d4c04701113e9e402873a8d9b1e3405086cd0ded3e9637880a09f471fcc3c34fa1882613c421e4f9f80823bea7cec07d092a02f27cdcf9701411b1e36380a09f331fcc3814f978e061fcc37846c78d8e1bca3a7c0a10dea0bfc365c6cb0e9d1bfe40186fe9eff02847bf86d69f2b0bc402f834304a51c163f287108d8f1b1c382812c9f2701dc0454f9183aa04b2386c8050e191e0e40187829f1f1c347c6c8050ddd3e2e1fe83e28f371c443f2879a8d7f1afc7c4c72303f53e1e7bf8722831301e40c44f85814e0c32398c7050fca1cc237dc8050df53e0e36587329f031ccc05086cb0de9063603c80ff03193dfe40186ec9efb029c05483e69ef7017c1788f798456094a7bbc5570b393dd632b86a71ee73b6433d4f7180c210542214f6f803a3db601682449ed7010c7764f698d4e1b5640a86d5100f201c34d4edb80f206321f0c6571db50f7e1f080b707bd1d8630686b68da71b4c3b04f4f9e9e1d8a7b3c2330c991b4636887fe9ecb19642ec867a9ec7195c7a94f439e861d8a7b0c7f70ea7202c3a946cf8ff21b3c3bd83ec9ebf039410e4f5d8cca10c427b4f5b9e2600ba7acc6d50eed3d5e33186a89eab1ddc3aec8170eb93d4e34786a89ea320547a7c8170ea13c5619587558d363c543aa467f8c9e19fa7a6c24b066d3d2e38d87b58ff61ed23e2c7c5102e1c5a7a4c66b0d6d3d1e3d88f45902e1f127a1c8170fe93d062f286869e7f038c1864f3d89ee1ec43dec8170f793cee38d8f398ff61d5279bc40b06070c2c18180bc9e6b0e8434f4f3385da0a42798c663075a0cda797c6510a0212dc2674f2d803200ac2124f2b845e08b41ca4f29845a0ad41484f2787860e4277ac41b1de93c967928c690896317a792c45518da113c62e4f2387360e52790c0a7015615ea3b6c8030ed93c7e1cf869e88ab11542248c629e3b018421f4001800e00140008483089213b421b812f1e371e2478cc7e50e0911062208f178b82193278ac7fb10193c4e117864c9e23018424e843e9e1f19ac2bc4f0d8c4e18bc1748f0b894e02f2784c4991e0f079c2bd4f0580560492781c0a501620872780c66b0d153bfe05b821c9dfb016c06f806a9df7016c0354ef98f063bde40187a89deb01f424e846a9de7165434f4ef18b0e1a7a775c07d082e3baa777c4970afb018420a84408af315f405c85789ddb016c070806a9dd712542354ee9892e10fa773c69b07da202440587789dcb0e8c34f4ee38d361f1440b88069dc308c41484edf8d2214fc2fa82a71dbb1a6c3a587eb101d3b6e33e86a71db31fd476bc81710293b563238ed386da144c3454ed1820e061a767c64f0cba19fa261c4c3098a00ba766c64f0cfe18e41944ecb8d260c641d483769d9308c4175825a9d8f2c042828aec9d8b2a3c2828a829d87092c138467b8c9e19ea760c43108b9) (ReplayFast.packedGroup 6 0x1a7c1d0839d21e2230c1d488aea22b1d9c3fc8ecf09fe444e09084e4a22319ac48f86730caa244488791070c0e1cfc34f85ed074e0e841ce82ed21e20f743b382030ff23f4c33f510f80e201d42ab856d121223fc25e8522a21b1da443f88450e3e442e08981a0a21301c403a8521097a23fa883c07100ea14ec2a4854f1212435c4775105874e0fba881c6e30e2d440614485eca1ff17d443350fd8d3618cc33f50fb847a0aaa87ccfc90cf543de34f90f5873a22ba879c289071d43c60388073073a0dec45750ef878643a2876c3070c5543ae1d390e98c0e1ada873c8af21cb21fc871c31306f943867e4867ea1bf1ac41c850dd822621fa86dc7b5099d436624c84b10179435e25c85209f6f0bb41c58fb68e3b1e9438e50d580ee035c05e50d380320912839c1f920e6020a868c0491f250eee1ba83ba9283079c07289409e370154278848b1e3604ca867c03700aa030c86688050dfe1b82866c19901050ee616983eb0771432e16983eb1f7a1dc41dc50c98aa20722863d02100cd431603c85710ada02f400f8186a18707a407f8184a18314b476850bf8b5217f285ec08320e607ea85dc0df2173010c77d50b783b60cd409650b581f207840d28184a167012404650b18a2e15ea857c4990b0142b615f869ea157154c34f50a98ce61ad220ec41d0c993e3e03982d91f1d429e03982d906ea1bca852c7310259428e7ab84248807100c34f50a19f7e0a0284fc2e701c60ff4186509d890a1f6a84dc05d03de02f284cc3ff0d3d425e22b8067212b1b7c3d784ac9eab3d541f65093808a0232848c61b0d693e2637f8f88a11f181c2f7507f87c60f941ce907ea0570174815508d85b63e92845c0bb096542260718ef30965421e00a8f92a10b07cc1ee5083808a3e4a840c3e520ff0c741ca507d878202f283dc2e703e6254a785c1f31e1541e630480bca0ef03dc09c5075809e109281cc1ef00ba40e2839c6d50e4941c61ac83510c9941be25184469e170bd4785506d894615f2835c41520d3128c78e46e9806203043745067819e066401b905aa0cb0c4c1bb50638fe241863d2847aa0bf0cc41ee505d9a2616b468f505b852e1ba282cc3290ea61de41f650578b7a111a82ac12f00273c640095053892e12ca160c2c10d3d414620a8f1ca09f1054212504d8fd6045a825c12f0dfe1be2824c4f10265411e3ed8f88a08b063c092504380420912820c37307b940c60238f92a03b00f47c95013808e035c160900f836e0222802c6b305ea0f927ffc0d701193ff60de869e9fd3126425946458f7e19127d9c3e906e13eae06d8f929f43036c04646e981061ba413e4f758efe0fba7abc4190c993c960db81b90d3d0d9607284b2836b12e4267408b808a06d4045435d86ba19241b246f180be1bc22aec1df0ab915660ef85588d531a3c354444180c21102782c04d1e091b3624486cc8e230b64388427b80e609ea763c4850959205e03a901c90270b74809481180b23eca245c48b1f41203e0378fe887c31a3c1f0480b8bae3c92404cec7161920160e7903080d70184035480380c23ffa3fdc1cf20091fce241900e8fd71a4c7d547e9809609123f3c68f1ee91f963478f5688ab115c22a406780a6019a291c6910a451476348851c82df01c40b7427d80e609f20b8c07102e105d603881748873016421c408380de020a21bc059086d10f602c843c8877016421d417380e205ca126c057049904ce02a8132825f0154097413180aa04c2096c05502590cb6329832c8657194c195432f8ca60cba269c65109a5135e32884d689ab194426a44d18ca21342194c65306510a06039828088cb01d4232467d8c9e19f2352c68f0d490dde34983768a431a44290451f8d22147a1bec69306f90dee349837a86f31a4c1bc46818c9e1a02267c651099d1a9e34786a68d571a3c355427f80e609fa3c8c7fb0f211f7e40588088f43202c3d0474790161d1a38cc80b0e311b0e3f986c28dfb1fcc37e47db90063ff235ec8030d791e5e40187de8f03200c3cb477f8f021dfa3b5c7810ed51d6e3c0875a8e431e0439047cd8fb61f323dfc7db0f7d1ee63ed87b88f2b1f6c3ca471f8fb61c7a3eec7eb0fb91e963f587a48f271fac3c946c5902e1b123bac7750fd11f663ba87d88f5f1dd43d747d78fae1f9a3eac7e50fa91f0e3f287c28e531f9439446c1900a1b0234dc8130d352036408869a9013202434d47f1901e1a6a3f6c80d0d3519163f886448d8b1fb432240138d8a004a361c6c300251b0636080128d7b1af4009503f86ea075c16c83b89f2303d402a8f90a06f073481b503d892e11127e6c05f1f993ee63298fb89e6701ec7994f2980f63ca2774c0611dd111ae03e846a812301dc048425380be094a12dc05f04b5095e02f825684ab017c12a425980be0962148c07b05213b8603d8ee08273017409c408980ee0222047c077011d3b4603c8ed0830f01e40c3418580f206120c5c0790315110e03084429e8319b47a04f1188363c4277ec0411df940ee0708f9e9d93017c764503985ea3ed281bc07101de06440b750358eae1d2e3f5874a83830e7c16141bf83821a740df471180e6075c1ba871102dd3f9e01e80d51df53c260eb8057066a3f9a3b7c58f1e110bfe1f582fe811701dc06b808a8abb15647d781330aba1c1c3b883ba8ab3156c2ac876f0775)) (q (ReplayFast.packedGroup 6 0x39928cac3a70ec319c43b04ceb853e33aa8c9c219081d46461d090aaa31f17dc353518d8c0a18a2698cd3f1a62064c643518b86561d6c400867ea3130c4419551878a921a7a8c2c7d71f79460e69d819318fd46063aa8fb8a2ff1fdc3a98fb8a2fb12e4268517580fa01e42a59174a2f713448bcc32b22ef1d6c3dd5175898214e28b4c017004e09127f5cfeb1e3d423e369867c9fd71a7403b807b1fd5350634987de9a6701f403d908e998f34cc8b48d41032e331a6d9c7650ebd34ce6998db2a2d71d6c8b546d38da620028b9c07d00f617c28b8c20d081132e60cc8191197145be40684cea2db181c315516b900219f2699cd33033232ca8b4c19103263222666c1971999459e175823104a918fe17291608c6b18d431f84f6a2cb08d4326516380e60b3c7de5161845609528afcfa107463e4a8aec1b1057202428adc0e3080a0c328acc5b10875455e07a8f96a2ab09bc71a5153819603346fd515181b20acc046514f83d60e2c0c2514d8cbe1a9a8a5c0e32293079405e514781c6079c05e5145894a15f28a1c2e3055e45061168290886b03d40ea80550dde3e947d786c10e5e10d4126513f9a1600dc6b14815902a1fd2863d0c7086d3f0e7e1851ea27b11ac2f9513b81ca035c647513983aa03d40b7513785ce0c3289ac07b05da02f2899ceeb191944c607680f518f544be0828eda9f2f01547cb4ff781da065c0ea816f1fee04ba890c04f005d447633a864ca21b0b3c111829504f9441e24885a9087143fe05d80ab04aa006c77d50fb83d203fc09c4845893a21127cdc1cf1f3604c287bc1eb07160bb41ee50f587163cca872c7b309ad1c762a3808108fa1c740d050dd81b202327e9cf390ef5248e1de831d071d247e1258e289213144c2a8859a91df19bc46bc5e70d11230e07c818488f3230c890891f0a2211e244bc54d0d3d21fe1778f2890cf143489448458836111a414c5e70d0d11e644b806f00e6230c271882908f2151c422887f1dca219c46b874521f5235e37190f688f301bc03a8897118620a423d87a508f2248c347887f0ca61fc2414c04d2242247c414806d0bea219c47f84210482047401748c391ae01d403788ef1186150c88e847b0bea219c484869e9dab0124488c417084923fe2f385a4912f225c47788c30a861a7c47f90ff121301c40378fd30746443247fc8d7112e23bc461869f0a86194447f84b70a022424268865108f2248c347869b0ed6439486e8844921311e4491868f101b1ee440648c38a76244488385490aa21f2448488450f6a12e486e84d4912f225c2a78910912f44a448484791246139487a88ff0f9a19842ad881d0c8e448448f89111daa1a2c44b836f11860eb47a951298a96130427250f588f2248c0388075096a130489489088a47156c29150e5a1ca43d2895c3ab06f5448689587f70f8e24448838765225e151c890512fa2561fdc89787c71222441c34f512f8eca11e4491864f0d1e3f4c87f87dea25711e4491865711ae44ac33f512d8b4a013c20c8424a257141447f51298a46156c47f51278ece3ce47dd51258aa24452891c2891e45439e28190e709a1448642290f7a1ca43da88ac39d0d3d4396038807321c944461d38390a21f15340bf8534a1cf1ee43ff867ea1b7195c33f501785da0f8a457c32b0c7219fa3e5c4c10a6511e648887cb121215242b684790f9e1dac03880730c221cfc3038535074e0dec457838b0bd93f4e03880730736439a3e5c6070f953b8e18090168f9724447e9857308f21a44414806d0a7e436c3e5866b0d3e247c3278ee30bea219c2f68283056243c686c862a8f971adc1d389110ae215cc23c87cb0f9e1dac3a5882900da01c4037807306f622bc1ea90d9017a18ac18482f921e1436e48888ff0ae215cc23c87cb0e961f243fc882900da01bc039854f0b0e23bc31582f921b61adc17380bd061243c643382a98bea0aa286dc6730cd6225c48f85031d9d3f4e23c87c912223f4c29d854f11de12e430386b50cd623fc48f850321b53f4e30384790f9e1dac39087c90ff22444038806f0d6a1aec339866b074e1a7c44b891f21e221142a0819f1d9e07dc7e9510987361a7a23cc911221e11e4308c647222911e6038807508f223bc86b86111211435e29e90d68c2344244228911221e441c414806d0a6a05e430891110d6918463098611017a084488fc4b10b39442623c88ef00ea01bc2a291090952235c23b911d8f461ed479788fea2132444883910f08f223bc2a2807100de16742cc81f709fe067c884871b0d721fe4339866b112e3b3c48f51158c0e1ad2884c3a71222441c887847911de151488489090a6a01c403780730d3e067c1c08717115e1b8c1bd44799222443c88384790d720e9c34f91150b3a16640fb83f709fe143446188ff123e446632d867f222f3f3c1f75115a22a2114488910f08f21ad430886130d72441c414806d096202f40f585470a6a442448451159222443c23c86b50c22184c35c83a7220e20a403682110b36167428684b1123e1a7c05e90f107b6445444b42118422080c05e44798cd6247c339889711fe24448879107222e211488c911b08f2235c3d185050ff23b3a88dc50f0b3144664889107221e1a7c34c9109121214d433985f510ce181c39f85ed1e3e0e6c0f5828307b911e603a806f0952151c23c5117a22a) (q (ReplayFast.packedGroup 6 0x113402f891d243e017402d858b0b1e058248ecd7111db008c00a88278a1e1092362c52f239d08a611482270d891bb65eb844917a910b602d8bd900ba2f0c5e7842d178e056c5eb844909da2f542c788f6885b016c02f8bcb17b201745e18bcf00c201440fb81cf02c213fc21685850b16144c2878bd51b3e120c22580d10b462f2434f822111da2f742d882df104e17543388675182e2f4419a88210dd923b602d805d03ee05842c58bd50a1e367c068844b0906144c27f8bc311da10c42f0882691db17dc02d805f179601745e18b7d00a22094480921917a20f843598902904f247447688fd09de13d426987ef8da219ea216c4ff00ba016c5e181cf16fe017c5e58bd916fa02d4058806100a2174c41388f70b0215ec4898515086213bc27a842d0982243c33891d517aa112c068867b0fee19342ea830f0d661fbc5e8822905ba0cd4376522d8f123e8c78c8fa5001204ba8fdd1fb18551e563ca87fe8f331e64396522b80be168c914d22904be09a472386251c4548a66f78e1504c618946fe522584c639b275fc451244a3afa913c753065d489605a80b1244747742c0522180be487e6ab85a31a9f097c6a7521da43a116c2288e8ca43b3a242298e989b6b174c6da51d7a3c6475a843c06100be38ac1338e610c4a3a326dac4e10a2933260529086996b32d46da8197199132d60cc81911969486e32b86a4857f0afc1865219866a0b747cd521780be018402d8c2305be0b7463286b318a1477633891dca42b136428a521383aa455a60bc0b30162305a901c05f00b6309c0288c731c920b7c37a489580be016c613805d17de19cc35686710d62392444a8c54982f0fcc1f24bf58fee2f163a983289763017c02d8c29182e097461e4baf975e2f1c5d5819317892ebe5d78bb1032e2fd25d7c19903222eba8f3c8251f2d174e2f385d29d6b018402d8c45089631326cfc06100b62f6c2258bd29b37018402e805b17e6112c5f545d38ba6233c75a920306da367c6cd88f723ba478648791e123cd367e2e988cf1b3e3ad2901d2030ba548463358688a41307dc0af51f9873a47e2901c6890cda366c75a88d52406017c9048e32a41f0e7c183840ea41b23140898836a41717949054895866a2252904c5ad1d39481e337836b0d113ad6030805b240e3ad422c8c60a40f11342258c749d63018402d8c6f089a3ac28efc4b7099d416618890589af313b46bc4ead80c2017c02d8c231ceb37b41348e2091af018402f805b0892115c6114829919e140447b45d391ae174c4144e6f84ba097c61d48299b3620a2724c06100b631cc2d88c5e9b3f02d405885809b3702d4058920698d7017402d8be304ba2f9a46bc5d311ae017c7268eb918d62fc413382631b1b3afc3128e7691af174c6358bf11b36018402f805d1b3e36346d1845106da221c7a088d69b3f018463584ed1d5a174c5f8805f00c2390c13382631d6a18947374bf180c2017402d8c6f17e213b46304c6b9b3602cc0588c6b1c92367c1b7836d07ca477c4454d9f8ba6366c6358e491b3e0dac445824b1e8223f26cfc05d18d6240c6cd80b3016222ec73a836d07ca222c1d68d9e9ceb22ec6cd8c6b1c920cce1b6888b10e6098c12f833506664162724c903016602c402f836f06da22ec1f2888b075a38ea635c5d300be19ac35a868718d6187c7244c6b8ba619ac63586870d6a098c310866b0ba61a1c35a861f1ce931ae33585d30d0e1ad402d861f18d5366e2e9805b2412312c2e9920900ba018474b8e8b1b36114427688c6a41723f4125888aa41302d4058868b240f19ac2c051e9849a1cc409951df80ba016c5f8833518ad174e2f385d30d060db48ef91db121d477e2d391df23d1174e05885d3016a160490186890cda233c4879205886223da901c0611d1548061d687e523ff0fb48fec77f103d47ee12e8c3ea3f315340bf81c2a3ef099c71f51f584ca30328f9cc0104ca300a8f8c26704de375a8f7c2af061935861cc840a979b35845e682671aa147b68bb8fbaa3d7017c02e83d3063a0d9a8ebc05f00b6307c8eb8e1ca3c7098c12f8df691af092c46a45d391ae19ac030805f0d0a0db48f185d323d3243c47b88cf23cf018402f85dd086239128f2c7b3099d478e8ee91e1921e477e1258890a3bb018402f85d38c1a174a8edc06100be17428ecc25f1c093986030805b188a098c73048d78cd6235a8ebc2691bd5475605a80a50965474e36e8789089a402421b51d18bd2172a1dcc1d10771377e25284469bbb377c1318ddca39f105c23551cd8ce61ada8e5c52d1db5472628d8174a00f077c1709006a38f075407a8132a38b01540ee8fbca38702940518417009a00ba8e0c2d7049946fe0818138a37b06b446151bb8a2e063c1b9816d03122fe23a1c27d0e861dd42fe5185a30a17f28dcc1af118546de1d181c5219203e476d49238732248a8dac05d00b608640b051b380be095401380bca3631f3428f419f8f8a067a8d7c3990d3d46b630686710d6946ae32c867aa2f718dc31c917aa35315442ce51a78ce60f2435c50b58982163c2cb8535216a44a28d2c1e52269468e32b867aa127424c0e1487f8be221fc2f549118b4a013c48851a1850617b23d2c5f501021fc43d2847ca33f143c894519d809202428c0c6532301466e3f691999e720ca28cbc5110d15397672e8d0b052e) (ReplayFast.packedGroup 6 0x216c5e888d69053155c5eb8895105213a427188e6912b20bc02f8895089a391c60bc5a304be38525ebc14d0b3d1fa621685570fd22f5c60b8d5d1ab2166444a4d599aba155c2748d589abb018402d855700ba317c5f584eb1ab3166447b4c1780c2305c46b8d5908ae098c7354d5980c2489446b4c1780be11442268e4717bb098c7394bd7885a35743f48bd7182e47542288d5917ba098c6af4d598aae017c8ec8d589abb10b460b91d50aae018402f8d5d23b235526aec42d0fd2305c8ea855700c2359c8ec8d5c9acf098c5eb4c778cfa3d841954c1797ae1fa402f8c171c62098c7314c1780c2017c2288e611c552f5e216806100b62f5c6228c4909d2113c626805f00b6307c0308c450c3e305c6274bd7a3aa10b45eb8bdd8aae47625ebc42d00c2017402d8bd317862f5c278844f17b6016c02f8bcb00c22f4c30f8bdd182f178463b4bc992020db4905484d8d3e10042cd47e980c2016c3f486ed109a2f4c5eb844f0c4a2f6a426c7e90dda213422984510c4a35ca426c6ed00c2359c22d86251ad51bb603086ed109a359c22b8d64909b11442268d6c8ddb018402d86ed17a51fa6216855700421a7c42685990fd22f2442d8e1911292f2602f8bc90e9e11442269228979301845e488d6909b01844268c170aae02d4052814d0b3612ca63bc5b111f921362ab806100ba016c63b814d0b361894311884d00be01842e7805d00b638645f78c271c9213c447e4e1989d223da63bc06100b63114624844f0c4a3132421c061108631dc2288db5889a3a4a63bce891883115c743482f80c2016c3a7880b105e1124636474f88a21d3a44ac05d00b62fbc432c4f111ed216e030805d00b6213662f8beb09d623da417c06100b6202c638474f889a114c75d442d885a22546da874f105e11342289205109a216c228920508a6219434f4c178c4a4872432c05f00421fa43128e1904be393a42dc85b1d2521366da874f105e1144229805f109a393c1318e78909b36d43a7882f08a2017c4268e230b46097c6fe484d9b6a1d3c417845100be21342d182691bdd2136131874e905f10b444a8db50e9e0184417884d08ae2194743484d80c22194744482f9b6a1d3c030805f105e390463b82671d651fa615d87e8905f22542168db51882163c02e805b02ce1d3c22d8895085a36d46208587014a0184011801518ee3ae434f842522be048468c882f182e3a82417c05d00c2369402f8e45066a098c417825f1ce2020470982bb1099305e1f98c1722ae0dc275cc06100be39141318e7100c2017c72280b3014a0da4186869f0576363612f8e1298ef1d3c63b85a318cd31de312806100be38842d18c6b84be37e2633c2f904c63ab2620c06124323a2a61fcd8d1d711d3e6da8895085a1d3c4328842980f20547e24865a40a216e0a685a09087018402d8c4518921124623474f885a22546da921f00ba016c2c78167112a10b46da921f0b1e161c058806100be016c011801f002a301c3a785d7089e308c6028b7d084a2ee4778885b0c46173c63285ab0242210c040819310ca2fdc616c39b0309216e02d806100be308c2eb826524451d3e2c3874f00be016c5be8bb5178218942d18bb704ba2eca3a7cc070b1e018402f805d00b60144037885b184630ac5f28c010c4a187c27681cf0186307461685a305aa12442f38c0b1f360a7c1988fb30e9d216e603806100b6216c63185a30c4a30ce6088c1b84ba30e242dcef100de163c02e805b00a2306c5f98c0909da073c061885b0c4631dc16f84910b623d0242dc05b0b1e3024061805d17e613b43148c3f1882319c619829710b5319e059802105220e142f48c669883016c2c78c0900ba2fcc27680b107360e8c8dc8bfd032620e260dc5a30c4a187c2f08c6b09da23f402d85b11882097460d4f419f2e48b4008843c980f016c2c38b7d177a017c6138c0718e2168c3128c1504ba30ea603c5870d3e163c02d8c0700be309c0308c5f0162175c2d6922b1e3e0e6c1d191b917f6064c42191db1e8219d41b8522b8bae02cc052922f24560c34911522f80be016c1328c2696fb029400a8b7ca447018402d9222a2af19ac3434c6780be017402d844f17e630ac6048c6717fa13b416881cf00ea12248ab522b80c2016c77883ff244730fc61c844f187548868b59188a43f016c6259219a3b24816011801509c610928ecc14d0b3545f60bf90e5863a0e4275fc67323d5381e29e917c9b6b23b444a4d7580c2017c22684591d1a35c671585a323b135360118015084922562168db511292f6612f8e06912b2f6444a844d08a61144902890f24563afa44acbd9016a02c402d8d4d18de48144878581112a018402f860d0ba935a61d1886097b3174c4898bd9085935362e98d4d12252f665ec8d4d8a0a23da5ecc0b5014a12cc0118015084a138446b806100b6317c5e8c91d0b462f2612f8bc891af018402f8e4111ae38fa5e4ce1108ae383a48ec91d08ae1164759491d9d56116c757442d80c2017c02d842d1aaa2f4c48e8d6508b235ac5e3c5a304be35325bfd0e50fed2df68af869e923b10b448e805b00c22f4c02f8d550c4a098c6ae491d80b601845e98d69016a02c46b5845b1ace162c2e989130bb2488c487442d816a0294216844d08a6114448e8d731ade35d42c584b2923b10b448e91d5089a488248ec42d08a2)))) (q (q (ReplayFast.packedGroup 6 0x8c00a921d104e12ca5e1c861016a0294805805b085a042c3f4c05d02c91bb60ee840189e204ba15fc7e90802018437682bf016a02945e18e8d08b2402c7434bc380c21bb4200805f1ae1235e26f869e8fd310b402e86ed00b6042c0b246ed857e100421680610fd22f6446b8e6d08b639c42d186ec91af2f6421688d70801146628c81708df3029401180151f2610940c786f891af018402f88d71786116c633c2631c892f0e030805f178531964858eea91af319413188d698cb042c0118015084a187c8948c339dd617aa616c29f01052f660ad82be97ab07740964bc384c639023f4c061021602d43f4815b123a42242d282bb11611fa6310815b016a008c00a8425225211ac2f542bf88020afc3f44b7d814a005404647e980c2017c6ed825f04ce374c2d18de28df3133408c42bf857e10b4085805d00b6058422ec7e90d3d0afe22e869d057e23b42d042bf90c21be4216810b00c20afc0df8cb5107d0afe34e840117861bb484c82be8df31004030805f0dfa1be466f8b7d04c633ea5bec05f00c2337c34e80b3014a4264186825f05763352430c42d0216211e02e805b02bd1be621681990dfa1be42008033039e032405980a5217a20fc14983a1061a22c437646f9885a018402e8d990df2329237ec0b1014a007c00a81b1185a022237cc0b300c201740108199107e0e741d1829110c2364c14b829b0df1117622e81cf00ba01840e98da3085a016c08591d50b16058222ec0b5014a117425946f98d3a018445888651bf10afe05980a5057d1bb6633806117a9117621686ed08ba016c085805d02c216445be445d885a12a4085805d00b61bf486486f902c213fc2898839108e196c2ef867b0ffa1e4c22e46fd880210b406480330e4a1b54030869d0dfa4334149908710ca22c46338bd598d63ab2458c0152085219605980a521320c3237ec06100be337c131826719f6189468c46ed880210b406480b301620294030801f03f607fc0c7819907d21bb465a81850df20e6c1c08d0d07d60c3467d46f98162063c00f8061085a1bb465a9187030d1bb60c78cc88803018402d842d00ba31145f580ed08021be462f86fd180a073c0978f990e4e21943768c5d0b222f5406188b097ab164402d806100ba2fac0e781fb033222c65be8bb88ddb016c030805d17d6073c076812f1f321c9c052801501a21bb2432c05b00c201745f5842d188a100437e8c05039e03b40978f990e4e475462e80d103f6063c0cc8bb900b60184052801501120a4c4588865185d22c6068805b00c201745f581cf01da04bc7cc87270e023e9c02f8c230162007c16b82251fc20dcc0fd818503222fda432c0a5002a022402f806100b6308c43282b3186521960528015056e0222387c6a107c91bf6030805b0df2056c62f46f98046005437c84cd08491be602d8061021613cc37c8bb9014a00547c9805b00c2017437c8bb909fe042c79281608df3016c030805d17d603b437c8bf703aa412c45846f9806e016c030805d17d603b402f8c23016602c400f81871db6063c08c86f90dfa1bfc37290b7025e314404a81cf0716020c6028c2f05260a5c8ad8c3889e713fc89488e6880310b402d806100ba2fac622810b00460054279886518ba2f5462f84eb0a0a1404630885b0b4234fc2008c510e1e2fdc5ec890ba2521092387c05b00c201745f580ed00be308c85b87010df61c3c7d382dd014a00544588bb92026022415c8c11052630bc110827a916300dc0cb81188e1f016c030805d17d603b40c781b7023200dc5dc44019aaa100402d806100ba2fac07680b3016201446a78bf700e21c3c1ee83e3066215b490b86b318ca22c424381b70d8e031c5dc48b186da242c423816d11611c3e02d806100ba2fac07680a5002a0dcc1cd808d177200dc0cb913902321bf43874d4f8162007c6a74d5580b6018402e8beb0162007c0ed81d518a22fdc6a7c1a90702061269fc69f10b7008c00a885a97ab23b42794bc3802a0084160824490cb13cc216810b004600544138865112b016c02e816090cb016c030805d17d6163c2cb8c6109d6317a376c1fb031e06647c98bb889e7016c0308c4500ba2fac3768c5f09e61a14341836d23b64782279c05b00c201745f586ed10ca13cc48985df0f292196030805b00ba2fac37680b5016231842e985811226196c3ca85d70bb2477448747958cf61e5422f46ed89d614142e98912885b1bb421680b5014a008c00a8895084a13844328bc3089a114c6b7850f09652f0e02d8023002a109427080b5014a01745e18d9f17b613c45ea84b30a1a177c48048658dda008c00a842509c2225421680b5014a017402d85a30a1e12cc69f8865178534fe02f844d1a9e355a5e3c0b3014a4264856830c912b018469f88951aca018402d8bd308b235ac02f8bc71aa935660d38f92912b22540aa86ec9a7f1bb447691d497b302c400f8edb17af0e740c348958046005444a842497a31d6c1974895912a1bb42708bd11a7e165c8ea4bd180ba016c904489580b6017c5e88895188e38bc2298bcf9d2a168c5ec4895885a2f4444a805b0dda155c2268bcf029e167402d805d10ca2fa25e8c0611d0e016c0308d751889225637687e98046005426f84248ddb1fa401180150dda216e2a784249053196c33f46eda3aa1fa4216855700c2210c3768bd71052) (ReplayFast.packedGroup 6 0xb6c408448b80b2122a407c031101d0f8632783e0975b08cc5d6483983da20e2616c1ed0ab91f961d687e4982f07cc8024c0781b6457a402c05510092fee06f806a97e30e6479348ed83da23b2285c2ed0a152fa60f690c097c30bac7704bdf82fe2f7629a864b07292f66038807321c52f3e25382ef01792f26324838e978f08ac1294bc3863a0d7a43ac521097a21d25dec3c923992eee17282588f0f1e1c001800d218d2ec606b900e975b0cfc12b4b7d880a08724f8c22b04ad247623585f0923341dc0b4491381b6023a487c2252381240e0258124920317d44f84333866633346dc48fd8a9e139247bc6650cb619845bd480b8cea172a3a7c74f101511563a78c6d08aa31c23a7c74f123923b608391ca91d3115c25648bb81aa407244ac5491123130429a488b8cae3dcc352487387ce0f941cc839490cb16f46ef4861820e14c476d48439cea098c635483f87c642a41ee4839893e14bc2bf46fd8aa23b9222ec22b04b50afe14482c282330b9412a40b591d2140c47b4051816a014415f805d00be04642288d8b08a636ac2268da70c4a10b61318d948233017402d805f17de2f94224844f17da2fcc3128be70b4609745f140b588ba0464476815b00ba016c02882bf016a029441c8be1085a12cc5f6442d80b6014402e8119085a366c2d18be310862f9c4308bad0dfa2df45ef83a3032220fa430c42d03320a7c6b4883e90871a7402e805b178e21945d683a3033220fa41cc05d00be113422991d51b5236242d1825f1b0120be0cc8c2c8a7b14f40da48258fee14f425c91e490431a9476c867e8e1f162c8584051802a008c02884250a1e0afc030805f11ee10c448785e10df318142e7456785620c322aec52f030d142e1bf8f2889e7164434f44ab833210d6061907287f718041fc870e836f132c3264051885a046415f810b00be017402d81b708a211341fd8051105e391c42d816117ba02cc02f869f22b60aec9144051885a042c02e805b00a20582199c199032232ea028c42d02160fec8da858f03ee0afc0db845108a603b408c8051086a077424784f10dda0ccc41288bb0e121f6434085630ace20043bf83ef07e20eb41d783ab0196157221ac2bf08a61134228805f1c9a098c61f4333816602c402f81dd091e13c4376890111761c241b687d91116159c35083ad07ca0ccc71c43fb816a029425982bf036e1134228805f1c8e305c41741b7857e06dc27688f7057e06dc224805b07f6017c612882f09da04645e482bf036e11241fd842d09da042c28384f3021602c4052805d00b6007c00a88f302c2083c41c818723762fe47fb8f9317750fee21681b7057e113c276810b00be01741fd81f723aa16542c791b5041e22ec41c84351202141c47384e50c8e192c25583ef074e0d9c35c888b075a240a255c77b0ff219f47e28659120646b447e443589da03b4085867910e6044c473850b09ca1f0432386ff0d0e1bb431285a317610fee0858894836f10b4085805d00b6058408c82bf085a016c21a882f18d2120c44881b710b612ac41086f903b60fec62a46f981da016c028812d0d8e1c0403780030df61be45de482180b6031c0698bbd178e30ea1fdc11907f60d1c0db805b086a31a4058801f03ba07544108eb117f647ac2b68eda9043016c21a8c69085a042c05a80b103ba3ac46a691290b050fee255805b057e10d463481b710b6046421680ed09060fec05980b1014a20841ee83e5041e21843508599218a30ec8028bfb03aa210a255c05b057e10d463481b710b6046421680ed09060fec02f8c27016602c40528331066a31541ee83e50d42166480284ab218a2fec038886103aa210c61d486180b60afc21a8c69036e216c08c842d01da120c1fd80b3014a4424186484381a6480a255c20f036f046415f8435105e224421680ed00b631a424183fb016a02cc05880a500a208740c7884310c2315425581b706620f741b9891301423e5c38284f117e244e4783817f17f5244e0db812b11ed06de08c82bf086a20bc02d8c69085a03b424183fb095602c4052821d108606dc44880510d8e07545fd81ab0d3d224602f805b184e0b4416f8c3b0c4231ca430c05b016202941fd821d1086017c613805105ba0cd40ed84ab0d8d210e0378071177a069c5fd43fb80be016c6138051080a0fec61d8c5505a2034c19a81db0d8e0da44104435857e10b405a80a5096603b405880a500b6007c00a858f18de077424784f10dda1c2410787d91072158c28b818717f6065c7c98bbc836f063c241805f00b6309c07680b30162014401081b703520e8c1ce8bbd17f60a440378037018e075461882d7044a3e3c21a905f18a9046602d8bcf085a01745f480ed1786210c62382bf090622440ee84f1122630d45ec87010df6218475a8023002a109426684df0b46100c607803b0232063c2878f029227016c02e8be900be307c16880d323cd22464308bcf00b60afc5e18c470896210c02f8c1f00c20174625858d0ba6244c603889106ba0e9c48c4c078ba6244c02d8c4b00ba2fa402f8c1f00c20cd448c8c4297b321845e7805b057e2f0c623844b108610b402e8be901da017c60f8061216e310c3768c4b0b1a174c4898919980e246435986b1189e16c42ea890e979f0afc229844d00be2f645e78e2e97b32f6431285a323ad2f6605a80a500c2)) (q (ReplayFast.packedGroup 6 0x1c8a96dc1ef25ad4b661d687e6a5af14540b0507da5b20a242f885ed094201f4235802305120e8c96b83bf072605dc30580bc877f0efc83e52d98a9a3c7a96bc3a3010a0c1416352238a86488a96aca2f0a0a28aa969cae70a0a2bca968d0fb02c14b3e0288854a59b197c5b252cb8cee4592964c0a9014e0f92963c2e707c94b161d683eca58712e425b8afea583144c343528f85fa37f2403d28f100d4afe8fe86a69f8719842ad84bd1f861a927b4c6611ed14af61ea86130d6d47c625c91f0a223156c88852bb8f5e1caa888c7f70fea1f1c76b91110a3d393632b8e4ca5731d1c3bc52b78c1a46b4314907b0c4d4ad613b82a6a56719b42f28688a56345dc26a52afa51e1d42956c0a10faa158a955c661097a156c7e18f529dbf08f417e8edea5530bf4153524fa49e0e42953c30f07214a963f292a39ea246da950c1210a22139294fc65f0d5146663219198a53b3f4c195529b9e92129c6b65299893e15ea7fbc4b71fed4a5e20e8446a52b013c12251c18efe470276cc67f1db21a9a949c0b909654a463278d64a51f3d1428f528d8c864932945c5570ba5071e7ff8049038d4a262d29287809e3db67b68424a50b0db4344528386860e3a92ed25d0a714a0632f8b22a4ff02ac2c052798a8649e293ec16b037d3ffe0e18fff038d49ee00d802d084949e629f8b44a4ef43f43ad83290c7a18e487052758bb649d23f7c6430c721fba93ac5df163549ce32e8659151149c6188865d066d49be32c8a62a4db0bf41f6526b947e1774530526994ba499e51e85071489499654385071505498e92a838ea39349948e49262a4cb2cfc5a685051631498e599850116c1498632b865d0cb22a8a92fc49f094246ea92ec49f0b01496e3278d5ea4b30e441c9807b24a9495e03c807b072549561918325005d37566ea83eb1bf93c563298f14a4a70f0c20450fd900243f2928c51106de1a32927c30f065147fe8ff86a6a49b08f4194524b8ab6486a924c5d10b9a491e2528f1ca48b3c4c1224bc586221a9c5e28818a4870c741e98390a4830c741e9838ea3bb08f48db518b8d2247726dccdb90c6618f48c5523f82161444894523d8ab62d8291dcb6d0a8226626dcc64f1b7148e632790e0a46f14fc5b752358cae196c5ae52338cb2196c5b350f98c9e43e2843c23d141936e684387ed0c7236e2918cf110b9d48be4f3922b8a0a27ea914c5471331266e2a3899aa44f151c49d51119ec605ac8884fc98c4e3f243155225875a3b9a911c53f1691487e18e866f0c99487611e82a6a433189c90bc2f90bae1b3e367867ca41717dc904c2f90c55481618e8396a4070eb482c51f1897a2d028f5c4b716b5479e3eb878aa3c3083c8d451dd897245ba840c18721020e4a8edcc8b23b313c46495179a2f2135a8ebc5e50cda0dbc34451d588621764282867f0ffa1f742d9510583ee44127f0cfe10c55474e3478657210d3fc67f8862ea3970c7433a836291df0db447751c98a06141c590516f8ca245ba5facbf51d9d47060fb83f0a37719ac35a4091808e02428dbc31106512f7e2a6839d17bd46d625b84d0a2bf107c3264bd197a21a6a8acc5e70c4d452e11c90ac88f7020423d50e781ce0c32866c2f9095218ba864c399063a0ef41c850c58432166a860c30d1cd942fe76e82aaa0c7020483150bd80a2221a85bc5430a8e25fa85ac547130525962a389649d8f45ec76350b19ec219ea856c5e10b4939b624a8e6ca15313240c18534a14f1d643ad87b90d3618ec26a508987a619cc35c50878ca643827bacf75103d42060c3908097932f2435c50738a062622833cf23071e07ac0c34bf586222fd282fc2b10c5539d673a867ea0b70474814504b81720f92816c07d09ca105c816504380a2238280ec05111b5404e02888b4a01f05b4871500b85da40160f583e29fef47943bc4fef80523b6a7f0c2f907e13f262eb82f91fde19ea7d9c64306513e6e33183ad0d4d3e3e10080bc9ee720743524f439e9e41927a0c3ab1f8a3d0c8324f3b9f763d847e24f298ce21752793c22d0b49374e6e9881a9e373d443534f0386c23b860f480ff030d3b1e33f8d678fee1d4c3d98d669d732fd43404d9f8d1e367a75ac5e31d69203640684d49d6b19b42e54eb194560eb450a4ead840a0dbc2044e75a44e1fda3a7c66b212111563a784549ce746247e983f09cdb12843154ddb896e376a735c91902cd39868718f4f1f71393640a867e9c93210c3ca4e19886216ca6eec12709f11fbe3f784ce9bb7196c8734dd38ff23f126dccf39065536ae32786511491369e0f080bc9b47044c8934d9f8fbe1fdc7e24d9b80aa3e6a6ccc36906b936561d587ea9b271a3c3ef87f723453626028886e9b033cec1974d75822635c26b9c051106d35c626b9177065d35be02888c49adb19ac35c4d6b83c208726b4cfd90d4d359e268864306553596347865721c1357e7e486809abb15448db47a58a8e1e926abc0c3217935560f881389a9f031482d4cfb83ae429a474c0cd11d120be067882e99ab03348e94ccda3e23772664c0c903f51c762fa871c9977077478d43bb85b20eea652c491217d31ce16790668d9b03343664b7d81c62df2637c1d9239131ae2a790b49213083c4844c6989224562627c2e7229530fe01b90cc8a4712f4291427b85b209ea61dc0d11d8d30c624488169023) (q (ReplayFast.packedGroup 6 0x11aa023cff5008e091401691eb0be14cee1ce90aaa67348f45b65337941649e45a682c116d94cd658683ad15394cce967926d20254b5696a816100ba00ba998c1b30d3d4cbe2fb85ec9b57194c6d552cd91ee4b32996c2f104a94cae2789212a6532b941d48aa4a64f08f44ed532587560fba986d26d136547c69368fd31f7126d617e89b4a3d70234055846a9d4b17ac2f8822d262938e671c8e6704c6315273bc4690bd5379e6f38ea507d639da8f1cadd07563a928c5cb6f0a7a2d3a5a3ce831d2e1a8c74d4201a3e247ac5a341bb83760e748558ed5040235c630285ea8c5b176c4f4420183760e7496f8ed50be2459c0248fe71fea1a7c0de81b9084a080428a91c91c62312412f8e08858317d48c5420186e20c7428a8f57069a05820bbc17707a208040fac13703e906ee0dd90ad0bc218b42a882c1260a4c32316c1bb0bc218b498291e28c5b06ec2f090ad010a090415e862d0c1e12cc3174a7d8cea39a4326462d8bc218b425980bb092e173c405825294e329c453e4b7f94ca35c45aa41bb96fe0a4c98281bb261b18bc7f88feca5cf0eac53351e3a166036431750dd8066019a5d8c5f5055929662ed8b3883772dfc149804921ba2dfc14993050376154452c8ed52166035c9884a59837615445bf8293260a012434f8bb10b4230d401688269117292c29e8a5883772dfc14981bb1daa42cc05591cf09820a4c85980ab014e4c323b1c3ab24da1d8c1bd42a98fee1d1c15441bb96fe478c44583711fce0a4c85980d7014e154c61a80290d3e06ec09c815ea3c7222c1b885a31fce472428a8e631c1209a4624515d9aaa057a61ad3150bd522a661a8c0f23c637aa445d15d16fe0a4c85980a701561604454888b0be209dc5868edf14ba2b7411e8f429dbf2c545328b750ca63b7a445cb7f0bae01fc91987f70e8e222c99288089117222c8ae48a989824b9a445cb7f052642cc05380ab0aa6160405f8331264e175c91987f70ea617ac2fb869f07c220840d885370ab2222c98f8aac8ab30eac1d788a9159a2b544558558a64f175c91987f70e8e01fc5879325855209dc2f842a985fa0aa2991d31f15514c8611e8270a63f08f47dc436386c6040c326531d8152029c1f1515d96fe0a4c02490b3084a02a401682910be12dfe0248b7f21ba457298dc44b08b2311298cc51502d145765bf930522ba18ba98bc9eb0bba283a98ac5f12627182c148530f8be23fcc2d2515d96fe457476a90b30156473c85980a701ae02ac2a99305261e4c4628785a0a61f1304986c5530b0214d40d8869ea6171fdc3b2912b13994386327926121c139a618f8e68a60b01247d0530383e2059a96ac13502c145762eb8b7f0bd617c430f86090c160a440168277009242cc21280a701ae154c34f915d0aa64b542ce85a10b06136429c52d5941a273450589af1c9f3d044ed4c359c9e30d2766d2d50bd939a6190802e9c4b3b343174c3d9cd231641318e3c985330f4712826f185130f6132826718793b6617982549d9b12cc24d86289d77195c76c4eb78d4a1aac32f8ae107562c42410c657104129f655883b514f939e6259862a96ff2dfc1d185eb21563b52727c26904ba307a5bfc3a3112e021e1d192df0c124b5414382770bee2f74043869f11fe179c29d85530472450c15b912d0c5e3cb425980a701ca3b6c0df810b25d20c9c32686551cf2393c5bf88190ea61d941978a171d96288a747c55b1eb939e65a78b3516c614045a78d7114bd393e53c8e4f065e28ca727c7511dae1a9c638c3b515592dfe98186a68fff313473282631c69021e1d190ab07464b7c304860525aa17a4143828317ba021c2d282b704aa14548e49279228608e4796827718e21ffc31784b3014e039476d81bf02162dfc586927914ba3d0c6b88ac696ff195c5bf4b739a0e3a3c2378e928fff1ffc59d85dd16f51ffe93a87ff0a7a176c5b947ff8f761ee43ad87ff1d9a297a638ce4f1a4a39e475b846f1d763dac1318c7096ff19fc5bf9274810f182496a82830746188434f9305010e4c262d182ca9ecb2de47b28b4e810f01ec04280871fce06f40dc8425004602f40b48371260f04dc0b0530587461a7c2a88514a6073e6c1d58a6ca60345345bb52ff95923ee4525435f8c960d7a6b4c3ab1ad20dea535c3ab075a29aa576cb0d15ee141c5764f658a0e2cd2585c65f1541209658a8b1315e22bf458588251ec94bf61d592f8a5f70eac1bb4b45967e156c5a24c359c3a478c61a478780b21e1a53acaa9076a29d2538c3ad075629c27ecc3ab06ee3f6435552f9957e156c5604acb896e2b2a97bc53d15ad4bd61d5889c81fb03ec07e864ca5e7178c33685d08417082c77d4f8f84163e3a978c1e507c54bbe83e8e1d04ce30d2976c1ed0b013a467488d0b08de3a52975cedb037d4ba63379284a5cf15342994f439f720eac7a152d5874617c4250841725a945fe8bf8fc4a5474a8c7cd52d58d3e15342354f3184963cc27a8cf510d4933ee33b864c9463089467d488ba5aa28c44454d5d842202f40428d5ca5cb132429a4a319462156c51752338cfa3f1491952e38cb22d9a937c67d1f8a49ba83fc3a920b141f6132826f183d2f761d182890bda41f4970817f0a9a2f741c982f50d6607cc83f52e185123f1e2f685f10942473a761cfc71d854b7e2a8869e9ba7374c90d52dd8e72) (ReplayFast.packedGroup 6 0x193c34087f92616283256cc6910d262b624edcb8f13b6374685684231a973fcc556c6050bd9276e4ed8b8f036605dc88a8b0d155a17c413b8add14ba3d347a14aada22a2c3455684c115ba29747a68c7299af08f4639c3ab1e8636547dc827702d61d442f685351dae17dc2ab86aa955b108c9a149db836605dc5c789db155a445463985f10bd609dc2fb8ebb07564d249544c738366436c400877f02ee2e3c88a92d913b62ab421187f70ea6195c972934318e6169411c8ff30bda17dc75d83ab14462b6c55c83290c8247545664c7388ce130403e84230046168c9aa85ed0bee188430f860b10423aec66b8557075613849278535269237d40d492eb043e05746758cd31a9637dc6398dd0a6ab436c400877f04ee4aa49939349847a288a954d0db0fee1d1c2fa92a8a6874d149a04aad836605dc5c789db21b61fdc88a8aaca61717d43f64aad8ea62ab498f8a3297bf3f1c8a1934293b7108c4ed930b0b4a3fcc9a285ed0bee208475d855717be4d22985c9db0b461a7c1ce93552682130498553558bd617dc9a48ebaa6170e744ed934126924c2a9a5c27720c94c2e1ce90db0fea3b5c75d8f630bee155c2f6853504ee05ac9855349875627329a0d34f25ed4cf685685e10c0a3a942f68be124614cde13b932ea66b01e403d8394a66708f451b5327875649b2729c543169933ae7298ceb1be53fbe7f78290a3d747ac7fe52f582ee445296cd01300a24bd49994e558a862d3a6fac07d267933f62bf883919e707cc1c84cd799ae395467e829b1bf9335e66b8295053e33ca66bccd7052e37d24dbc3ad075626da843c3ab06f12e3e9448177171e105c8434b8f82ee2e3c843c69f073a3ff27bad0871f712e3e96c8f7500464b941ce91cf00fa109400d8015008601345c7861f0c164bac980cf8f037d4bae0bc81a9266d4b960bb869ea5b33dd473652a7814602bc186524f82fa4b928c5c0bb26953dd60bb82c097370b8c17485ec936b42b430291430bd90b0634f839d26923ff42d284170c4210942f6801b04170b8c14841778aa615448e4820b02ee06ac0d985510aa6153429d869d268207dc96b918d05820d9431585f716e62c344da83a721ca4cd24dacf752601082e2a9854d0366082c9758b72841705dc0d585510aa6153434e81b31f8e0a3479f92d7239e17ac94785f70bae463434088010efe07dc8b38b9b041608e48c583f107de26d41d392a71d71462e34088010efe4b643f383a707220c3c18e8eb91fba268a105c6810fee1ecc105918b0fce0e9c1c8831d06e222a2105c04304152e6e34087f70ea6209451987e7264e0e9c9274b8f8c5617b425980a9052118c61f68ee70ef219443188b9b171e1d94563829b06ed4a4e053929282ef154c0bb93410a9a2dce96b91cf1ff905de2a8855323924d042a8854d25ae473c94785530bd6187c0bb80230a2a2dca9a9ce091a0e0a7c731530f9cbe340414f8e0282ef4d0496b854d239e05dc947c5a5009e4c3a0bbc54d26824b5c8e785eb0c3e4d042a8854d1f8e0a349a992d70aa6008c2bc817726aa472494753559f8e01ec9a2801500824cde07480bca51f4d0429d85510a9a463431585f70bae06cc2a98515266e209452f8a0d047a4a3a99bd33721b620841f087f7168a1ecc29e84cf258612dc6ea8a4d047a27e29a9c1b306e146362f0918ca6a302dc7c252eba6924d3a08fc019023e4baa9a0c1b30a9a4d049a742c194262d541608b74a69f16949a6c6210bd617b420b82e308d64d2e055830c83670e8496f83a121560e840d9869ea6874bdc7525295845e4a520d9c20d03654b5e3048e6d0bd506ce0d9802326864b5c1d08307058e102c176920f06d20f9c05385a31c4939e605480bb1cf14d268a18ea50bda1884488534783d63b6a96bc54d03664b5c08f93459fe63f1a96bc54d268606cc01181bf21a63b6c0538f9f03d24b5a869c02921a54d0e5ee854d03664d067e3933f809e3fca0d9c3a103661a7a99ec417005d4bde20b92db9cda11aa0d9c20d03654b4655c850715852a963278d928367153401183a1008e06cc204840f25a22a947fecffd0bd54b462a68fc70b4a0e2c31085eb037e47ae20b8ff5809a10920d9c0230742011c2a681b3154a3fd47fed27b26293fd601183a1008e15340d985eb154b105c7e3842508d6006c05d82908367008c1d085a506d206cc20590bb0c4217ac20b8425009a06fc28a92d08ee7092c5a541bd8bfe1dd43b941bb825e00243ed41b581da04ba0d9c54d1f8e42b4011838b070e06fc02681bd0849011e18382ca8047011c8568023037646bc0d990c9074206e40da855300923b5421285f10832222e1c38cfa837b19dc7ab41b588160c1c06c90b2808f008c0dd91af036643240dc81bd0aa60e8496f8fe71fea0e541c983c125ae0c9409c402383760e8485581bb0742011c8568f350a7615342a881b900923b542128f2d005a008c20c85a50bae30d404283070586102c13b85eb074e17dc3049135078e4724193864d0caa3ff455287650f6606d4832888a9ffb0f843538a5d10321d943d9906525ee2b1a7a6ca0b047a2972023c1bb07424b7c0dd83a11ffa06ec1d08fe71e6a15340dc8047010a0c1c20591eb241e0da496d83e6954b1d7c3fb867b15ca29945bd8aa506263d320dacac9036a2b628f5c0bb05ea12cc876441f883e))))) (q (q (q (ReplayFast.packedGroup 6 0x289e2b89090944b101c509c2e9228d0f361e683cb0179277628790c493b715b42ce49d98732494a4ead29d2649205640a91a293a317b45f085d4939f0d1c32649cb8c8e192408449c981aa02324d8cb69167614045aa48f7826e059a3b3c70d0db11d8e0df90fb02bd15fe32b92cc8ab3171c32642c183e60f8a0d9c6750ba105de9328a9c823f13042628eda8047008c2a989b0810f09042d24023804617844888d70804726c4011817707461d9c1658239058e01ec08f901d036614ec2a6855105820a0c3b192d7010e00ac7c7862b25263b6c2bf81bf0216272458685152392156447b49c99eca2dfa4d8cee502ed1d9e0bb8767055e3b323b3c17707461a7c16081b30aa215340bb802307460b2408f8767082e11ac05c849f202e14548e48b79161a4ce48f149a7a6522c524d2ce2904be310a08fc1770746047c34f48f79d9a021c8a1862b168e4a4c80b4777805e05ec92c45598aa215342bc81b306e20cc40bb8ecd0506021c3b39167228639b43158f8f252612cc81d9017017e38e42ac8de68ec71534766876722864b6a08fc1b30aa215340bb80230ec60b0447b8f650eee0e8c212824305960be43b385a508d6175c05c811f0d0123de0d9854d02ee1ddc1608763036615340bb83a30046109412182cb05f21d9c2d2846b0bae02e47e2811f823e4704400489591ee4b8a3b1c1b30aa2153429d8aed104a436c3fb87b30ec51dde20b8767810e17aa3b1caf72586133a160cbdd02ed08fe1d58f1b1f7105e63058b9b0c5505de3b38177047e1d8a0bbc76702f205dc011877705811e462ed8b228f1f4b4c281850715d11dde89284ff23d63ff4107859b0a5e06fa160c767224a05dc1608b728ecf1d8c5c7817909fe04848944763a5ea06cc0bc802325ca3f1c5ef807b269e4d045b992d70bd630d4211860b004200a43b1812126011d8e27f81af03523b6c05381e90dd33bec0b0417982f2276c892933c8c63143c2cd42118626421a0bcc1790366276c0bb8023042208fe090919e82f305e44ed92df073a05dc0d982c125ae4a1c2d285d70afa08fc58a8a1316762dec53282fd047a37e4154c43116d108fe11f8dab05521a4c34087f70ea617d46af8543263e292a154ca29159217d42a18df6847f27dc50889ed0a8646ac3fb87b31e5e28020bcc631004606cc0bb89db0422130496f839d031e05e437482391d4a105c11f82a90ec61d9c639926a8ecf2bbc2ee8b108ec72b842ee8aba8553130402782451e2619547f985ed0bee3a9442284170552289c51b83ab257e4c32154c23909820aa46398ae115762b4421885a30a1e3aca11fd317047d1ba62d284210bae063c11f86e914c2289c51b865f07564c343bb8ed70d4e3d4c2fb85570bda225413b816b0ec51ba626082a919ae110c5708abb047a2b44218850f1c210ec62388ec08553194c221868f15de2c4455893330bea3ee43ab875b0f261a6c4d88b04847f110c26089b3141e27444ee89eb0cbe0eac639823b13fe10c4563823f07da1de43bd87770eca1e4476b906508be1a9c16d86e8847f08ec11f82fb04d2353c22f90650dc61e3a0bcc1b313b64b7c1ce86570cfe20043bf92d90c62008c0bb821122ea108c1548ea51fe6119c2f685f70c161d9c41084b10aae02f40bc8894855318c421081b313b64b7c1ce86570cfe20043bf92d9004605dc1089175031e16942eb83b11392272c2f68277134a0aa41d589a68553195c33f87fd0f26193c5128a1d0bea0aa46b284711d8228824e5c61f0c121d9a4e4c4430cae19fc3fe87930c9e269451a8a2b0bea359451789b19d8210c42388ac6934f195c33f87f51dae1fdc3b28ebb1ec617dc2ab85ed112a09dc0b5837a934b195c11e89c88763195c33f88010efe1fd476b87fd0f26269c1d889b1135226941d593251ec607dc2ab89ad0b3a271e2548ec08763269c22189d9134e195c33f88010efe1ff43c989cf138e275411f8a490762272c218845f04d22b1c6ab83f0958f143c68a4a498cae19fc400877f0ffa1e4c75d83ed0bee0be4134862b095211824eac65713931fbc73a49a7938a269c79d87ef8216467a108d2df073a3f1c5ef807b269e16949a092d70bd630d430f860b004208442ce85a109c2160c0f681be8ecf17dc305882104223dda318c9db25be0e740bb81b300460b049438b730b4a47ac7fe85d71b561a3c1ce87ef0ece27244ea8a49144e0eac2fa854305fa18c24eac68f13aa0eac50fc23d23e1275656385f50a8608f43f6919922dd27266d58a3715f62ac499983130bea150c8cd4767936627444ee89eb0626283c10781bf02d614bc843859d0ece12a44ff87911d811fbe1ce818f21b61fdc40087470ea61dfc3f789d51392364c9938543143d364e34c8d9305fa3f74936823d1fbe334415381d1075e0894061828125ba07ea6c9c3ab1f723d0414a83ec93ab436c3fb8753139227542a18a2c93ab150c99149c98bea364a3f7d0db10021dfc3fb87b30eca0e744ea89c90a861fbc26784b713964c9484381f724f927264d589c913b33d041d58277265e3aea4eac9d713aa150c79789d89bef08f493b49db93b62e3c0bb91151bee2de42608f4d0bae169494a864d0caa3b7c33f4f4d8d023b7e3fb875315be3dd452f4df7836605dc5c789db222a108c7e39345246e09dc2d285d715b237dc76f8a129bef) (ReplayFast.packedGroup 6 0x16140b981a91845161631386090c5e0534286856f1dc64a220b9d1590c5e189c7f8860918ba05348a38c0502e61a7c9768bf7082217a46178225122213842c08bd303e603bc0c8871118a1104629c85810c8e029c34485f106de159a0b9c4df0b0a20dc62d84810af2145c2a6852717ee16942f881cd009e3ea48a1842517720dcc208819308ca1e6c0b9486f8c4e18bc3028459035247da41bc525260106a631f85a4829b01444678d3f22b223840d4862f029a233c289869d05f21a1c346866f2132221c90088b48353233c0d4858b0d0e19bc3468051110e4564470814d0b4a08e443792a506de404a0d4c0510352216c46741a9919e45640a680150d3e301c0d48837121235ca41bc05f00b620dc88488550102349c5df826719c920de47088b5016602c402f805b07c622741d58c571c76099c75441a991c202cc058920707323c7c1d08887113a0f9c42a8837076a0204688414d919e053469e8d4c829b155c8ac814d00a22384463855b119505363378647119e45642a4869f0a6a38e402888e1110e22d41d685130a9238e445a80b1003e1a342cd81f7029a06a46b983ef10ce06142a38779118a44246c48719266a4b3a8acd1571a66181c8ac91bb0c4e155c2c585d2a6e31dfc7ed48fb91d6140c47d53358102044c0d15183896e140c2684d3980fa01ec03c8393072e1a74325853886670ccc69c4dbd85b21b1a6a8c26704de35426a4c29b052e35226d6c399266911f6040847c9a7737042d68dbc93ab0c4c4ea4d2da30634b2660ccc11b5a065c69d536f84ce09bc1368de89a6b11bc7174cc3832e330a65accb51a6947d62c085490a71302e8fa8c0aa6db064c0fd536b9f4610e29b4c07b00f24da27c0c07b00f23e029b4c3990725407e245901f18dd417e303905f21894d9e338864c850b0e6c9b2828524c54d96017818324b14d8e2a3895c9e4700ac1448325220217c479184a1030611aa9b0c28907360afc9afc2c9062f03647c9410d862e0434195535da2ce17b27bbc3ab1eee4c929adc2f50bd94d662978f06844f08841138328a2d719748b591b6a6af181c8e65021a04246629aac28912454d262589348a69f284c3135349842e16828acc60722b14cf62f39159a2b24cf4314529ba4d62eec3144a259c6a367419a8e8493b30f0c94d8d6d1e920e6451289d8a3f70e8c8554e0f874e0dda609cc1308a2383a769c16d0fd52b1e30685e1158e189a509c4a71425389e1da865d0bb637c43698fc49bff129c24f85ea99e707b46794df184963b4a60ccdf123f630626f8cdf104c6097c6ff4df19be209a4713534580a6015402c8beaa687014c06582cf0141416e260831d0306416a9a0c54b0d3d4cf68dd907b1e913cf639381fa9cfb15242a88186939300f44e44db1a3be12dc79e4cc585120e4c1c78105185a17c2656ccad1b62331251ac07b05de28d2656c19919892c4e0cc819119592abe73e85ad1c510d7e323835e94f72c4c55783b514f53d66333824b1ac9351e76583a91eb1350e2cc80e50b3534f628686869a6b34d46454d2f9a5e320269ccc911a72064c6a34d359a86064c69a4d2f9a5e064c69e4cc5998a06446584db1832e36c2999c26319cd4cbe01a80669ecf096412a834b1ecd4ca60188082a64703d4097531781ea05c2988cb9b12a54c361d081c4a2cb459414846c5893e1b12980c49f239d4bd611885bf04a94bce2b180eb25d7145c0c352e5a2ca3cca971c54f0d3d4b761fa869e9f0f0b4c7c352db89da142296cc03100cd4b4e2a7850f02d2166c0b084e506d207c48df52cd8a9e4c4295fc31906f14ade0f68184a553013c210802ea54301cc0388cae9fab073c7ea812ca53b03440fd52978bc61692927c23105d6094a8f3d1e70bf90cee249860280270cec9278055002549f62a4856d0a6949ae17982589d8f044c2a28ec6a4cb0bcc22e482989a61b463688828a4a7013c92482510489493e19b833b03b604ba916c49f08d51f462b181710e1a1f428f8c5f70fcd47ae10291e3878e10327fdc39f1ff5357e32785471abd47060278df4a357017492c80ff005d468e28d8dbaa33707840c24f8b83ca3e2a0d6c1ad030d1d9e01980ef032203240b8876700cd2eb65d68447252e00b41a58256a33312242098436a22f03bc0e68170a227074c66450f387ee1a7a824c1dd2091437e07090cb8b163fa2863c6070c513dde7bb8778a18b181c2f650878a9622427fec24b0b713f7e24186c689f31924323817f221e0e7486f44bf81da12fc27c4fc188c617aa7c7c55322253dde3b28f1a9eeb1fdc3d991de9e9b044c8c44f3b80a2231a78dc31306f13b7e2a591ae9da70c6419b4e758742225a71cc0b1003e46bc34f83a1030937de2a284d69b5738ac2788e329b2713c43fd4d6586320ea419b4d4f8c0e17aa68ac3070c51233e02888ce99af0e6c8794cd580c2017c9794c738a4a17aa621c5c91db120be01b882e8777075c1dd4c3f8aa64a8215fc39b057d2f7e0618c3e95b31a3c56c4b8f8cde3b4a5bfc64f1f811b1e02a86c696e707448654b6980aa48b25aac1cf03691fee66a844d1e321fec0088005218d2d1e0208f5a8fdb14fc3f649db8a92276a58ac4b107992b1e8d6860d0ec2178483d862895634adc3b04a6582263eea524c5431e5d28de181862a946b03947da48fd8a1e23f2514d1170cf9)) (q (ReplayFast.packedGroup 6 0x317662e81cf14f631e262ecc5b00b201d424080d10fb61ea45fb80d1160e324262dc2cd059e0b4416a8c8319024bd464b4c5788922fe2629cf1d01563bea621cf0b23b130be06984ac985711342248bab02b2324260ec0d30f2e1ea4248844d095930661a48c868e870b6c3a14c0fa49e302e1a18c869813055c6434c0584ba098c63f8bab17fb2ff481d8c8e97fb0b7c2d8849101a6098c5d58c8702ba32445838bc10f592fe66488bf782ba321a5f9c61f19292fb61328c9497b73c446464bd39546321a5e6d16719052f2e16a80d309060164225826f04ca09ac5d58c87190231fc0ab8f9518fa32240e88bcb220e003437b877519492f2e16a878b0fae32925e0c7d70bf92b8e0a3814b175611446484aa3828631f40e690fb18f529ee0a38c8694e30dfc1d18f32839316ec3264085874602140e44a6fa4da3f4c92649df89ca3e3c46149c5995a34c24e1ca7b15c60ea455149b994f60eb41d58a6e936f26dc4dc89c5076a277a4dbc9b713860ea44e949a794e2269a53ccc7114f107e606481f8977f2efc14d8295193d2efe64d82971af92ee618c85f50d263c525c3c6050c4d2e162528c430b9200b42234b67839e13b40984b07890611242564b03807e3bea569c0ed0d8d2b3e0398dbc951312144654a67808a049250cc04d0249258e1578aac9197033484b48b5a2ce18fc16445cd8c0a1732437cf9716d2201600884368fff1ffc1338261181d1ffe6f5826d183d1e6e103859e8e6b081c2cd47118e221cd45db826517691cd6133826f19b51c4667f9333178106a697787fe829b45640b9814d1de206a2373cccd23e63022372ccc7125d159e1d583ad14d905360b9814d0d0e45642c581a8844f2f341138bdb04c6356a1ffc1050309089e6a8826517950536113814d02a324442f8414d82e645640d4858b0d1a1044258814d07fe159a0a6c15122e605cc0a691590352104486c81f10b16163c364cf6b02c116161d692e68a1b2a2c56483a915f913d65698a9507522c1a0a8c66f0cda3b240b991590352162c34681510c52134e2f4928e844f05cc8ac84f509a6089a27ac4990d0e34f494988ca89a705cc8ac81a90a1a45640b981a922e6053420890d90ade19b433786471dd617ac2f886231d921a74272868d09a6054615a815109df13bc60c826b04da098460e44ef98324dbc60542ab8bea0aaa269ceeb251d10465cd83098c1618a20d4c499252616020b9c14d22b218bc3138ff10c1206a4343868d22e6451c0b98309044e1a742d08581014e169415d830c844f089c34f430987fe4264113d3410a9e3c3a0b9c1a90d1a0dbc184869f0a7618bc7f886270c0a06a434686870c8e3d9c33786550c9205cc83686090bee0be42ab9159182e10442a492df0b0607b467984d3044e2ce45428abd12f22cbc1d4816d1a76371a269caf115d22a9c4b18aeb085305b47e1441186121a7c0d486870c92189c304862f22b23c3c2c0852519e617c48a185a48613053431386091fe218bc0d4868722e6451c32391590d3a1684787858103da244429c42298d1e1a4c55e42278d4a089c9b8881e844f299c9008aa68443198494041a98c4e1824317814d22b245cc0d481ed1dc6088441c928e844306a40f691730c4e18248ac85850b0506a631386091fe218bc8ac85130a22160405381f3122206a434e8ead0b4a47bc2f841a98c4e456438885111222144c3048ff10c5e104434f41738c5e42ec313862f0c0a41b43cd85110c4e181483681730612088422584530c5e1e6c0d48683188d06a6313860520da05cc8ac82290dca07cc184822108a6112c629862f0f3607b45fc81a9184a16b419a86e7085213d427780f500e213fc02c85f70aae4a145518a8905ba1a9440c87530f66286411384d3022a1b2412646e795222d9c903866f06ce2c0c18e83ab159d1b967f886270c1218bc302906d0f3645cc0a680bd22b22efa184c2290c4e181483681730612114c2258bec861308a4313860520da05cc372844d17e508a631786270c0a41b43cd91730c123fc40a6915903e22efc05e4221829a189c304862f0c0a41b40b9879b22e61b9422691590442316478581f306110886313860520da05cc372844d0c5e088419a81a91855088631786270c0a41b40b9879b029a18247f89173228e1b942268c09039e03445c38b850906016417c9159035230ac16e822117fa07b446580bd1dc603645e088b500de01347d28bdb1f322012110c2dd00b201c44098fa5086213bc27a872f049a0884114873504e91b960a686270c123fc4317860522e6451c6368de517723c3478581cb03e207b47518da91b961b9c3728d23009221bc7e88e1704be06a472546e581ea032401881930dca020c14990031fad1b9e19883352536392a372c0f50dca1b843738f990e161ca47c8900102dd2ee631786270c0a41b43cd860922b2029c184c30917712efe81385850b011e6e85d845482e7053431386090c5e1e6c22a917322b205cc7718bb991964a22484c04f0b49232e2868580916b3db42d2417382e63abc3cd8c630c4e18147f8862f03e207cc0f381ed1b4a37240d48e45116a097c0278e12916b03340e58ea11bc622d47848d191f32064c79e48b5814e21bc7e88d8c90df3fec046479ba17618ba0b9c62f217645cc8ac845510de05cc388c5130af105ce31786270c0a) (q (ReplayFast.packedGroup 6 0x1bdc78c878d181e2da42d88c8117760cc47568c7909e220148244b6980e60b6c248805903ca1bdc3c687db0dae11345b44c0f80b2079437b878d0fb61b5c22685a716d340243f94b6785b609f2130d01504c23202378cb69086d0986130826518fe3bf464244019f06243a056c0ad191602e482841ef990a31b464a41e5819a034460740ad8de2323c0568c8100ae072c0f28c7903de07a40f881e3191231ec6498c7d05ba01c40688401175611346d4481380ce001c21c440183ca31e40a486f1191e079463c81e303e2324c648859f089213a459041e58de2323c24180ad1902072c0f28c7d01a210042788c9303e607b46448c7b22620b7419a8fa888773be421d44018de2323c0f28c7d090603443fd8bab08022fe20f2c6f1191e120c0568c81181207840f381e5175631ec6498c89019a13c440944018de2323c24180ad190213b42008c7d181207840f28bab18f63224066881288031bc464780d11d5e1002378c0ad1902029c7eb8bab0de232541308d8c880302b46408b6708023542801ca7b17553ba67748c8a8de302b46408fd7175640ec63f825d0de140060ae8c909faf02b46408fd7192a098c3784fd7815a37261338c809aa30cd46444c9b8bd23232065c0cf0196303e63e8c09175510060e581ef03d607cc63c91310802324a4b1cc0b191102b605680a721711bc63128c84815b072c05b8bab015a32544b1916122ce096463f8d5119060cc41348c9b192e01cc16d8c8518f2321c1a186250de2323c63e8dc9019a078489886c692c702b464a8bab00a6072c2d385bf0b8a325c645849112c631e40f781e903e2078c6448c7b192631f417086a300e2032437a4963815a32542df8c970b8a322c2488bab1fae258c64981f303ce303a7ebc0ad192a02dc129822b18fe321c7eb85e506e13f5e5d58c8704d2321420283f9181f1bc463e4963991613c464b85a703960cc409887090f1a3c5421e8065001a004436382e105b6303c64440ad975602dc136826f18fe321c6428bc722c20d241a18c79015a31f44b1915a9aa331fc13682691aa13f465d68c84999b12442468ccc9e2b13c421d46f1815a32545d580c91912072c05b80530de20cc45e3924f04b231fc64185c50b7e09a46458c97190a124469186db265e11345d6c625191d1bc60568c951756032464480b90de231fc1348c85190e188464b8f15191617145d64f1583960b842488f1509e2324c0f68c7b22623ea603886c69e2b2da46cd80730f0f0034641843d0b4e459a378c0ad0253168c64a40ad9756032464480b7016202b40948c971bc609b463f8c8704562f1c31f878706960cfc19885a71916193422986f1192607b463d8f910e123c643c686dd18e2019c26480070fe610e464784892265378e5d58dcb84de3212621c26918fd04a65d580c9025231ec05b80b1015a09b463f8c8704562f1c1a5833f0c9a041c6384787816e17248b046f18192072c22984f1091e1e1c3fd82e105a6323c64b86c18c463212094c12917561bc4645849118861b02378cbab0de2310e1158f148de304a45d586c1091a323420d80b91e391b0607a8071039602dc378412997560b6c17082d51906322464281291e2908c6198825282533de41e89142804f08c46418073045631fc63c8fa905e213c464981f3043e169c0318c43004e1b04646812919b7323c073826919091b060558251046208cc17881f3005a1b049b390270a5e21ca360c52b2279009e63f8c7909da32442788c93043e009c01080bd0932127c6478c8d02522fdc5d541298826016401a900d0d9a1e1409486c0988708ac63f80270042336c2e48de31886322a66dc22b18fe00b401380211bbe322c27884ed192632442538f0b0d6607cc6e5903319b603a27d4c231190608ac63f802d004e008416d8c971f523c2c64984f119163f0e2e48dde9f530b6c64b82cf190a378c6e54f3d83de04e278ac26d18fd303e6078c829e130b4c1708f089e1b0b3c16d8f09990a325c073849b20293bde276812d1922073c0ad8c7c9d5f2c1c3d787089d5b0b9431f8259193631fa754c05f06a619347ab81030986132a6a8cd511909392e2d38e4b191e0bac641807305ca32141798c9700aa0b348b187db0fae1c8c30080bb016e1a843518c930b02163c63e8ea387d607fa725c2eb190601cc1728c8505e6325c02a82cd01a6121c8c24e3b83b6015419a8e391f4a3ebc397800f049938e6004800b23d1385e16682e505ce32046448225066a34ee1268731238d0ee61f587db0e463ef43b8833106920ee481f8c7906e631ec36381f901d634ea709c1cf03a231e41aa8c889bc716fc64a80ab014e02a40518de3175635346f2c26b1909378e2df826d1929372e0738c8f1b92037c5d5825f190202a46f18c8b1b9609526f1c0df1756039c64780bf089a42549974dcb805a02ac2234dc98902120c6e3cc8d108a322a6dec3f9182d36a62428ef69b4b07cc35985e923ea160a6c6cf9f18fd356e3128c9483771eac3d48f99037535463108c949a9b016c06f80bc9a7f11342288c8f0b16324269ec3731a77063c0c24d3183a20b4c3ed4d278c3e03a2691c07305b23e9267fc2d105ae321480d8c8299b7126c359858b0b0133365ed8c8a994b098c6404c9f84c6321264dc25f190e0d246404c719eae448262ed0bb18ba3212636c621192d) (ReplayFast.packedGroup 6 0x17147e68dcb19291d06015801918a51cc60558f1c8e27015c63c801f004a02b483d80e71912405419a8c808d5f00ac22140998132128c649805718f211fc0ee8497191e07940758097093a323403a86c68c031cc4487448d85ca11060148230884f3ebc13dc33104ad072623f809980563c72035c7130ee21d04112833504f60bf481f40578132015c64b82e9190a0bcc64082632005015e0e4809901fe31ec03881030202025c0358c8505ca3204220848d14f62eac1338c9500ae3c5c64540579902015c24886ef03ca109c647448d888202640358c8505ca320402b80ff18f607240388097091a1bbc53d8c8717560324607444181fe31ec04c806b190a0b9c64482e319060dd41728c81044a025c3ea406b80d6320453d8bab00520404081826f192a321c1a482570b861932035c099015200641318c05175601ac645432184ba2ff463f41c9813202ec07f8c7b003e00940e681d718fa32246048c4f05e22eac6528c84813300940e483211902040c080802b0c06325404c844119150266012801f015a072405e80bf013232241908c8100ae03fc63d8071012e1abc64b85b1180a12446428c4f18fa07346438fbd068a0fe43eb860125911abe0128321190207243018c950d5e320c310861f0bd232146478c8d04c62eac6048c5d18f91abe07f8101020602b404c8c8904ee1934357835910e507260e48321190207940a38c8f192e125c6458c05190a400c19dc2671ab5072604c8c890392321c1a28aa2839311fc1908c8100ae03fc63d8071012e3ef437b87d70e66072464b87e3093a0cea3f1c0ff18f601c404b847f0642320402b86f70e6607242f5433b991616c42fe41c988fe129425384a11916324c19d8c8c81330c84640805701fe31ec038809703ae02640a381c908fe129425384a10dee322c6498c8d0e660cee28d8816839302641908c8102060404012833b0392180c64a47d59f4e0a02301c0ad04ca099c6428d4d17550cee012801f015a02f404c814701fe31ec1908c8100560cec30187d51919180e01580990c06377c645814701fe31ec038809703ae0c8464080570202040c012801f015a02f419d86f70e66104c05684650a2e193435685828c0702640a380ff18f601c404b81d70642320402b802b004a007c05680bd06761bdc3998c930fc6323428d84650826180a3f1cc7b0fab015c2f48a3119050cee19d8c93091e180e6ef8c8a867702b46ef8c8b0906323c25886070b01051e00f8025015a02fc0f280bd0936323a04cc0ff18f6075c1908c81012e007c01280ad192e051c05f81e5017a323c24b84991916324c2d886a301321f8c19d409983ca323c24c8c93092a323428d80990faa15920a3cc970c0603fc63d8071012e075c1908c8100ae12347de87d70056051c64988130b62110c64548138d46025c19d4147891a00ac8378c8b190e0c8464085b100ae03fc63d8071012e075c7d286db1f46051c571881317551236248848d1b8d180e64b83211902015c07f802b12c619c4301848709223ba464746038b4e325c63d81d700e2025c7de80a10fae1c1439486030d46324c6ff81d701d6007c01280ad017a160c2c08517042e05d463e83ab03fd258e08181010c990c8660c8c6e812f0b3401480970642094a2accc8f01ce03846f143219b26325c4b18c8b012e027c0758025015a0cc41908ef90b4e16fc30a86170ab2325408184c918f2160c649904919761c24646878d0bd23c54641844b1d5e323a77cc097059a00a412a4d93812e0b34014825305c23be46444963812e364c4b1809700560b847e18c969df3302c04b4d93812e0b34637c02904a50d8e6378c8c860b113462b8baa812f320416b8c8305ba322404b838b06c60b7c64b80ad060a324c67fc6b31b4a13242c1430599020b5c64182df192e17a464682dd1912025c1c58c7b06e6027c075802b0a3631bc38a873308ca104c9238c8a812f32041688c85015a009416683631a9a2eac16e8c89003e313c63e80bd19fe323c16b8c8305be325c04f8097005600a4799830507ba405c19086b31d5a185464981031bbe31e46c98c8a86c732041688c8505ba322404b82cd01d602b477c8f0d07ce3e2c1f18331064231f41f483f906c60d647ea8c789e1b0b7c64b84a1191a12946458413094e324c16b8c8305ba322404f80eb06e60e2c63d851b18de1c5439984649df30b7c30d8c9699ff0b7c64b80ad093633fa757cf0d05ae3202756c6af0c9936a601684429b1b074c6d44d5184be168c63f4d3b87ca18063508600979b0b7c27885b11a752e1664282f304de32542df8459a2c2310a002c1db00aa079400280070dae1b6c3c186ff025a00240088d51192e2e1464584830fe6348c2d38bcc800f07947ab8067089a11646458c950b8a110a002c1db00aa07940018007000a00d40968c7f0e123e6431f878d0b4e1fcc64585c9192e354624382e11f4931b664481db18f20744607c14318f92fee21c8fa30f5630ea00bc4a5015a0ba46a6801717f51afe275805700ea074c24281e5015a0b4435f86f724263e5c0c787d925e631ea5b4c2e91f6910ee0648066884f109c2fb86250b9d0d56226849116d2077c0ee81d3191231e463e83550b4e10ea1aac44d09220d5421dc1e5028a3244274843a86ab16c4640835517752da622681e50922016416d80730142)))) (q (q (ReplayFast.packedGroup 6 0xfac0ed81fe86c701ac63d80991916145c2978c3119190cee19082eb190601cc04b82e5190a032c02b8c7900aa0bc464481db0dee1ccc05d8093192601ac63d809919160cec2768c910b1a08c47838c8d0a2e30c219dc32105ca3214065805718f20bc464481db05d6320c039809701d600a4213432180d631ec083802b0032007c012802904a629f412a425b894e1acc8194231893e4d620e4c49f028f14bc2354119803e009405680bf03ca02f424c8c8e812700a40498c8102320bc4118809319020464178805718f2077404c8c8b09e201ac63d8107020a025c075802920921c243c681471f5e003421e85a704b60d5c32641478052072208cc093190200a46448119028e032c64282e5039307242d38254828f32240a38099191603ac02b8c7902324124384878d1f32024c64081dd09e201ac63d810500aa025c0148faf1a460034641843d05d6169c182825b192e0d8433986a31209051e04c8c8b01d6015c63c811920921c243c68f99012632040ee84f100aa025c0a38faf1a461e1a0a3c06b18f6041c0658c8505ca3d9c2d381c88233024c640848d190a032c198805718f2077401482571c96094a049c05718f2046419a8093191104661908c850132322c0a38c970b620cec02b8c7903ba13c404b80eb039238e47d74093812631f41908c850132322c0358c7b00ae31e404b80eb00320cc464383f921ee320c0398119017e032477d8baa823307742788f9681270c8464280991916051c64b85b10676015c63c81dd09e201ac63d8097015a046403980931c72320c71d83311912321c1fc838b07b90cee04c8c8b00ae31e407582e305ce320c64483350c02412208ccc0917560c84642811903ca0cec64741478642321402b8c7903ba026464584f1012e03ac174814706c50c8602b8c7903ba026464584f1012e03ac0658321192e0d8e1828f96864302646028c8a860b01cc03a8c9b1905046602b8c79012e077404c8c8b09e203ac7cb406b823201aa13dc15d1755046613d8c970232320402b8c7903aa01c404c8c8b012e03ac00f8025015a0ba40a38305017a039c6478483190e4cac3638c9306620cd46de8c88860b09ec64b805718f2075403880991916015404b847f0942129c24d86f7191a324c647878d060901ae13d8c9700ae31e40ea80710132322c02a8097190a032c2ac86f70f1a01ac25084a7093632346498c8f060b104c2788305086d01ae64280cb00ae31e40ea809700e201542ac86f70fb204646408321190e0cd4644833100d609ec64b816b0056006400f8025015a0fcc649836307f60264645805718f213c40ea802b0d4215a428b851b08d632321b1c0991916015c63c80ad02d609ec64b8c8500d60c84198811919020cd46448c8707e6324c27880cb03aa025c03880550ab21bdc3ec86ef0e1a03ac1b186a10ad2146c64d4363815a0f9c2f4837306c50fce012801f005600643598c1707ce0fcc92a8cff0729156602b8c7902323204190833519120cc4642806b04f6325c0b58099191600ac00c801f004a02b424784891926323435985e907f70f9c92a88728643321403580cb023232042ac80991916007c01280ad08fe120c05e8c8f01c2204a035c0cb04f6325c08c8c8100ae31e40ea8099191603ac05680bb05ea0bbc6448c83066a0dd4035855902ea123c28b8c930c3a160a13dc1191902015c63c8099191609ec1fd8c8501960c842e58bab066a1f8c64443fb84f602ec04c8c8b023232042d8805718f2075407580ad05c60b9c6418c89044a385c1ba8335179a13b440885cb1926324439681e50e1a323c387817484f702646458119190216c402b8c7901d6007c01280ad04f60fec05f81e50196072405e8c8f190a0cd424c84951912321c6498c8d07f2410480f43fb8132322c08c8c8107f61abe6028c8487f7015c63c81191902172c643833519120264645849103aa025c03880551f7a1f5c13d85b1015a0fea2e5c0990b96322a13dc0991916124408c8c810b62015c63c81d500e2025c07583310d8e072604c8c8b00ae31e4075801f004a02b405f81e5017a323c24c8495192632ec64641198052072413d80cb0232321213dc1c90d5e00a413d85588d5f0264645801f004a02b423f8491091e120c64b8c93191e0bcc4a980bd01c22e145d541c9805207241788c0b04a50eee35990268393072464a83bb03ca032c7e843bb9912072464a85bf077602646458c970b9712442acc05718f201c40ea844181d6025c36343bb8132322c64b849100ae31e40ea807100aa025c075802b00520cc42468c850196094c92786ef0176320c386837502ea145c89e41c9991205ac04c8c8b00ae007c01280ad0bae072417983bb08fe120c2ac80bc8777015c04c816b0bae072417981470b4e31e40ea80711916015404b80eb0056006400f8025005202b47de86f701421dc43c68f190882412464984a7017a15642258439082632341dd86a10b06132453e825287770eec2f48c828393272c2e5409980ae31e4015809903ba41a4649409980ae31e404c87d51902321c19a8c890e822eac0e486af0b4e0cc402a80970056006400f8025015a1f8c40b8c8510060fe464783e507ba0794350867124aa099c64a85bd0c9a325c0838c7b00e21bd240bc7411027098c5d547e385ce327a3eac74117561abc04c83310052) (ReplayFast.packedGroup 6 0x323c0028055192a02b41308c81012f025c2f94261828e005c5d5900d0f0a3e9c02a8c95044a0b5c3668621190e325c6368b6705ce3fe20f2c483002e2eac0f28053190e0fe46448c6d066a348c397890e84b70014056807d202a320400b8bab04be31fc12d830711620c0a12dc0171756015464a862104be31fc0ddc5ed05c647ba002cc8b028e015464a81bb0d3a00143108c9704b632042f088b484b70a4c23f80171756097c63f82af190608943a1400580aa051c64a8621192e005c5d58625191e11340f2918b08fe014c1308c8104b631fc643840507f231f4644800503a2493c641932f0db6348a130c0171756113423f82df190e10141fc8c7d191207443668c8d093e324c61d86a320221eb212dc5e10c7d06ee12d81bb2315096e1498055028e11fc64a8621192e1a7c15882bb190631fc111874283774264643414780aa32543108c97028e32042d88c8b0b4e3dc20a3c055192a2eb42d38055192a459c64180ad0c42325c17291b31ee2322c00b8bab06aa324c24f85f080ab005c5d5805500be372202ad173002e2eac012826704da320463f8c871ef208ac1a58320802f02b402d91730376325c12d8261002e3214174860f0179005e13081bb192e015464a917300b602b400b8c8f093609ea00bc26104b6169c00b8c8b0376325c02a8c9522e6016c056848308960c1417980bd0942051c64687ab08264daa130c25b0376325c02a8c9522e6016c01280a901be32141308c810b8e09ac63f8c87178e08ac190c33f18e1098602a8c95015602a48b9860284b7015464a917304c2320412d80a90156180a12dc0171916015464a8261190216b40dd8c9722e6302463e805b015a0c14642806b05d2096c64780bd191a120c22584a708262fec6494305990201545f642618376325c1798ed922c2006c63f8efb00aa325406f8de4802f005c0dd9145192d005e02a8c950376325c00b8c850b92098213dc0bd05e609861328c8084630b547d241bb83763dac64741bb8376322c02a8c95179642ec64241bb8bee06ec24b80550c4d06ee02a8c9522e6016c01281bb190a09941358c8118fe01041158415005d06ee02a8c9522e602b406f826080ab015464b81bb012a322a0ddd0bb190a316c53d8c791ed6323c6048c7d03ca2fe4006c483039e11242768231001a21ba02ad0bb190a316c7b58c8f03ca302463e8a7b18f2073c02a848704f6322c5fb8c91160e13b40dd4231889208c213dc27b190e0c146408bdb217632147b58c8f14f631e46048c7d0d7e4002182c5c521fe15f213dd06b1925096e25082e91a9908c60e784ed0de1051e2418c57185d04ce6438133190a0b9416c80731c260324198805f015a0d240028c79191e051c6cd8acf226201e4817880323b5051e07380ad08fe45cc80a413385b201cc70980c900be014c01280ad04de09a46438c9518fe0ee4115847f009e37d42228c8d0912322a095cbbb01ce323c08ccc87000b0cc41a4834306960cfc63c80051911026624882d5019602646418073026632442288f9513e232241a48c7909da076c4374099a2ce04ca04bc2f30b7e46ca04ac41510c9024e2e28da904a901ae0738b6880af2eac02b806b0d81015e8b980ad00ae0ba44a9406b80be329202bcbab190a098c5c28c80804b00ac04c8c8b00d631ec012847f091e12246498147191900961188c97064232040498c93003e009402b8c7d1812284c64f8baa80af02541188c97060a024c64981190256015c63c809701d6073c7cb42318126324c04a8119025601ac63d80991916015c63c809701d6007c01280ad046232148178c8f04b631f40e787fb1756353424f8c8d00ea3e5a12dc0950126324c00f806b18f608c4642902f191e04ac1908c81012e026464585b11856479c63442318132322c1908133980a320204ac12b0642320404c8c8b00ae31e404b80950462325c2d88e3b19120b9c3574095817604ac1908c810126324c04c8c8b00ae31e4075809503ca032c6478c850e260ba41718133192e320c38385b1080108c609583211902015c63c809701d60bd41778c891906076c19a902282570c84640809319260264645805718f202b42768c91025607940658119191e321405d858b0e260ba4171857b192e320c2d8890f0f320d8a095c0991916015c63c84ed19220c846408093192601ac63d80eb003e009413d81cf03b604ac63e8c891812163412d8bab0462325c64685b108260cec4a08c8f0fe61e2478c8ef7190d0cee2c680a9017640cc78383cb02fa35aa13dc3211902026464583fb191209ec17382f5190a301464b427b84f60c141f98c9684f7015c63c832119020cec643833107f6322404c8c8b09da32440498c9300aa025c05686f70eea092c13d8c851b7a0fe469d8c9684f7098c13d433b80ae31e404b80eb06750fee02b8c790642320404b80eb066a0cee19d8c97060a1b1a19dc33b00ae31e404b80eb0d8e0fce04c8c8b064232042d885f70126324c0358c7b003e0094056807508f2323424f852f017a3ca4813433b864232040498c9300d631ec04c8c8b015a02ec19d807300ea320c64682ef0a5e325c2c185b11e5211e219dc057088231e2190c32106760b9464280cb00ae31e41788c8903b6392a19dc32105d6320c039809705ca3214065805718f201541788c8903b61f6c391833b18fa)) (q (ReplayFast.packedGroup 6 0x455240bc0c125b1070618381c0902b064488b481386d247aa2bfc6a10afd1eb633c87ac8f97152c3e5481180de4a820c6c1e90319201e06d90d09007016c5a347fba4363ada3f9c49f19f91dde1ce87768fc7194c93b47d98c9e43f23ebc651214d1f5632d91d48f7f033c5b947ad8cae2252023c39f008d1e661cc92588f17035c868478981ae3562135c52f04d5012e0258f5a8f0f030c9b6478583aa4c8a3bac29726511dc61ce83a3041502161c580a701524d1c7f780f901091d0e0f591348deb077c35186f485e346b417887608cd3177433447418cce37c2399c5e7240d1cbe3368eb50ba216941798bc684e7176c125827288b30e8422c472d897a3d72334c66908623ff2389c66107563f6c8fe8f528e1f15040b688068e0f193c6cf46f78936024a378c54f13b91b367e793248d93198425b84f70f7e3dca360c5dd0496391235fc56d2375094e1cf82528d5f044c6fb42a38d92168214ec29d054637ca342c1d303a2205231ac0810a8e3b74156460f873a15340bf8ffe8c1b0e7444b4603a69e18ba300c0731f1917ce2cb8364891b12345df8c9c8a3b434c4814237851e08da236c4bd08da14747a391de8ad315a435c45cf8cba172e3278fca8b8f014480e83e111c1171624187fa8b87073c0fd45bf8b7e49aa2b4c409080e284c35b45598cca18d42db4497830a062c0f68532891b01fc5df8d7b053e363a20ec41d1e390bc61789084891715146ba445986d245c2222c5e7267e1692220c607177910f61d483b515e1109e24a846a88370e6c1448f2317ba419a202c39f268110060228faa87f729ac53b43f38bea28121dcd33916f10d8e2f28ab086ab0d541b18c0304be375a1b1c26904ba30021aacdcf17fe098c6e643498d2648e21a1c57903e61d82164c28907360b2219dc04f11fd0c863298ee6860b35c45568ef523a10bae302910085cf0c1c31742e58c1641e213dc65b16ae0b942a7923504f6196c32e8a8d0caa1adc1e48aff07b20e9c35a857311ea23cc31c8a4d14de27e434f90d920bd0b9632d8b3d149a48d413d865b0cba2a3432a86b707922bfc1e983d9074e1ad42b9857111ea23cc31c8a6f05ce27e408982e485cf48d413d865b0cba2a3432a86b707922bfc1ec83a70d6a15cc47a88f30c720cac3a9877907da0be487842e59aba261a13dc27b24690b7e2a785a085a32f5c1c7427b8cb619643068b5884db0e64204426b83da4a62130ced90bd9096e21885b884a70c1c203423387420e640c24231944e4d2405e41f98a8a044c8f684d683df17d483141e58bea02042a390be835b0a9481a8328828f12f4888413389fe3e3a095d1dd148904a63aa91dc8233493c77a85ce815b452c7dc409f875a49b204cc1f30b01025e14485f081270bd48a4405781f206b202ac0cf0461009e1d0840a804b034484e4017809237d2003c38b229e43d476d854d010900160128005015602a4051800719020b4416f860303dd001e012809f000a028c00b8bab015a009c64482d31e1232146478119000d009e012809f004d009601280551916001405580a90146015c6408093090e120464b8c8d0836180c82b8c948127001400b8bab191e039c64f4057800a005c5d5805718fe336c02a8c8b090a121c6498c970b9241b202bc00501520154645822b04aa17246668c9680ab005c2418491091e323c64b80571925009601280971902009e605805518f2001405f80a9002e2eac12982591ef631fc134826d190a325407380e30b8a323c63e8c8b004e1fea012c017175600940498c80804b026464280251912001e00b8bab1ef231fc01a80050256015463c80e7191e076c05f805304da3f349278c950466320c2e18d230db6001a04cc025002e2eac1348263013231fc1158c80819702a41294099800a02a400b8bab04c6094c64040259912025c640802500e231ec03a8c8d00e6320c00280ab22ce321c33a833f0c9a14c420f40258662015463c81db000a02fc00b8bab00a61f6c7d287231f32026402a8c7903b6001405f80171756014c01280ad191e44ec0738c7d190a3e441f58b7318f634f40fc4099802e2eac00280a50146009404c8c85190e0cfc1a58c43045631c204cc01702322eaa02ac0551902025e00b8bab0127097c63f82670251015601280ad183204e2002c00500aa320400b881280ab001402a82f32412001400b8bab012609bc64a4093812640f46454093802e2eac0498005012e27c46214097802e2eac049805505e6325c1758c8305e23224002813318fa09a463f8c8702b60262049c05505d62ab202ac05f000a032c00b8bab00a602b402a8c8f1f3a323403a809319161224209826f04d232545f98c7f190e325c8b08f95178e0d2419f834b05aa169c6448c790c9a076c7d28fa30872122c2288c93192234fc342921481270154647805f015a125c8b980bc80ab015464a8017175609bc0024055800a005c5d580931916120c02a85a70b7e325c16a8c1d0bf90156002801708b22eaa002cc8500aa32540028097190217147b84097802e2eac12f8c7f190a0154094400580aa3254312800500aa325400b8bab015a025c641807b202a354464040979916051c00b8bab191e096c646900d0f163e0c130809719020b5c48781e50d9a0cc45e98c78812f09dc12d800500aa3254056809684c309dc12d8c8d1916) (q (ReplayFast.packedGroup 6 0xdb480e805100c2310c2eb901300be016c46a8659014a0cf405886cf04d2097461040b1803e014405a80a5063a227419e864920260eac87488e0814b02d40288d8900c208f442a901300be017405283a706ce19cc46788e110b60eac884889c814b007c05a836d203a014480988d515c61fdc3b286591b12018462185d7047a215405980b100be016c367826904ba308405283e307ca171a052c0511d7e2274189837704ee4312030c01f016a36241b6901d00a2005401080a500c223542ed8ae30cb21fdc3fe87530fba0ca47dc8641061e22742d2824507ca16cc0d985b487cb17dc88041b380a23afc46a85b10b8e0e9c66b406180c2017c0d940a5803e02d41b6806100be02941f286750c0a17521f2cd8900a2407446a8ae30fee1d4c1978fb9113a3afc1cd8023241a4b8c46740a5803e014405a836d203a404c2eb8d89259e0294059830d00420054122805f05fa37a402e8d7d00b630340308df910460cc42f088d515c616c432c82490fee380436787530c3e076c1978dfb22a603b47ef40b580a202d446d85e70b4a014444385e71b120c448098239236e33543a888d50eba199c1258f31066e23841d3866b1ada4b04945432b8d221fb20d1c5030da2151463440b59462007e80983e5118a20a40fb805d00be0d741d3901d00b6068c19581650216362400f820f016a22ba195cd6f03ee404c02884ff065635cc2a283ef1fee231a195c20f0a29068e80983e5118a20a40fb805d00be0d741d3901d00a2231c0d187e909fe44620d1c1f700a2404c08581211b1235cc1f785470ef21c643a981a3033a3eec195808102d62274187912310a920a680e805d00b6211c0b3882909c235ba414c4ff0216014446384b71051231602e805b118a059c028888703ee017402d816502160f9480e865d2026017c02d8d89062231dc83e8e72918b231428788ce918b23141f2901d00a2221c32e84ff0cfe1fdc3d98d6f0a2a231c10791df0a8a35ca462c3e5203a0144443865d09fe19fc3fb8753108e042c8c48d888d131a24283850511cd1a26463850311890f961f28b8f119d174e2a68ee487cb404c05980b10d12174c1f290bd0bca247c1d69042923f014402f891f11a9174e78085130ba6155c59e4689816602c490883e520264844030805f00a2221c47083ad144a1a243368aaf11a931b62a78598944b017c02e8a248c2b18547944c698a06477a62ec269184d316e326838d22c91fa602d87e885df17ac2f882ef22c9203618c8313142d1f5e3eb832b0c7a190c4064c5781ba42e2618c6731861314e11585a48da70ea46f886d315c5310e11c85a498630f4c8744c2f93f6140c4f94c19983234b2615cc2b032e064c6a24c2b800a06446654c1d80f2369a60cccc10332064465547318a92153c26546e5936e1b92065c4150e6101060208efb015641440654c0f8d5e044c19640cb80823bec05491610c0a032a57dc78f160a140457d435386a6132475440cb80823bec05491610456032c40580411df602a42f09160981701bc03a8cb6981314ac24f841e932726844c9855b131530160b68d68959f03b45674c0387360e3a47ac65b11e930066bb8da107d6365a5ffc4bd15e9132632684c78992131c0174bfd890e12b2567c1db159d2fee35c859b0dee16625fcc36d0cde465a5fbc097094244025f9c21701d12fb6258862a97b720fc35d4ae58d1e1a4c5724bd7886232d25e9c2870bd92f3e1cd8bcd85120b1a168c2d1072d2f2e0c18bbf899204225d6c07b179d250e275878487ff07ac1c483fe8e071c0c4a1896097571a743ce840f042a024a5c2ca5f0ab6293a5b9c3c307320e3a065c0cb1df52da62a3854312d92d66176935a952b150c85a453788ce14da4e7cd49000915ae73489ce8a6f15242b585368fdf01cc1678fa48f6f01cc0378cee8f6318842f643f19bfe15ea056c3a3015a1ec41f889768f630e6c3f78962815b0e8c3f789830736257c49e898b12ee29243dd875b01590fc62eb83a30fde260c4c58a490f761d6c3bf87b10f7a1edc3c98501096e24f41cd895f06260e7c4b4869d133a10c47ae8ec11332117c2ab84a90b3a0ca40fb826907e11fbe1cf83a316b20e6c4af8a9512d224f44c587ef0ea22dcc5b447ef927a1fbc7dd4a9596b20e8c49e839b12be0c4c1cf896913161a744c98b85152a17c42f589a104ee17dc2ad8fd8970b4c04775911a96e70ea44a783a707562684339856d0d712da63718ed709823c6c0b5927d210e26842ab86611ea52d661d18998968f088c3004b3d8c0e46ea583d1891e9e27e257fc58515792b8e32c85db0cf92ac67048e6304ba38c2551c5db12e92a563038c3320bd2a362f88a7b8bda12842354a7785ea0f8a4f8c9850a0e25e200fc015003e016c4f84a6f82da4abc7dd4a318cf20dc2381c9430e0527c60928164928727c44a1896a94273cb450c4943876a250a457c3ef0ef21dec3a987f9115d27e61d492be93e30eac1d489508d9b1b3486d42dd85ba0b6470d49dd83224c92196d1770659272e1d58e4c92c71694488887e92a7040479e490f892e14e2481c105031513de25e855b09ed23d632e8657152923ce08e8123005d1e1e0e687868def039437b4767839a1d9a006c0d1001922d60688b0691630e6c662489580e64d0a439c21925a514660ec851890df1514885486584c6) (ReplayFast.packedGroup 6 0x46b41a183f0833f067c290417582ea43122b4c67306d215a21ebd19f02460f5a277c54f098213ba518c54712e5289e0548efe944b32846bf829b1b2128761678e1a8d7315cc35c497186de25c24f6c9770a0625ba1a9c21b0179023e06c808e802b00541a949e5802a2eb24edc0151839132600a84c8898f005426349d9802a2eaa025c015009523ce00a88f28f3300543cc456b802a15aa4b8c01513b11bde00a86f68e8700543a14569802a15a2301c0150c050d8e00a83628463005411842e5802a0b924a0c0151f39005e00a8016923f00548e0406b802a01aa049c01501250a1600a828491cf005453e48e5802a4d92470c015158d237e00a933c91b7005498848d5802a4aa2467c0151469231e00a9262879b00541e648c5802a28da3bbc0150eed22be00a8df4877f00541df48a1802a39a244ec01524a9221e00a902c90b700548d24855802a4062423c015228d20a600a91349047005462747ed802a3b8a3f4c01521a91f8600a90d88de700544a046d1802a3c2a35fc01520f51a5e00a902e8607005418140bd802a02f2017c015005d130e00a84c28d13181c88046378f72460a289c513095e18da2eacf110ba918de00a8d330ada1cfc58a85128b8f181c39f86b50c8e19cc29a90f721890f56303856d07aa1cfc3238673218a43dc93e45138432276a20fd16f0c6e48e21bcc36f242105d62f5817525c908a68638627002a19cc8e6907b0d69060e1d3837882eb191c20f8c092121017600a868f0d221a4c02e822911be23944718b2f0d12108c0ba817f030606044bc851308ce11a42979255005e087c1478f1d0bda0b9405f85c7180627b48ce8081172e2e345c98b9503be0b6424786f28b8f1a3c114805d0d222cbc0ba86890a960e0434f45138be20e149a04175802a1a3c114805d0d222cbc47286890a9646bc2608423210e14e4884846913da49540ba83970bda0e5460b839d0ad625e48ce85c682eb0054347869104522cbc02e88e50d12152c260853908ce11a42118f1d221227b4349828f0bd2144c3bb802f12f24674075808117122e645c98b9509220b842ff81d70fc21c340ba468984521a3c3488b2f0d12152459a469582262864002468984521a3c58f86970d2a44b459385e700462cec6ed868912f11a56347822900ba2c7c3488b2f0c7a18cc35f817f12f21b4448886890bae179c34a8b3a8da301742f883850d3d1afe347822900ba1a44597863d0c6614e448885d70bce2cec33e87f70ea644244f6924d1481144e2a585128d2b31dc52046898d1e08a40898a4085a3140c5934229802a08a43038d33267908a611482d100ba1a2430891c88d1300548b982290d2e18cc3448607158e43142f585151e2224445d48ba50bae459c5d185b1166e2c8c58d8f750cf51a26168805d0c2315242b686070d764314289c37f0d3d13e611e87e28453005428982d1098223f4894851109fe45d402e842108464954326867304522ccc7678a828453144c16891290a2208a43088b248453005402e822905a245d428991290a221084260842324aa1934339837109f223f427f86970d2a25cc51e87e304724d848ce85c713cd184600a87f50f7a0b448ba854b0a26108c02e842124aa44a427f863b0c664314147802f21522f2c2ab8ddc87af00542a584c10ada143c93e87cb07ae40b2289c61105a2152c260805d0a2614e41c285f08a27005402e82d122ea144a308d34105a1144e23488f307af0a3c86243d58ada1ad2168c6911652181c289864900ba0f5c05b80bb07aa0a3489e802b05a10f5e00a86110d2223341eb86bb0ae602f4289867100ba44044f28b2b0ce62a0489290c517da25c476480d9049602045c543d7802a1844348805d0a2608a4575866b165a233431983a707ae02f42588627242e18aa308c05d220208a4055830d25ad171e0408b908a27017495e8a27002a1a442898b2d04522bac466805d0c7a18cc30390e906c60e9c1e983d716562a0405e824b17da0cdc17c8f548a270054348822915d6233402e86330c0e43a435a83a707ae02f486c921917d908a602e83c321d2005411485130ae215cc02e83c326d20e643248b73051a02f410d8f368a2708a402e85130c921ab45f885b384d617aa289d0ef00b908a602e83c30e7d0176349805d1439017e2b6859a80bb1a4c55c869300be017455d405f80be1a4c34b863b0c66133411492d108eb19fc8f287f684531a4c3488ab7045218cc2b685490a26044c4aa820f23c2166c25484ff0cfe1fdc3d086110d261a4455b86970d2a14cc23184748a271a4c34b8ddb1569017e3488693156e08a434b86951566152c260805f1b7213fc55c84ef8ada49f439a89de80bf1a443498ab71566042c8cf8ab880bb00543488693156e1524114856d114219ac35f851317f5007e1c58188802b007c00a836f002a0174467405b8622042c63b40518b623a6a00ad01d119e00543448d6f003e36247638d7300430e8496f40159e76196c467854f003e017c02d85b310e60da408580511b120054443831118ee175c84c84ee802b005401082451e3e007a02ec51300b916ce287805c87df1bf4046405d803e017402d821902cd0d9e30390ec8387097c6c141b38dce066438840b5873a45f2059c483086d02c628b846a814b070c60381be80c30e8c161401f80c2310c2f080b5003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcaa5bac68f0d222dd2666c05d146248e2665c81f22990e3e1c781eb0729068e381850d07f6068c4d34cbb98fa32ec4b24cc5a28a3bbc3134bab975640cc8cd8bd7a10e473a24bcc2d092d2c3e9818e6a955745742ce4a9f8e0610f41fd8bd7137129ae05d904a89eb2b7c58783a9153d0fee27a83fb076a29ac5554cc38d1e1a445a4479b99e61e6a53acb1d0fce2c7a534d35f058514362868a7507560eb45344cc1a2e6130a65dc3ad18f532de4578c34995700ac2a58469121d245e30d86ba91f723ec48b4b0b88d2258a354c6a90cc62c2a652d25d0a692ec60408bb0983327a412589ba96272c4c5d741b38366089a4f6c6051ae227b455649d18c0a2742589cc1904be2c4a62ecc4118b90946128920e9943493c2df85ec885310a45964c4d989a307a64fc54f1e3d327645785f097e32fc433b4c5d9d1236d46244c4b9c16312c12f8e32989b38ac2268e2e988f3c442de85ea982b311c7378c1504c637f2623ce2318ba37ba613cc151c2a113470842519fd6094214dcdeb19ba0a6c70d4c25984e30942248c22984f114422b8e3e8b83309c720844d1c8d10762e0841c94e729cc59a4c45819207fa5dfcbbf189931066208c4708923112620c451188131366268e95089a3a3229fc53f0a8e263a4eec5470a7e24b2277c21113ba3eea1ebc50f07ae13ba02fc54900bd326e125801296bf08e48b5461986221862281c5030a0e141452145039476140c51c49818a0a2d7a4b6c97b130210c44b64c979fce42ec1654c95a6a24a9c8c58f3f1a9a39aa5ffd2c317fd324e403862a99232eec12c926b1cf1298e5318a5e9817155c35d433f8a920cfa5fec0d317f91b4e32c86d289ef198427b477581821dd20fec0d103f9171606485c4803f07ac00f495380e2302a1a8c35112a51c3e349870e88db14fc23641ef8a8e07ba003c1eb000d323e2538da48fa307643e8472f8bc61cba4efc0cf1a6100960e98024823f047c4ef48e59a7223920fec1d303f9323692b91aa99171a4c8c04c89985e282a142cf810509236e8b988da918f495c4634c878c9a3d5c26e8ff485a30b44282850716852ffe5ff8af29907150c6414c858a8e150c49c49c39d0239fc2378d00937326e44e14b139a5e2c4c6618dae952319645484c838a8e2602640c543148931fe2a18a869297151c4a54c7d8a8e150c4c249658a86259219fc209067d1bd624986f498f7150c2a389469523196c32e8a9094b329641614c798a8a044c8bc4c71847a278a634c0d7058d30366068e2498a3113c6284c0d81b60b1a5dfd31b188e114c743463183c218c2508c6570d4d107e508841e954702040898004942318ec26749638a92243a3ecc3e7081518de53281130c6e1d62114c39b05860b1c37e9030802b08a400a46138bda17c430d846a82fb0f6430991cc823704d408d817c8f231a3c31a4041a4724a443ec402d8cb2284200ac01522e6175c016842108460104043862d898606ee47988fc808300542eb81bb0c4e17dc7f8862f22e600b4210854f0846228416f830d1e7e16742d0855709fe409c2608821223a010223ac4030b390cfe2b7859c837719e401184a9005a06ec020868f0c9e177c55187a50c5906ee2eb84210cea494c856402d8cf2008c00a85d7005a2efc020927518d2195c0dd862f0ba208e415d869f0a920cfa0ddc015005a19e401185d7010e45cc25881bb0c5216941218f9f1e5a284c457809712c60b9477984f3260d0cfe3c8847483770054258802d067e188c0dd85d08f2349d42ef85030f210cfe1b4833e977f175c5df8415181931be103815e805b175c01685d7177d31a62ef8b68989f12c4257909a805b00b400e82450b49275e2fa89d694c7288c1d58a3284c3459c13047d98fb218e432c875b0652298a607c2551db24682526c5f5135911d623a84b9096e303c5264c4386d20f1c09b835c981f190c25c84b7181e261a60ed07312fd3036302880a980f17d44f34c038bea249a5fdc5f513512f2e2a38996926317d44984bbfa0ea16925d6c4d90c99005600a8bac94ef07ac53b4bad8bbe176c5984b73a5263d7a52cd031058d1bde17286268ba3175c2d2433fa41e45cc2eb82519a2a0b9c37b82528083177c52c40158cf2008c856804f0cea45cc2eb8015084249241288b72802b013c33a91730bae49ec212912d0a2a10542e88041223a3c1400a833f02c92eae05580b904391ae633983db0d712ea60858aa6974717d48b74229a2e6175c3038228954f2a9c05a4b99805a0a4201fc16302ce00fc77642df8a1e086416f4b97a172057a5cad09326192e4e34e890e971b150c2a3853f12f92e2e053927e97131304326434582c20d140b44b738986239a597c2f90c512cae1e783d10179221e58a88869643081c05e4b1b817a39f488f4b15809a139257fcf3f0b412b1e0f980bc955f03e40c54aa7a20a47e2542c31d077a3c0c86446358bea18d2537c54114dd09b61de826c8ad33ee47e98fda82fb05f45df44d1879215a2196c4b702260cb42684a819142193253ecf9b24164b12168c2d1163d29ce594855b164127b692792308c33044c63b461793da25b22c2c6170c3202f221ec58514e6161421e8aa68b0b2bfc1d48585150917562ea85ea82eb181c0ba90e88b67181c874873f0c9216cc1c84a378ada1cfa51acdb306ed0fc62b987348687) (ReplayFast.packedGroup 6 0x68e0d1867902ee0bbc16483df0b4a45cc2e888f505e20dc4650867b0fee1ecc1fd8e830a2a16ec02189a487f732ec28691df07f516ee796927b084a131c58542f185de068c33c8177059216948b98423084213042a58371215a3dc433b8b890b76138428782f1020204148438ca51716079c5cb42f1805e0bc430f8bd28b770f7c7418e8907f610f421889b885e30b241ef802f050e0c9c1788e831d123124749844d08790bc62a584c1121e13845d582f0864f3f9c85d82c485e3057c8618d55210d068e177817705922b6433c83df0b4a174447a82f124f63cb419381b71b2616ec1b885eb03462e347758ed51a023a0423990f885e31084546842102ee108c33c82ef05920f7c143861505e20dc427a8e828c2b05dc2119173050e130c17786790592169427084df215a29ec1b88ca11ee219dc32689030d3e0f7c15c82b125ee22a462b8a9f13850bc68b9862c85df0bc4367867905de20fa178c17705e20b269b0804905910bc62d28929188e0bc430a49298d9e49ec796883f0b4a19e41ea8d6b06e22a4241fc1771a5a0a240bb8d2d05061a9630386a5082e17aa372ca4f0a0a28f2367c1770b4a19e4367854b06e23284862869f20be0ac47b588a88d9f05dc21193610842184c14186a58c0e20fc2f54177a15a05da27ece031c52097472f42a1927224a48ee8946830f081c10b82e482ef1694650867906e245cc2e884fd09fe061c93d8f2d05421a94617817724d208f48b546a5a30e15241d2861d0f2a010c454461d8c4a2e6c57f42ef87aa4722150c18709fa19e42d285d112da49841778f65216e30bc576817724d21c1c8b583ad05410bbe27e81870b4a25b49a68f2d142649ec8ce8ca10cf20dc42e88d8325ee4c542f882ef115242e406e8d93061e0e346ba89c513e10bbe2d2934d25ee17c40c3927b1b064c542fb896d24c229ec7968a1309fa13fc8ce8ca10cf20dc42e8867d0fea3b5c45490b901ba364c2cf838d0aae27143528d7a830f13f40c384ff2252152c211842122e61a7c1d288f3113a367a0c3c61d084610848ce85a5194219e41b89173269a0bbc4b688a92172037405392c90d9e00a46cf8187074a1a7c27186e5138a1c0c987496d8c0e360a30ec423084245cc97183a5113a367c31644fd8cf216941b885d109fa49ec5098f2d132a498433d87f70f6618744bd896d14fb42dc20f8aa5169d25b61b8896c92f7187433c85a506e213f493d8f2d12f629f403d8a91808614546194a7d8b4a19e427e85d106e249ec509899524c219ec4bd88010efe1fd476b861f14fa353476385f5135d29f65a789d714fa17d44de497b8c3a19e41b884fd24f6284c796896da2e6461c2a483a50f2a010c2a485a5194222a43128b9b1e7e2aaa3caca79115e131c1c285388c3b169433c837109fa49ec50989951e5a46742e887951b260c3c6ba92230c391e5627e927b0b4a360c30491cf186a17c431086790ba20dc4509899524c219ec3fb87b31e5a467465086991b260e344548063217203744e28c030f2a25b44bd84ce932b3cb430385eb1b0622bc1ea8515008605a40b281e3027113f68b984210846265427e889d136f0e949a04995884610848b982ef09f918768708aa50d222e44503808113290bbe3258649113a0bbc23580bb015602e48b28cf289fb19e427e842322e618746cf86cf898633ea30ec67909fa0dc46d089b689fb108c210919d0b4a328433c837122e6174486286071b0613042a583d526822a442e383a5070a19ec2ab828f113a1fd43de88f32252341c0938145029227146a68ccd0c3a2f2c27e89888c3b2e745d0825f17010a8615086ce8c3749ec79689d30c3a186c1488c9c9a0f0a3c1c28109005d26de1ef919d1a0e3a0c4db80810e05368626c8cfa9b3f169465082369b2719dc0db4d91a2ce4a0a6c7d27b196d36268f885ec9b0717ac53d862b2316473a6bfd167115130ce6248e0904be09a47188e630c424d7253dc61f186506260c58189005202dc1488a7a9af717d449a496b926a49b44b54d778a9214d23d8c20b0f6135d67e287070fea320c63d89650eba3cc24d2c9a51c0504663028aad023235c25c3c6290822439c5c349d38bda17ac14880bb239d11ee33f87f70f42172c948869312c211ec4e94d7387f6141421e42a3840e1cd40f882a29adf0a1c7e34c258d3a143c6a14c1b84963092338c8431836308a2eac6070ce21752493c929125629244934d6b8c0e01ea6aec2a7257249b22f7c8451bbe17ba4c3c5ed051a02f24bec27708c617c24bdc98712f612f44be4c738c0e31cc39f4987897212dc4c34acb89722b2a6adc08113fd314e12b8ca118a53566589815d0665354692790c49a93181c2f685eb1a8a119c6a44d4d8bea24ba5e5d239179610c44c44d49815212cc0bc4d45a4f60a4269fc4310d8134f605b829082b7056c0ae81b286930d244e642a985522cea69dc2f519b534e62a3899c96b3191c5ac8cda9a632d045a88431163929ee53d8c349a5f02e40c44d2d8c26105c2f84401884e189a045c08b0802168230dc01d0036187430d8291123933fe98085ea836f3d5c0db491788d64c0448b4cfda16e43e2679c2e50bd933be0f890c3210d336e80282c10a6929e601784690be101ee2f6807b1cee00ba41fd22d08d61aec05c883e8acf150c56144f589ea159c53c4cd58bea)) (q (ReplayFast.packedGroup 6 0x11d20dfd2d7037e08241a9421b8a9e46bc10d86210c4a11d42f5833f093e231210dd2d7037e0824635821b04db0b9431541bfa3c610341e280bd09620b7a08ac021233a45cc2d2927b1e5a04540df8c350f62363c736804304da0f141fb8f33078e17b469380bc84db0864206426b873e0b2c3c5840e8477011c3c58049241e3fec212833d068e3d5a0dfd1af219209b41048e7c82ef0da400941158432464c13687b0822319e4011410d8bea1c1a009c0130cf204342a98023232247ec1b885a51942181c8628d4f084625b41ea85c704d604445cd8f3f22a204840df411191523dac315410d802619e408683a3215a49ec12b805b17ba325c01183711152225c5cd86a4821b49ec08680130cf2169402d802312da18346a4410d802619e489292df0742169461a87b100460f5497b405ba3220e842d28023112e181c53d85eb21da105c20f861a8027016c009810d18f649ec0bb85d10b4a13744de85f50e0e2a2c2308a86821b004c02d817709ba04541a48311215a49cc93d82570ba219e4910867d0fee1fd43a9875d249a0a848db89f5191221644f0810d022208ec125842b067249c21a4c05b0a0504562e890ad00b6004c939867b0fee1d4c0bb84dd24f6095c3d0919d1ee204548c491b700760c443fa875d0542170411d810d13ea278442c842b049649c44f98339a4f63cb42fb85eb115e010c4f090ad13ea3dc48ce8a130b4a118410c89f716261a8c6168e43086227ba08aca471272321451c89ab049617d4040847d19ba338c66f815d089a2ed2087c11322f6359c33d4013821e016c0098c7b215a05dc2e88a1309ba467408a8507128a2a8c4dd4115822a1fdc33d86390cb231e44a641158ea61ecc35784cf251a2492087c01300b631ec93d81770b4a137450a89a30a0e17d49488a1b08c2285a009c5d10cba043c33e87f70f66016c0098c8502ee13745fd8f2f1499043e02d8013190a19742e8810f24ce19ec3fb87b3099e18ec92d410f80b6004c642865d24f605dc2e885a508c2043c28387071481043e33d87f70f662a945208a4914a5004e32e90ad02ee174418883390d3231dc33e81150226043c3fb87f50ea61ecc3ae91b7069241cc8ef84cf09761374498824b23ba08ec415801289bb0e7c18382c9008e070414190d1100e1e2c053916d0fb10d262e8865d067219f43fa875d0fee1ecc3a9831118ee043c08981150d32016c93d90ad02ee169423084dd23be133c29e8349097646dc188865d23ba08ec279839f0592461c4ad8e27132113ce498882b1935137628389f1180625d41648e2712a90ce6856805b24f6095c0bb8679067247242e8867909ba0c1c0238fe70a2a305226ec5c10cba19ec3fb87531e9a24ba19cc5430671118630390c50c2a17ac183820b082e184420fc3c3122d0ce6856805b24f6095c0bb85d10672107c1a485d10cba19ec3fb87531e9a1ecc2e08927073e0c1c0238fe7182a13cc8b6441f8ba22a921a4c65d0cf61fdc3a98f4d0fea1d744cf824b0b8249c449a8219074e3fea19cc6790a0e185c2e8865d0c3109ce08992b11e99049e20f8aa51495016e1398177073e13742e88461008e0c1c7f383490f16102c1d38ec509fe1974188867d0fea1d7419c812700b60582230c4dd0dca0d260bb8273073e011c0e083071fce493c46b8c1484e70d248568bbb02ee0c2c13984dd0ba2243c33e87f70ff21d4c23084fd0b4a3dc485c86250ab217d44df4559a3ba279c60d8a0888c3193c4d785f510e509ce26e8461137e11841a484dd02ee42b45dd90ad0ba2197433d87fd0e6e0be44f38a09049609cc2d28f7100c618942ac44618ba2118426e85f50fc5170632e90b123b90bbe8d7909908060bba230c4dd135e137423083488ab3170462684df21311186913808f02ee174450b893b147a197404085f50cf61c1c3fe87f514be42b43ee87bd1776296c527824b0cd210c466e85f70ab20fe4605434989ba17448568461069223d427ec4ff0b9e240c31986590cba252c27e49038cfa1fdc3a991dd249a252c31e85ca91eb13742308177215a296c32788f515c50d26230890309ba26bc2e890ad09ba05dc497890f0a8e0d242e784df235d240e23084dd0ba21f8c481490f8cb2197454d47e38d023d843f1490389ba11840bb85d10c9e1a0447ac7f70ff221ce9138d410656288c76f8a5488c3137423085f5245d16e68ee8f6115c5118685685f510e6118460c85a51942467460a8ce31ed611cc72344618ba21a042fa87fd0f2642b426e84608857092c3fa875d0ffa1f742dc86690856004a230c9bf14121694650919d04963054671806308e61182439c5f509ba279c2e886810ffa1e4c2fa90ad09ba05dc2e889bf1412137c8d789cd13f6389c4398a0c8b9f24bc4df85470cba48842e7810b0d2244a450147e3847a47744a587e290e7271c8b6483fa526169496b8a7b09be187c2599087235e17b4054818500520a422d9c3c3073216ca26ec4dd02ee0b7c31285a489bb05dc33c91730b4a108421182df0c5a3dac43984dd215a185430f92cb0bd91b3e10d82e48c2b4b5c8b9860722da2fb453d83cd146d14361d3906489fb173c54d43fb8c76133c66142f18d1e1a445b741a383460172177c9c52186057a0d1cb83174a11345d341778b4a328433c837105de068c0bb82c91ae60f7c4d290bb09f9) (q (ReplayFast.packedGroup 6 0xce419f92ff16a60bc458f433f8ba21b347a0912b03ee24e40b58b1286732d0c7a08a42862f2afc5598ac50862210c22f431595fa2bcc5548af915ce28b48bf82f1886219c210bc4cf09ae477c25a8643037e043c10b896285bf16942f686210589085e2318277056217a497d837d0c5626340cb84a908ed043e4ac810f144106fe517810f12cd068e3d685d10cf61fd43de87f70f661d9402d807b0592284c796927b04c245cc2d280130cf2461c64b8a7b1f8e2e340c58277024e052c0b481bf0346057c09b9017042e0eac4d24217957e4be45598ac50e5a2b020dfcac914962d24807898483471eb42e8867b10021dfc3fa8ed70cf2068c76a85eb0bee1f9c97e87fa83470b2c17c8fdb1ab2255a0b4c4cf0a7a477c3218acb25f62d720abc16902c20d041a681b6829707dc0c38fc8824f20945ff84cf15e62bd457c8e8f15cd01ee10b85a500b6004c03d812707a635244b6412780f6085c02d85d1074e19e485b91c90d021fdc40087b30efe049c53e81a313ae49b44f9407b80264d5c10b867924f63cb4130807b1b1e010c8e481be80f749ec1308679042e016c85b85a50ba2472428a87ad0cf61fdc3d9812714fa068c4eb8b4f00f64d342bc8b45182a2ac40ab8de680f7174410b8679002649ec18e91c90f5a19ec3fb87b314fa14541b98f2d029642e485d804301ba01ec2fb85d100b642dc09381a313ae2d3c75d8dd5047a27ca0d1d1df1d8e17d4495414b8ba2016c10b90b70cf247243d6867b0fee1ecc093851524f609847b8814b144e2dcc79f81a305e217d467e414b8ba21eb410b8679239219ec3fb87b30a2a284c7b8919d0b4a016c0099319029605845cd90e70c420d340d185eb0c9a33f429883330bea249a10bc05b042e49ec18a85a4842f004c16f83cf07a20f4c1d391730b4a016c2e8831725ae085c05e82d117da17dc1f043178c424d342f6837f230d085e009805b142649ec18e82df079e0f441e98373074e3cb48ce91730ba24b5c10b80bd02962fb403485f7193a428c3f390f5068e1a044e288010efe25aa16fd27b0b4a016c16f8315874a1ec461a918725ed0b7e2d282df21762e6c17c801324f6284c8ce805b0ba2098479f8621269a17b48e691870a9209dc1c287ad0c3a2c4c27f867b0fee1d1c3d98927062a1a6490e8c84862b249c09385f524390b7e009935725ae085c93d83731e5a284c8b987ad05be1a7418a814b09fe16842cd82a309621f841468cf2862b1a7485c8f6b0086029c2ce87950b05085e103821682971eb493d82611ee2467402d85d1062e1a644b28c8516d231f4641867b11520d5460a87f710021a140a587470ea61ecc3bf934505e249b417e823d249a0ebc6688df9054e0c54140806f018610bc39d4217a2e6061c10b8986862f17443d6867b0fee1ecc93d82611ee2049c17885f509f10bc649386af13c227bc4fa82ef886209ae42186711821049e135812685bf004c18e8f2d0b4a461c34f839114f614ec73e879b09fe174433d87f70f660b7c1fd8013063a43e42fa892705de3b1c4fb42ef8fee1ecc4938ec713de051c48042df87f643e4135c5f51356477c4d64189924643248b3818884770bbc59a421b842615441d08b9483133b841ae417791e600bc2619028805b2a9401690f8822b0da48c9405b8b4a1784009821b084245cc21188a1022a05dc1b484ff00b6169485d823b03123dc453d862126ba15e46208a73189508ee1b4854b0476100c47b405b8b4a178433c805b0026045410d842122e6108c450817706d213fc409823b03121eb417886e50b4a174453d92d70c5609ac4ec826d0bee46748d7811f081a0e9c1f0899b05be172a177c50516c50b7e6bd8cad18ee0c4c56f423b89822e242a5823b0ce6047c6524177a15a05da0c4c3c90ce62ef48d3861306c23c840f889e482ef0b7c009821b084604542d285d10cf2110402d87ad02ee42ec31083170bd64d7423181890672137c270830705de14fc49785f508f50ce608a80130b4a110416f8f7102ee42ec1b48a7b0af23a5c7448e931892113453941898b4a18842f6842108460e641de828f191a36620bbc6790436016c00982df084610848b98177073e0b2c6b7826b0f1633042b58ffa82ef4b5c0099173022a05dc409826c82ef004c2d286790436110402d84210f5a0b7c53d862b0bee4bdc2f89167067205dc0c4919d04ee04542e8840d074e1f9c33d87f715621d942708a5f20ca27144b043398026086c1cc83bd11ae102c203815718290b7e10d842122e6004c21188a10982447411d854b0b4a19e402d869f05be0fd484c86210bd64d74233835d19de0c0a16fc679043610848b980130846228426092d7080a016c5c486730caa08ec2a581150ba20da4409826d194a1604206816b023e20fc1d3862b0bee1f9c33d82a18fee1d9452f8f1b15bd086e10d81150cf2472211dc399077a248c14788e48437004c33c821b0cf2016c2d285e1142604540bb8f2d24f645cc2d280130cf2098411d91af1b1e1ec402192d718864c64136c365042a09b211dc5a524f604540098555047618843d885eb0a52432211dc679002649ec13081771e5a04543ce83bd1b1e010c0dfc515037d086e02d823a837f16943d88c14822b1694009811506d206fa08ac013004208ec1b48114837f153c8b9821b14f605e40df862119fe) (ReplayFast.packedGroup 6 0x15fc7a942c1863a335a154c54313e5096e339825a85470c741e98cd685430aa45bd4109821235c214ec98116610a1e25880b7189d04de09b8c6e85030f8c160873484fb150c57b425b87a62f0a127c0e313b508a61148776848f4b5c1e6423799ce16c468c42319d4216c471e4229851e231a104c2090d9d085e3fb88010ea6076e3b2877f09dd06fe556924f0ba9068e13b8f40816f02dc1768cf2833f1304655418197d2125a0bbc079163505d61f8823082d3029c1144133826647220abc541033d052e2a485a0828f0b8437a413181a23632093c5450c6d02162a2832c803f021400f411d851222c45e44111812e2fdc235410f873e0c1c08a41099e222742013c20d004d023e95d8c3a81170e6418183bf080d01ee04789130c5d016e1ce9240807742b4009402d9e422792009c013007600b4339817d218a181c87485eb0d6a0f4c41b8c091dca459201dc111005b004c016867300f645cc2118421114219345c484c31a5a0a3c1438174805b1eb402d85d10cf200b4164803b011608ec40486e50cfa1fdc40087530eca1dfc0848505157213bc4b94109959a13bc4c4403b80b6022c009807b22e6108421188a10f5a174433d87f70eca1d4c01682c905263dc42d283310212043c5b18adf17b23ee47dd810b007604742f682df14d23f1c19386210f16434434e84c11712029c05f8ca502d6430c0c282a121c64d140af80eb04460b641a5827d06aa19c439e8fa703a21b0c21986ee823b228413b828721c6130c017816b2051043e2e880130662016c03d91730842108c450802d0592022c08487ad0cf61fdc3b2875305263dc42d2810f023a17b416f8a691f8e0c9c2fb86210f16434434e84c11712374c1f080a7017e077c2af8ca502d6430c8dc934502be0d2c0938fb921c60edc5a34127824e2ae208ec5d100b601ec00991730842108c450802d05921eb433d87f70eca022c1988109021e3dc413b828722ce130c01788f3205205ac8718ab9023a0ac4093ce4908622b6a08ec67b0fea1ef456d843109ee4d0456a410f959a0c4c0ab8b0082131eb433d88010efe1fd43de87f70eca297c5278a231466055c4e586cd1fb6296c51e887b0c860c6c2b0855f019e0bec21886c709f5022e03d802d0a9e108421191730c5a143c14382df1f8e022c8cf402d80f61eb402d85d10cf200b408483a525c608ec40486e50cfa1fdc40087530eca1dfc08785f50e0e4c9c9b1410f939a13bc4974109805a01ec27f801322e6108421188a10f5a169402d85d10cf219f43fb87fd10021d4c39b877f02122024372810f05fa08f47ee9321065e09d40fb82470216018c11b92d4821f004c21084230b4a0424372823b09fe016c2e8810f1b0617dc6e9922b14e5043e8b98421084622843d685d10cfa1ff43ee905b225200bc0858237051e31dc12385ed0c8217dc2da811d13f904262a78146805b01ec02d85d10212043c1d292e3268200b2087c3a525c626dc7e385f504ee26bc4e68e4f14190426009805b00f6049c084869d021e0dcc8b98421084622843d685d10cf646742d28331028e00b482d8b89005e087c11b828f048e0d6c1ab85ed0bee1884098811d26a612349878ceb09c2076c4e782d901da0a047df812c8263004c198814b091a4c3c67581db02620b64850414b925626b4500854723a5051e8b9862d0a1e0a3c2f6861f030e1682093c10f002601ec8b984210846169402d85d1029600b42a78146805b00b4093923709f2297a093c53f154900b64ee802d25221a44503410f802601ec3d685d10cf6016c093810922e6108421188a10b4a05a48ce91730842108c4508f7120b62e240178237051e091c127835b06ae17c42f6920508ce30b42fb8181017a3094087811d053a289468184f11a1104763fe87dd13ce096c5044109a2e6108421188a1268205dc01484c5023a04d4130810906ba43d47e34177914200bc11b828f049e0e3c8404127a2e601ec2108013084622842d2805b024e052c0b4d34d25ee17c4147838502ed052e45084c11712052c2b5834b0c162e6c14682f682972284260905b1ece08dc0174147914218b42878237051e18741a585f125ae2e248e74127802601ec8b98421084622843d685d10cf64b8c6c88237005e416c08786990bea280c0a38a0c821f17d44fd407b8026043c03d805b0cf20b24339927b02fa181c87486a50bd61ad47968a1307aa35ac604851500861934838833d02c9043e33c81272392043c3d685d100b6049c33e88010efe1fdc3b2875300f60b2457b8ac3169e2914277897e821f1eb42e881270cfa1fdc3d98765216e01ec02d85d10592133c8ef8643021e06fc0a58157a5f60eac13b8d88829726347638a52824f016c03d8a131e5a45cc2d280130ba2049c27f82d10f1e3f14400877f02961a74151815714f616642d09301030e17aa0abc2c91e5a06148b985bb0a6e012416f8283269202f20a5d1730b4a461c64b8a7b02ae07dc0c38fe0824f016c03d82c9142649ec1308f7122e616943d685d10cf219ec3fb87f50eca1ecc3de81a30d3a085c53d8b8d024e052c2ce9301204e17c486890b904ee0ac40b482f0842f1eb42e8867b0fee1ecc3d0876514263cb403d927b04c23dc4164917300b616ec021804905be09dc15882f10a86085a178c7ad0ba219ec3fe87930fee1d943a98315062e)))) (q (q (ReplayFast.packedGroup 6 0x179c01191cf015642e47e3803b023e17841428309046a49ec0b28677190d05968e780ab21a2128405c8eeb2602211467d84d909b646fc0b2848d06e221345be862a850b070c02085e70046473c05590d1217202ec20b811f0bc22114142804d08460ad4736803b0bce1784186869f0aaa086424642b5815602ec1cc90c0850b02ac05d87992181047e2f380230bc2473c20b8fc7017602e408f8ed10cee316a127c39b22020a2431082c6823f11ac0888d2e808301f408f8417008211ac05580b90ded010608f862f082e01f412785310b4a010402788e71ef21814918404180822442137c0ed17a901062d28239049e14a42988173038620e417c8417023e01f4231804f04de22748548285235e00bc326822d217617bc2f685f70caa443c15a84e509fe0aec16c851106922efc33f83710fee1ff400a87470f26297c3478041135d0d2652e8683177d0b6627f86550ca62efc341837105b226645bc879114150b6600a867f1d721fdc3fe86410c7a1d1c3c9804114121f544fd40418bea357c02082ad13120ec44cb42bb8576194c4b989e700ba18d215dc51109750ad608584e108aa28f4518805d0ca60cbc3ad8c070d3509be2d2824f0a5214c40e1826f1dfa0ad473a90990806430c1a4815e856b0aec1d28c3f004509be12785290d3d093e12790871221099e60e8998849f302429285a5023e070c313869f057617a4556863f049e07c4133909906ba4a54326814d0ced099e29285a5023e3fc434f82bb1f0a093e24f817303861602119c5490a5e093c2ce4173823e189c0e184a1239e17a40b989108457257c4c589a10e2625a20b9c62709423fc4317807d02e6038c30189db210d05ce31785a500fa189c8c382bb0a9212842ce856f0a5e05cc1818023074a4a541cb411f892a125c8e7811f0a9212c44888411210e18c44a04227a28618a20d9cc551d4e09bc733415ba056102c0d982b4823f169424a91cf092e244420383650966130484380e109ae047c115891f01f203fc5e3834b02bd047e2d28497092a473c48882330982421c26b866f082e070c0118f1d0df212cc07380e101b602fc2a58365252612a41fd84f70d3e19bc843804f0352099c1a6848f00b21c4403786e703a60ad4198816b0a96047c1b982850f7e056c894842d0216089c00a84350e3a27fa113ce571b2e0b646cd415b83520cc4270815b044e10d472b8acf1b2d10d600a8b770bba25da08fc1a906d21c443738331023e230c1d2815b044e0a4c0568037219e0054600843489ef125425980e70bd218a21fdc495092e12cc07380e107f508ce20b84950b4a473c48884c1092e421c26b8f1d0df212cc07380e10a964a4c0e186770d3e08cc1fdcc2918ea39441318e7a8467144484390fb0a961304443802904660ad4133842d07f5099e13384f318c6099461144f384de319a133ce711872099c71044df98be13ac5f544dd9c8213ac6c3442d89d213c46c5842d17dd135e3268f13020a247a24bc07d092e070c85784110fc112ee02e8a3f126e26a432781ee892f12548e7856f25250ad661e82b504de099c70f42b5986e09946104245856a3c9c12241c38e7e181c24f81c30c4e18a48e7857711b5070e2d1860708fa43a433590c50ec219cc764873f093e211403e803b239e20dc29785770ada070c3f6830310aa0b8c7f6837101c62c3c28a84e10ec612320e1d0e90cd61d843398ec922da101c1b284b301b622a41b88ec9004e3fec8d79229052200a493d8139091a042c2708c1503862a4c4ff8ad117722942246cb13129e24cc49e898b12ee267411e8431049637b223ecf6b217618aa23dcffb073e0f220b9c5e702e5100602c807509123e921c5c5e513d90c2698989d2838b10046a740e5845a0c240728f3314e2008c34f8607078617ac2a68f6f084e11ac8c5916c81cb0c240728607004503961c581c5061208b423d854d00461a7c35d877122da03947f4447b8612008c2f593010d750e2e2a88309045a008c34f91250a160e847b78c3526261aec1ea922c838b0c2411681c526760e2a200c5e908010e2e796891f1a9e008a184c5e7038a4cec19d8f6c838b08b41489143061103962f380a9228203940bf838b08561cfc01140e5815245041ce80db01ca187c0e2854d0bd63dbc21344618bc227b2226c653047a2f42219c65317a10b4616889b087130e2489742698dfe1e0c278848f100a1bb20e1c1c304d210cc12e867109da2f92219cc1109da2f8a134c84304d2098c6bc43fb96c62a3c1d68b0083870fec2768d7d03862f9a217c2fd1ab910ae7908fe8883f493c5dd82c4836706cc38144078152422a1fdc6711bf10f3e5d783cf089a32d21fac66f0d150fc683691450d690f6e2a68ca487a300541f042d7a02e3f8c1634225844a0b5c30043cf985636dc6158cb91a6d0f266348a58878f2cdc2808b50878b15243ca9186876f108431643afa4f60952015d27b084a00ac65b4361925a24ac2ad893486b72cdc5b28a4916a10d5e11e808486ab19cc30390e9218a1ad42f583db07a64b9424f83538a5615ea17bc5e105ed0d26270816686834504679433f8ce643a486283d31e650ce6072815e865b13040279244862f130458a8316864f2e240cf842311410c5e2108a80862b2d44089899c8313062433a8a8485ef19d45568be10b990bc62ab870e85bf) (ReplayFast.packedGroup 6 0x47fa0cec205004608145bd910115c20674314862b14c200145888921133a0e5c3dd8bd30bd629ec1ad841711e6467a102c6bb0ae606745f6862b095e24848d080bc833b4404570800516220be40ce8b7b1fb61de43a98765040a2dc437e899d02da084453042058dfa29847dd810b233e0c520cec30122022b840028b1112421bf4530899d03061fb435c857315421aec35a81eb0c8e35dc5b8816d160e042c47e8314830702e42b88bda800b060c5708005220200140c18ae1040a17dc530819d15420f0c5bd8663074e0c1c1cf8289058608e45e2420d860e0e7c1738d1509360efc06d8bcc840b00147fd8307040a0854106862b12420b92106c0051ff60834102821b03062b8430f910084370014183839f05ce345446783c8830700141cf818316a24b8c5bb4183800a29841cf8435043626740ce8aa1000a3d343ac871f0ea21b8c089839f088a0c640b68182843700141cf92df16ed03f63508022800b2ddc530821b133a283c0ce82f1235e153c8ce83150102001450c832501f22fc407e42f186162dc45b284bd043626745308653141e2b848ce85f501020d5c17886f086af2dc44ce8ae102da12f42a08a6116a20c5443780050e361c5c5578a190f6a3d1407b8e070a3e13ac64c432b859e04c2185c30b141e17d410d8d39033a2a845308549235e2b8432986f107ae155c5bd83b50d510c2e5a8819d154229841888a0f043626745b283c706ad086e5078a610ca617d40ce8aa123ba3ce41958e7516e106760458ae1033a298410683690742116420783a7060e0c2c507823d0fd605ac10d8b76833b022c5708a610ca6067450785f51a721a4c3aa819d141e022c570931f14c106761cf8307022a2dda0c1c183033911162a0843596ee461c5b8419d833a06840fb80811ff6283a216c68f244910262cf9173030d10167588a4087f700cc46543f7832e03bc038805909220b540508705016205c21dec499158d0ec6039908c86f3145c2bc435d8d3a0fdc2ce41bd842a276a0d5c2e10926401c35181bc83130ef41b4818881170da41cc869f063a36b486483bd0f3a102418581e103560b9404585eb08ce0622179d10310dd0afe5ee82c8852b0bf411e920284a73dbc110c5e30cda49245e380bb05e63c7475a407b94760884574807b04a6110453f425384a601ec1108ae90bce0de2129cb2506122c8c2ed8b5f0075059611c803a823b0594129410d97ba047203dc2bf13c62c9c1108ae906122c8c11e807b156a3ee43a8875b0eba20040868a7f0e662b8c592410d876a1d0203dc2bf13c608f414a896f04422ba41848b230732043459287330bce29fc94d824b06ba0ec44f1896f00f60204002851d199d0ec64f1896f26824b8c03d8a730af20204672435d84422ba40899251162d04361108ae9235e14ec15f89e3164e0c2459185db02190afe1108ae9057e29fc1ae935515690d76593835d164a0c2459185db22fe08e400942bf964e0d74592822115d20c2459185db060e389c8b58ab504720afa1aec22115d20d362f3834c852b088457480230bce0a541a6c36f04a10a561108ae900460e8444b88ff01ca3f1a110c221164e181c14a433f8c0e237a14ac5ed04ee088459383091646232446f8b25052a2ad41898ae30da61fdc53f87651c1e473214ac8c911be2c942f683091646440414789e3067e16e453f422186122c8c3508295156a08842fb85ed220209dc4f1834d164a008c4b7823d15c60bf43fb88010e8e1d4c3bf82a5065e06647ee434da20211142f64221852a2ad411092a314fe0c74350834d074e0d745928023002a25bc2a387070bea335c4f1435d84424a8c4778a7e869b0f444778b2484430a5455a8309044208e41a691ff05f20afc638434d875a29fc11c88ef00762c9214ac30904420c4c1d5834d047e1a9c11c8819103e1d943bf839725f63f6c4b7827705f20a5403089e2869b17dc2f682771e8608e42d288ff0bae3d0459243098c0a35c45568f110bc248c4405924e85770aec59d425d984e304c22b84491821076e5d98bb704ba2ed203fc0410bce0d2401d8a3f069a2aec02085e70076118c0e18b3b0bc22cdc011897706ba27ac32f807d082e0c240ed807f008e2bbc1d58397103e1a9c2fb85ed17a609dc1d890651b462c721d8c4230c5a2cca1cbc77f0eb61dac277430992ee1e8c3cf87a71e721b8c3bf8a6509de2c745778405084e0c220edc9770a8e197c46e88d908c611dc254830915de0eac1cb8a65163a0ec47a9881903b6207a1d8c3ab0cbe237446c8557076208447bb876b0262207c2fd86a6876305ac0b6908716590e5e1d587510ea63b5c3bc8fdb264a0bec0988f5286130c1c184435d8a8e4c7c2fa808120c21d5a1a6c0410bce0d2401d8a3f0ca6070c011897700ba118c16481ef13d509b6102826c8693168c020430d94823ee455e42b58cfa3f1415a430988f617a487642d995de2cb459d8a3f12ee2aec0b68d9485770eac55d42b58cb22ce208fc11f082e109c916846b056a128405580bb0c560da418642b5815601f405c8cf30176070c02085e700460d7477082b522820a4401d927b21720aec2878c6c85770ee462542b5856a439208fc0410b46047a142c39b051242020b2c371042a3fea08fc1c30082179c011803b239e02ac85c90d1023e0b240238371134e269208fc1c30082)) (q (ReplayFast.packedGroup 6 0x9414c80ab050210ec001817f1c521acc1dd814b013105fe02989df02fd0a060738e2f042a38ac241835b1c62032c60f86df0f5e23a213ec0a30156009405482811bb2211c70e80cb183e01bc02985570532039c71780bf173e11bc23884731c5a105c0e48dbb04fa38dc24382d5102e1b5c3cb87db0bfe17f40eb929e84fb00940738e2f08de38b420b81c91b764c046048837014602ac05482811bb2211c70e80cb183e0a642f48e1b0c9a0b3c14b86ad06ea09f413f437586e60dd471490f31a750a060658c1f0062009414c80e71c5e10ec36e87290725064e1408d528197064c0658e2a8327035466e80dd1bb20d6c718802501ce38bc2378e2d082e4c040e485171b76064c0e683c7102a05c46a980f507410f1e38a83bf8f5e22d21dac4ed074304f46c2435b874203746ec80df1c3a0d6c66e806f01ce38bc10a8e2b0906016401280bf0156010c2378e2d082e4c040e484250a2e36ec27081cd1aa620541fb87051c6e02842f48a1c874300941ad80e7014602ac05483951bb2211c8b69032872b337460f80e71c5e0c6439383938f0e11bc6dd86c51c590d6e06a80d90352036406a827286af0e9c1f589df081a22da10ac025015608541808cdd01aa0c9606c81a8842b107483640e381ba307c07182151c3909ce2d188a8826311bc66e402581ce38bc71980cb1c56009466e81311bb20c2c102c27301c6387406e8c1f053217a470d820504fb09f439e4205a21a08146f5432182763612098c06f00b2039c7178299026209cc0738e2f0642307c06f8e1d059e386c2f4830a8643074c13985f701ce38bc24280ab173e2e8418c87d308de11c42398e2d239e17a428b82dd0aca3da42b14319853209f2139ce3704e6387406f8c1f01c6376414c80e71c5e30ec3d5827d8db6205a139c06f00b2039c717829905aa2ff409887ab1bb21b6c06e8272804b032c7158e33004a38cc716807501ae376406c8e1d00b2039c717829904fa0cac70d427d81b2035445482b70b464a3a012c0e71c5e121414c80bf095a035c6ec80d5183e039c7178299017e009406c8e1d05aa0b3c13e8e36804b014c3d587a90db600940018066862b039c69a430b88de38b2180c0e71c5e0bd623782f19e2238b214cc0e71c5e02ac14c8e3108924144715429981960a62154c1991f122d5214cc0e71c5e02fc6268e2b01be035406e80590906112c70e8cdd1bb238d403782990daa0aa471b82d505e10aa606f8e1d01ce38bc06e8dd901aa337414c86e10e720aa2178c6ef039e0b0e0a48d848553039c717846f1c5a17a470d85a3221a37aa14cc04308de38b420b8299084a13846a94299905e168c6f5409588b6114471a80951c550a168358e2a8503063c0c98dbb01f2157213ec5e91c3509ce40b8c1e81cf039c70e80e1183e085645482058b4621920bfc7a911d102d610280b51ca6320411e828118fe005410a40b5840a02d411e8c80816b3204102827304fa0bf493c90b70d320a0463f866f016a159c2b48a1f21d6395205ac39d063a05fc05a8395074e09dc2174281840a09cc13e82fd24f242dc34c91dd20fe41643ab8567074e1d2c1ce817f256a0e4a10ac27304fa49e485b8679042a1fdc400803b0ea61dfc11c832f1f72042c553856684e742dc29d8f34842b394c33e865b0a862cfa108c1651f71081615490b70a763b920fcc2390ba106765a08ad103f229420bac1d10fb5017e53287511e8a1b8c86b897d21c50016530805f02ea2b8414482bf218a08e4120824316f6017c0ba8ae1000a2c4449091010bee0a2479192a314f22a8418e841a82d305a402fc19d1a720674507805f16a2298418a85f50435017e5308653141e06744ce800516220bf411e82051fba07dc5bb850f04222dec02f8b710d2218d2108c005162206744ce8a0f05fa298411e86530f2108165078a61047a001458882fd033a26743bc8747176106765bb855102ea44545704175833a05d20ddc6530d261a6c3b58c8b04720c8483282f904ee01820baca0f02ea2dec5308313000a2c4492687510c0e4314371827720ca3b2c1d391cd154105d6350802302e906760b48b7682eb001458883ab0d262984329899d072e207c0ba8fbb13aa1d443a986e30ef22ddc8328f1b1fb6065434d829902d2283a0bac10b062a2d9416f8b770ab6467c5b84169800a2c440b483a7033a05d45bd83ad042905d63038174833b05d40b4800516222b841d5860716f505d60b483a7000a2c448808ae107520eac55091cd16f505a60ba8b5102d244045708a6104221bf44ce41698c0e2dec37e81bb000a067417a85f7162205a417c820482d30e6c8c380051e460a240b48284843719443eb41bb8dfa05d45a8899d14c208445704175833a0014490854f22122b8453081bb0bee0bd437e899d04e61d447dd810b0a1e23f4140864702e906ee2a7910915c2298437e899d1a722d9410d8b71098224845e9819f0375086e0b684bd1e361da43e68fc10a4106760ce86fd04362d442a7910914c22b844ce85f704e61d447dd810b16ca4514287919f11fa2dc425a84c50a8205b40c58f1b1b8237143b484e9236109ce76b86e31e3605ac0b68b71210e130493e85570d562dea10dc6fd133a29841088ae1073615148c38b71097209cc10ac2c1154108460898545099a29943ac87b916ca0f1c8da42058afe) (q (ReplayFast.packedGroup 6 0xc06c84171c5a434409840d9899a38ac07d8c1f01ea38c4224814f01b2337207dce2b01ea38c422483b500f500c607a8e31082a00c460f813d1b0a052c21f8e2f01f601ea018c031087e38ba018c14f19ba00c420a80f51c6202a42378e2d00fa127477a88cb000612142438e331c6e15bc2c28446829f000c02290828197011400190d11fea032c66e40f5808a13845094045815203d466e8003008a0fba0a6cf6b183d03d607a8dbb035e4b7c054412f9c361dd470e40f5825e37640808c1f01521e1c39386db1f32205c0a680f51c6204fe22d84511c6a38ac2f08eee81eb02a4270858b1fea38cc09f84151b0a38ac07a86ec829b46a48358c4c825f04040c780a9034a080c1098dbb06420754097858f0b2e38cc71889430e021c3498b85170a363bac716412f983e0304029806f1c5e04bc090848309020bc4715412f9c5e307c36b846f102e38b47888c4c8243075437f870b0fb63e4489c82cd07660cc41b983dd1c51038e71b82d51c39035639182fb03fd00463c186ff086e00440974055800601541698e370da238a2054c003009a038c71581211c62035471984e90151035609080d51c6247240718e2b007e38bc224807b076a13b46c2813b07ea2c3a01fcf01093242bc7d681f1007d04860a98c1f01aa053c6ec813f1b0a14540718e2b024238bc2e284f11c66179c0a6412180063fa42f38e331c6a13c4229807a81cf189413940a980f6114405440e381aa013482740d58216133406a8e2f09c238c40718e2b01ce361407d8101183e033420a812102ce28f44b981f7029614243e087c30dfe1b743c28817265e36040cd414b89d641a4719410180062c0a07dc00308ae2c0c60f40e789c238c406a8e2f01ce115c09e8c1e81cf038c715906b02423c447168e330f962ca477091a281c7138471880d51c5e1124085807b09d213b42738e331b0a04840f8907711a628f44b980e301ce37fc2c040e78a9619cc18b40e38af22ca412d8a6f1571036640b86dd0e52036427484ed1c66361409d8dd90f0e36ec23781c91c59036640b86dd0f86142206ac0032526101c2598941093617aa054cefb183d023e228804a80af1144276804ba042205a01cc6231c3900d621f8e2a804b100c003c2730351000e0128cdd01aa307c06c8e1d000e38cc0718dd901ce38bc14c80351c36000c15b88a8806b014c039832a8007009466e80d5183e014c06c8e1d000e38cc0718dd903a6039c71784850006192432580bf015208d41488c5b070e36ec714807107d63e1a012c02501ce38bc055846f239e38b2012c025006a36ec01c8cdd032e354c0268003004a00d46dd803919ba065c6a980fb000e421c8224039800e000c01a90871b7600940c780d71bb206446a980fb14cd00d6012818f01ce38bc0038e33090a000c053810507fe0614714838d03be386c01a8cdd01aa036406b8c1f1c3a376444a83eb0e52311201ac003004a063c1ff8e29020a029c0c2838d1c36001c71981df01ce38bc24280bf006a387406f8c1f00a60c646914035800600940c783ff1c52001c71981df017e0be401c8c1f01ba376401a8ea28073039c71780030c92192c031846f1152135c7164025807237640128cdd000e38cc18083151c5608147164039800e38cc0e980bf03f600d60038e3301ce38bc14c808e804b039c71780071c661214001829901aa036406b8c1f1c3a3764029802506a238a41f581fd06ae1c8a012c0e71c5e001c71980d71bb2036470e80d5053202fc0558d850b861c9c391872b0db609a43d780251c562ff42be85bd1c6d001e0038c1f01aa33740258dd901ce38bc053803500ae0c2a01ac007183e035466e80e71c5e00d40658038806b039c717804b1bb2000c0518007183e035466e80df1c3a355c01a80cb88de105c71640a383a2073c71483511b0900e606a8cdd0006192432580a3007200dc6f58d5301f6200a02bc1990325001e0258dd900ae36140e7806300a6000c0738e2f017e41ac7158483072a036470e80cb0db61fbc70d8235000e01d40388e2d1b76041400b40078006018c0258dd920d638ac1ca80d91c3a014c02b8d85039e039c7178483017e032c36d87ef1c3608d432580a7020238a402a8e37070e323c08291bd000d032e03180ca8203018c0258dd920d638ac1ca80d91c3a039c717848300a6277c36b80cb9152168c012405780c6014c0258dd900060a640738e2f017e029c1a88101027238a418f80571aa600cc83580671c561b5c241839501b2005c70e8e2d00ea277a02bc003014e040409c831f06a238a40258dd901ce38bc051804d027e470c4508e311c5a01d42408057031e108450c405783a2039c717929d02fe1c9c70e831901b23372025c0a3015602a44238e1d014e1fa466e80dd183e000c324864b0532039c71788170dae1ce42378e2d082e07246dd8035101e065c6a980fb009a00bc02582351bd6443470d4035800602a40518293053e0a5c6f58e1b045e013c44e8290804b307c14c8817064a3372001c35b1c62032c60f827d19ba035c6ec80e71c5e036470e8053004a0a6405f80a7014608547158483029638dc16a8bfd001a232c3d48d85000600cc01a89df0fb624646a98deb1c52073407b83591b763d5c025852d00ad052e0738e2f042a38ac241827d19ba0d6c71880cb183e035c6ec80d91c3a) (ReplayFast.packedGroup 6 0xc01c8c1f0066032421d80830dba0b74394804513c900e601b8e37001e38a402a8e3303ee00c4001803d00d600e416e89e503e2058a035ce3300b20a1201ec0d1019e01aa01cce33006e38dc253800f1c5207440318e2d00ea00c46a980031f7a1f6c36587230072337403b803d0146063c0c880891b760a4c0f680bd05d20bfc70e40a383a2018c71680750fb61c8c07d929d00d738743118e2e807307440188d530332031c07d8038806f003c71481d100c638b403a80311aa60b840358cdd006e030c06380a3029a020e0298082814701547188e330146307c2288284814701ac66e80c70062354c0cc80c3001e38a417081d11c66018c716807520d638ac02c86ef0daa40ec0758bde81073dfc21d406b801e38a41708e33000641ac715805900d638bc24c9305100e0e8c77884b280d707440318e2d00ea000c0689047031e4342007c0a3029a028c02a8e31027e03240188d53006638cc0f9800301461264414843b0db21b540078cdd0332020c035829a801f1b6437d86d70e721b6c06480311aa600cc02981f3000612644148e1b074e01dc98288070da20ef435f8293031e38dc1668e1d16ce0ec413f910d001e073482640a380aa38c40188d531c5e028c1fd8c1e8147031c05140e79c62112414240559c6641ac02a80e7018e028c62640e79c66000c86540a39fce337202ace330006432c0188d531c6604bc60f80330192019c36b870b0dfe1b6c0318e2d20d638ac244805900ea031c66e80490146361407681cf025a1f6c02a81ed03e636ec71483b3206d028e71980c719ba012403b807b20d638ac0318e2d0912104c0188d53025e307c01980c900ce1b5c3c184390cca1b6c02c84ff00ea000c5cf8ba103e201540e680a303a236ec71480ff21f61b441ac8e371eae16bc017821f0d7a03c40798645097d015603b80631c5a122402c807500061f6c1668055017a38742538e370762454470d407d91761bf44e4406381ce3374063807d1e22125403140e78092000c7c990b3082e47ec212407d806201f466e80e7007a059c07a8e331c6238ac27480e700620494717813b00f5039e07a8e3308c6039a07bcdd91e4a201a07ac07d19ba000c85988371dca434203ec16f018e38cc03e8dbb0a5e3baa03ec07d1bb200c46a98199018e03bc0e680f7020101f6718807d025e307c7888e2b08a2205c0ba8dbb01f203d40634175825e118c0738e330a5e1dbc063416f88c6039c0188125018d039e7188e2d0062354c60f803301ce2a2471740e780623bac89480e71221045e810806681d703ac6f5829f1c3a031c08b8e3502de307c2298e2b215a3bba0b7cf6b018d045e31280c681d737ac14f8e1d018e03ac3128e3481d701ac0638f6b0ffd01ae063814d018e00c46a98037102e203c2fa86d70db21db437f870b0df605d470e806b1b76188c0188d5301de000c2f6914305c60dcc2f58941039605ba035ce1d22e601ac31185ec80d73874149804f047200c46a98277228608b487a82e306e638a434b8e3301d6045c15387491e7246dc13790071b0a01ac71b40eb8062354c07580ed115e36142f5806b83d201aa0bac293009e0a5c7f98e1a82cf105c4858ef4827711247888e2a818f031c097c0032171031e71780c7183e04bc40b86df08de1ebc7168f111c56120c256412f9c5e0bd4626406380c617cc6ec40f98062354c0cb80ef0dae1b6438586d502e200c46a98197000607640eb8e331c52127c42d8823025d029600190531fd236aa031ce2b092a000c0528063183e437c2598e3301f2337401e808d0dfa22ea031c0311aa6032403186dd0e5204ec0a7c18f0332052e4038cdc8277125400184b30b1607ec0e98e3280c703240188d530066018c715806708a604c60738e34814b00c46a98dbb01de06440e680a501ef1c9438680f502e102960fb8e2b014a307c06480311aa636ec0e6819103f502966dd84950062000c86f84b31c66164407b8cdd007a02947c941018062354c0c88e310202307c092c41700863192080c0311aa6073494e8e2f222638cc8358eeb1c56145c228876681f7033c81240f9892a01f400180f91bb2165c0f089db059a03ec0ef8e2905da024e04985ec81f738c4037849500fa000c07d80c51c3a01ac42a85ec81f713a4247805901ea4ab207cc06f091e01640188d530006074c0618199208e07ec166872712823e640f48d8509e206d207bc0311aa600dc037848f00b203bc0ec819701ee38c42cb8dd901861e1c6ab90470e4a0a4c166870d02e240dc28b837304f2109c5cc8e1a81ef00c46a980ef091e13a43e880f58a2e3baa06ccd8501da1bb2065c4e909e20b0c71840a988de109403cc04919b901160188d5303e2079c0f68d851bb236ec0c885c2806303d471880450152000c0188e2b00b2032c717880719ba01bc06c8e2d091203dc0808c1f102e030404786d70dba13a427687291c66361424c858f03e2376458787871b7601e446180bd16560b340ba8e2881ef00c471580cb1c5e03d47188451029903660658e2f006238ac07a8e311ed6307c22880f5019638bc7b58c1f008a201c66e80311c56013471888170dae1b7437f87290f860364266812501ee03e46c28dbb09da1e1206cc0f51c62011496d85091b0a13a407b813b1c6630b407d40cb8062036406540fb9b761e1c6ec40d9808a))))) (q (q (q (ReplayFast.packedGroup 6 0x260c0078db0802f006400d804b1736247c2d286210f6217b437e82b1002e461c0c191ce802f00f419d80190036012c5cd82f9123e005c021804d0846169401d83af0c4a18843d881690bda0ac48c3869f239e4c040c580b905ae01fc02a843100ae0f3c2c98c5d04ba050c02f8c6104be390a02fc4dd04be137a02bc993045501564c58b5b14a22d04568805382da017a025c5eb0c4216942f882af251d01161e08d60807f089c2f6403d936a4632017c0970482090c7918469005d00e6125800080672cbc7ed400f931610c44bb4007801e23bc0034031800e1ccc0074007950e00c43b98007001e0dbc000927b04ad00c600391d7001d001e57b8a87000e27cc01c8239148a46dc3a8875d00662d2c0188f5907362b0a019c00713e600e411c800f0bce021c33680331f9a173201cc00f0bce2a1c94b8b4b25362c647b88d3f167d00ce5438af7001e23ac2f283630c522d3c2fb92a3148900c657b8b4b000e27cc54386670ee6291418891b70ea21d747ac83371e622b0c1d3810d169d003e5a6800f0bbe2c62007cb4d007608e40078a8722d62912007cb4d001e2bdc0188ac3006617dc01b8607169d00de1d583d080672d340078af700622b0c0198b4f148a17b413b803b04723ee43a891cd0dc61432019c031158600542f681a3148900c600389f305460b045a783a707ca0f42007c033169a00542208b4f1f8a1fdc52287530421001e007800715ee0a4c018800715ee003c3998a870bce1dcc94d803586de0002018c73304a642b2007c031169e001c57b8b4d001e00547e287f70ea6291498f803381162b0a007c293001e42b40278d4a801f2d345438b4b001e2b8a018c00715ee23ac2208607150e238446f85eb16961dcc5a686590bb629148479271074e070a003c5f5000d003e3fb87530255001e17e800f169a193c0038a8711d602d42168b4f148a16e44708b4a801f17d40078007150e02d4018400f8d1e003a018ca45004b194c094400791de17d45a68015000e2b0c05a870718622d3a003c00705fa291411e8569001f2d3c2f39158800f2d34522801506e60a4c17b8b4b0cb219f43fb8753263d000e0f681c905ca17aa000c0311aa604bc60f80330002105421f8f1d1c5e11fc00188cb1c61000e00084151e3a491c7b8800f1bb2051400084a31c6604bc21f8e2f08fe169c6c280250006001a012c12f183e033471b80631c5a01d470d82db17824712001ce370002128c719812f183e03342d38053001e37640318e2d00ea000c0a38e28800702e41fe909f05620acc8d682d7239629aa000c00f1bb200040a0800f1bb2307c0018e2b08a200d47184003804a000c0318e2d1c56003c6ec804b1e4a3372012c003000238ac0078dd900c638b40188d53004a38bc0a08c1f189a00cc0668116804b000c0078dd90002018c7168e2b0282307c0a28e31011e052a001c00f1bb200040f18e2b00c600c40018025006e38c42748e33007a087401c8e2f09321dbc85791291e0223ec13383cd007e04d412d84d106be2e4a01fc00f1bb2078c0188d53000604e487d80191b76065c7c98cdc8073003c6ec8025007100f671580371c6213a47198025001e37642c78e2f001e376401cc0631c5a11bc3c58cdc806f003c6ec8035828a0002012c00f1bb200040a28025183e38ac718845109d238cc01b803500f100de7158e3109d238cc0128c1f001e37641078e2b1c6211440078dd90002078c01c91bf0002040c0188d530066003c6ec81e300c638b4715841300b201d41af803519ba01dc0d380371b7638bc07780cd00ce1b5c20c86bd043e00ba01cce31001e37640998f01007e15e406383db034e337201bd0af07b21bca01ac00f1bb2018c7168e2b0826122406388170ede1b5c28b878108c900960078dd9028200066c280011c5e38ac0078dd90006009466e8035183e00e471981dd006e031485d8e1c8073163c7f44037801e376401a8c1f02b238c427680311aa603b40318e2d091201d40da8f970e121e348cc844f006d00d60318e2d006a015c7184035818200c46a980ed00c638b4244800f1bb201d400185971fd20294719804b03ba114c01b8f96804b36140008e2f001e03da000c0311aa603b40318e2d1c56104c02c800f1bb201d4001846f19ba01243c590b30f12063c0dc8dbb03aa009406680d3183e38740ac82b3057a38c470d8deb09da00041119054804b07540188d5301da38ac0078dd900c638b401287011f321c342008171059a146c71981e70fd2129c71b82d505b638741598e1a804b075425480311aa603b40318e2d1c56122402c800f1bb201d40da86ed09da38cc71881e702b2307c626803300ce009409086d6801f00c46a98003001e074c01a8e2f018e034466e90d1031e07ec3938f99007a38ac01c80d8807b00d471780c719ba000c8688049011a0e8c0318e2d082a42ac0544039806a38bc715803d189a112401c403d80c638b420986db1f4600d471780d10062354c059803d21ba307a01ec0cb001d00e60a48e30806f38d4312861f01c500d601b8f6b183e04c42298034806f00dc00781d30062354c0a6803308763ec466440378062053c6a9400f9c66018c716800f09120a12007c0551c66003c01b80e71c5d00de01b8e3700aa38c400780950299003e01b8e37001e38a40e88e3300c638b403a80311aa6) (ReplayFast.packedGroup 6 0x187c2f684b1001e0cec00b802125ae45cc2c7885b0e7e008c01b828d164100de10c83a48043008400b800f04860124162828300760cec16580ad0d3a010c37e8423231a05a42d2801d1fea0afc00d8c0f00324b5c2be9173006e12c430f80bd0bd6081c2cd84ff033a2c4c8a782ef00fd00de0078243002e0124165869d22e6018c3154021802e003c1218049058a0a0c01d833b059602b434e8043003a108c7fa82bf0b4a1bf400c918d25ae15f48b98181004215bc0f38a7b079e0152010c0bd0fc22fca007c0170042179c01b807d1dda3bec8b680dd00464b34007824f00ae409c2128f2d08322c2a02bc59d0d3a4c22007c021001e00ae2d1803a801f00dc77d80dd1dda4b340158017006e3bec06e8eed22da003c81392cd1e5a00dc77d80dd1dda4b348b9927b0789003e01b801700423bec06e8eed259a45b42f380231e5a28648c6816908fa17dc053817900fa4b5c204859d02ee13fc0ae8549138a260c4c589a1001e264c364404b93d625dc0408b1d1e5a1a5451f40458a8e4c2a01bc037009600842f38017231a01148b68023233a015c03f85f122ce3fcc01d89eb147e25dc040823d03b6333c1318cd080af00dc01085e7002e01148b68023233a18ac025918d25ae45cc02b8f2d143201ac0c38bf30b3a0b942a481eb00be00ec93d897704c22c4a02bc5e7002e45b4011919d0c5645cc02b806b97e61b4202bd2e30a9e005c8b6817925ae16741ae92f106fe0e045eb85f0808b012c010801725ae45cc258861f0bda17ac03f82ed008900de0258021002e4b5c8b980370962187c2f685eb234201fc022c3bd00ad00de37e801700f600842f385d722e618ac8b685f700aa08e4035803704123fec64f83a7008a01dc1f08979157a2c7c0938a4080ef25dc55d8a3f1da62cb2022c0170c5645cc1048ffb074e327c02a82390bee45b437e807b0bce175c96b841b008a0c3c2c1840909fe29d403b87e712ee021451f407792f20214520403780d6008402a8239002e18ac2fb916d0dfa01ec2f385d7231a00dc04b8bcf08360d247c9831d259100de16c82b50fee1fd43a98ed7061a2844925843d15d600dc55b406b80420154120801722da05e48b98549230e00bc2638f1f10fe336c03f4055802e18ac2fb916d0dfa01ec2f3918d00760afc0b4897715762cec02a85491e3e28fc57783970576332a02ac5470851012e01085e7002e463496b857d009613fc02a869d0a7615442a4854f0b22164c315916d0bee01ac01d927b02d23f1c130827700ee0afc16590d100f2102c08a8f7c80f309ac150800f086215fc5ad8b05180a2b4203bd18d24f6098401d820125ae15f41358d310862194426789ff16b61ed466a406b8b46008202fcf6f1fe6247202ac0210b4600842f380170096017c2c5916d004618ac2c6918d22e60154035919d01d20b942b78d7f1f8d01ae02a804b00be162c2c692cd221200842f380170b1645b4011858d25ae10947968a13155604dc20c8b0b0b05015601d80210bce005c025805f0b1645b4011858d0d3e463496b857d259a055493d8f2d193a015488482b9015a06041e740558096017c2c6858b259a49ec00b8f2d193a055401085e722da008c2ab869f09fe463496b857d233a00ac1c1838521460f3c32a805480cf003c135405f804245cc02f861f00c7061c2ce405f8042005c3158a7b009639dc41340578e864bdc20b80628097005c96b91730096019c02b805f1a86216c04940678b2a1624204862a80bf012c010801725ae015c6a185990c3e017c4ed8a7b1cee018e843842480bf005c8c6802100ae166430f85ed22ce17ac02591a1023e17b41468e7718d6109202bc04b002e45cc2c781870c55012e00b80210096168430f85ed0bd612c42cd92d722e629ec234856f017a0a2c1db84248097005c2a4804b25ee17aa025c54f0a921544010801725ae181c30f84090b0607c450981608043005c8b985a50c5218bc25882e500ae0084104804500961a742a7840b14263e7c81c859102c1012e2d2869f009621fa02bc0170c5245cc31784b10bee169411c90c70822463496b857d00be1a7429d85510a92153c2c885950b0e434497b91611f3e019c0358a1302c20a1c03b809707220c3c18e8063198e06cc30b805708b61144750406380f20b442bf8063175e32d4228807b080a13a47a8832880c7185c57d83ad00c6253a03cc33300f2254449f8bf5134101e603c893d12d24a8c4a7407990424a442fa836080ef10442d2918d22c218a48b982e5218e4b5c0fa815a80d712c434386490cde284c37484b1218e104496b82870722056a033cf2d0316025c94740638a0a252202fc5a50d3e012c12285f080af314462c404b802e18a48b9862f09620b94208817312224bdc1de81eb1121005e0258017060e105c02b85e70bc218849ae805f0bda006c00c820b01160e648d791870e62047c1e1888a80bf012c183841722e61784312862126ba10942a792dd08ea047c24f856f0605005e0258b9b002e015c31286210bda105c21292e305623cfc9664057809645cc2d2817312224b8c28585ed0c12188c41192cc802f24240258f11002e449419d80191736178431286210bda11f4880919d1e7e462c8e78549230e08cc30e859d06fe0e0c27f8557181201fc32684230caa28641e785a300ab00ec0b48a951316)) (q (ReplayFast.packedGroup 6 0x3162e98bdd016e4a647878953225e23b432640c381562202060c8bd120a0eac45240bd97b2220205bcecd056e23fa059c55b11f102be6728d290b62345a018c003006102b686b87c510dd02ae8938bd8806302ac0388075122a241c05288f9097a00c403b8511016a14848d787cf00861dac5ec403191f212f4036807100ea14ec29080770f9e1dac5ec804312e2246c47c853b014a01c403a85230f921ed428888d11e5e00c2055c07100de245405280770a2223e446880311cea21044378f4b149100de23c806f00e600dc0568cd919be17a42d48ce8806f11e4055806f00e633dc2f48036815b01bc2d585ad1a3617a43db40ab80ea01bc82e8ce08153092c72140a586de0292053ceab1d7a16c472340a58bce1a32016c6730736490c1e99241211207b401686b681473ee402140a18bce00fa04bc639012b005433e40938cba3ce43fc91b703f219f2047c123033e22845c4404ba2e6012a044c0af016d021e0f58388810b187c21586b481070c74017841a80c3000c541404d802a3f1201fc03f0b49009e013804900c2021c2d282390106010c7dc87510dc601346a785f109ea4d2a026c5a50472021c04180431f721d443718041009a0f7a041c0971e46247a030c0270bce0dc42f085e70b460184000803b00f32a74125800480c33b245dd926b083e01846494027809201e403e85e70bc22a7400286670622092c01383a7066e1d7c3b285a3038209dc83282bf0085009e03e85e7060e0474013807f8b464344023407d9a2a0b9c24d8feb080e4a4c1b28ffb0c0e08341f34079805619e468a83071fd6389408e820d0c0e3df2024c03500aa0c1c8c6807714b600d402a830700f201fc712804900fa047203fc0770056297203ec3a7142e00d413b82890086203451a874080f300d402a830710fa0da490792d704d901de02a834d0069015601a805514b600f6175803c80ab00e42ee8a3c8073169c5198035052621e401c8a5f0cbe015452e926f0fee1fd440087651dae1d743bf8077142e3e6c3f285f70bf201e402193251fb63b2c6b281d3019e089203bc07d0d32169c02a803914ba49bc400877f0fea3b5c3fb87b30eca297c32f8a33006a01dc1e88f6314520fb42fb85f90bf6033c2f682890086074c2ab8a5d14be28cc43c887b04ee4bec1bd831b02d601fc0c8816d14aa4ab48439183000d01fe43d81d310f202843828b8502e101f62d380550072297493788010efe1fd476b87f70eca193c52f868f146621e443d807707a23d8c2fb85f90bf601e402193251fb61f7c0e980cf01421c142f6827725f60dec18d81950a3101e6880803480ab179c02a4077806a0e9c1608a6280ab4ba42f38a3d149e10c450b85a7198a015201cc03910fa0cfa01cca5d0cb219f43fb8765007219cc30390c5186243a42f586b504ee010c1d38c0906ee0196187864c8073354401c4035808a29742f3806514b6011452e89af22b2297c32f85a5067600d4519928f1fe60bf42f685f723fe0e9c02040358b4a011452e841100ca481c22e8a1714b6092c01a4065808a2974032806b8c0a17945c34065808a2974035836b00c901ae02292b314b90196022838b14b9018e33285dd1c31011602280630c0e43142d985eb0076070c1e5914080c70114032867900c6296c8628c311d9200e650b83710071018e035893b0c9e26bc021869300c501ae02290c501ca00ea032c87d11c20112031c03b047207944be81ee808b26bc52f86570d1e19e43278a3d004624ec02287f90bbe19f202bcea5082e11ac05d80ab01720d02026c607218a17ac13b850d0385012e01782be8087013456e804325a22ae40258adb0bb2196433d87f70f6602d40038f2f1599012e021804d15ba4b440258007115a2384011895d0916288a026c5e700ae2b6c477804c80af2ae42ee85a70bce012c021800715724ba45668cc50a0210c47598e8d02ba318c94d84f306da288c5368ec3236d012e11c803b11fe2b72021c04b15ba059455c804b15ba177c035804300ae2b6c32c867b0ffa1cdc031827500ca09c41248a230fea1ef43fb875306520cbc32086430cb20cc44558acd08623d7403b87d480c7288c0258add1572177c035805715b6196433d87fd0fba1fdc3a983290c82018c0258add1572177c035805715b6196433d87fd0f262b34218845e80c7098c03185b680ef13ec24981dd15a5015e0258add1572177c03586810fee1d4c511804b15ba00ec11c80430cea0ca41878b890bc20c12021c04b15ba2ae42ef806b14da197433d87f70ea6010c01d404b8bce1084477804b00ad01ae0358add11de01ac56e838b00ad01ae55c85051599018e2188acc80bf2fe4003405795b629b42f38ab9198a2b342188055a5361b02026c72f082a012e11085a480930e7c1838c0d05cd010e11c91b7144500de11b8d2a8043356c4c5401d8a260f5200dc5e70045005e089821a801f13c41544003801e013c00b9173006e18ac0c38017231a4b5c2be800f067600ec00d826102d2010c01b916d0046019c2118a9500920134010801d22e603a458980030b3e167427f854904022dd4135804b086234c45d189fe806f003c024804d00860cec00b918d007605a400d82610b4a008400c92d70afa187c53d85ed0a92461c01b80551e6a0f54011405580ce2c4c1c28d3d030900de2d28a7b230e) (q (ReplayFast.packedGroup 6 0xbc435403180621f1c3b2800b00da01c4039802d0486090404184c710d644ac440837d0ce60192018c0ad00e21d943a9871900de2f644378329061e002433c806d0486090404180311066046c6b58022815b1d943a98747001201b401d82390156216443891b717b2222404188a2815701bc03982aa80ef002432b804d0155016e32d888c8017016c0048077009a002c001891a80ef0024056865d0cae01da056c05b0157002433e8ae30bae27b423c400b8882002a050c36904a1027603a806f00e6347c2f48cf680ef016c004806d1132238402fcae308f1016e02d800a80631f1c3b2807100ea00b402f8bd90061017e3e3876511462f64016405b80b6022c02f804b0fee1f1c8d7853b013a002401d823900ed0276038807510ea21da03bc7c70ea601c403a91b7111e3ecc290405f801219e402f91af00e201bc039919d00ee105c04e8a8d0a5232ba04ec077001200ec14790d3123d01de004867900be467403b85eb0be2254c30586091f6e4a3c31081bd1ac1026e038806f106221bc4444077800616ca02fc0030b66008a02dc08700061fdc3b28bd9009100c686b88a6805b01c403a887121ae21da00ec239003300ec004400b80062302004c009006221b40508885005a214c037807323ba08f43ab874b0555002601680090006218a004c009047a0064001807680130bf405080af001201c40378073054a1d243a68f390e3e017c0fb801d10de016c19788931112042c8cf800a80bf1d2c3be8fdc803b02bc17e806f00e60a943a6871f0e961df43a28f4501420024038807503ee0124434809f1102007443b809d21ae068404d887080b70c44037807305fa08f40d6402d80b6006401685110bce455a016c003009202bc001805b00be02cc0168007022602b405588a6816702bc001805f000e01c4037886f015a1c6c4478f391e9902b6038807500de02b2057c0030012210204ec8770a8220b202dc05f001201c403a806f00b62434424809d11e2435c3e78721015d027602d891b0012212402f890d0a8201c403a806f120a12f429081570f9e07dc39081a10137042c005405b8006017c02d89070a8200c446080710136010c1d592ab11f1026e02f92e080b70024420809d0f9a026c02d409d80be002404e883c80b700244188031106a1da440e805b07ca3e6a04ec07100ea148c41d409b971e006202fc05f0136220404d8019003a01da04dc019013a007405b80b300e201bc05c87590e3e21bc003923f013502e600e91891e9a48fc003409d80be027205bc05f016e027648d809d00be22cc1cd9186816f027400e804311260e6c88492430a4e4222059c00900be02ca04ec05f00120274059c849003a2102050c8ef0031027602f8019013a028448d88670216030a050c01d009248fc055409d80e201bc050801d0092027400340a180be01c403788f101421da438f80af90de2202050c05f017902761798bd880bf0064004803100e201bc02f883511821524884889b10da2f643b4871f10de22e4433810b0137151c0d0405f8096017c043c0030085017e038807322561da438f806b0012017c001884080bf0064038806f10de000c02f802680d7000c024405b801200c40388073106644ac41a401980062452005c54f259a143c47e88071dd6166c5f489528013000c48a803100060024036833e8013002c03580091236218c449829500ed002e043800b0cde0c7405080190136457c02d409b80ea01bc04d836d1a09026e005809b073a4cc204dc07100ea027400c800b063a19bc8af80a1010e016e265921e8033002c02d800900e201d4037801902f60db46df8cb10bd23e8404d40a1a676002a02dc00b010e0db418e839d00b601d40398e590fe6396c48d80b3120d021e306800a80d7002c1ce806b112e22fa035c8ef110a0024429800b00e201d4436933b1172435c3e48f3923b9002e043806b06da01c403a806f1a0a002c6df409d86da36fa043c06b010e01c403a806f07be230405088b311060eb404e40a1810e01ac46083df00e201d403780a111320ea404e40a1810e01ac46083df00e201d403783ab013b370c0058d0e80d701ac2f480a0813718ac0bc8fec80d717b42fb8087001201c403988c11236010c6b4865f00d611e2043cb3d0cd643a46a78009010e1acc2f64087a4be19ac2f48f4903e60d4c972400b83624cc2004c0b70ba62f7406280af12a600246b691bb268e021c0838eac801302e405b80af12a601bc03a807319e22f740048d0f263a1d0a004c075015e01bc05b80091a4203140638d1c801302dc0378075015e2f744a98a771a1e174c0c68ca7018a347406084f11a26451403780750016002404d809d0b4e17246708335214a093205cc5d317ba02dc05780c50e9e01bc03a80bb12a606346538d1d200a343c05c84a501a6344a05cc07500de34740638d20815f03145ee85d3016e01bc06680bb0172497c250849d07c60344067818d225e2184326866f0cda032423c8ec9019602ba069c4f10181034605b8811018a2f741d191bb01a23f9416340d180de02dc0398cf9018a46ec67a80c719d9033e06291bb016e01c40378cbd197e031c65940cd8ba6473a065c0c100de031c68d84f1195103260378d111a1a328c27888f8818f1a8c48d40c58ba602dc038806f00e603140f681f312a632bc2f48f490af1) (ReplayFast.packedGroup 6 0x46dc3bd87510eb6279c3ae8801003a10f45bf403f806e00fc5158047135100fe02c803b047200dc00780610cba024c8b5881b0bae017c023801d15e210f48c7803e80bf175c4f68038806f01640078023001e0184001864f00ba00ec11c805f146200dc049930a806f290401b893680bf000c2eb916b1479005e2a2801680b7003c011405980062cca02ac009177d003e00580010d12003a01cc5db0bbe27a2013c0390bce494401392888073179c97485e70072009c9a8800b258e015201cc5e7004e18a400592e909a6000c2f8804100720294016d2c9005900e62888910803b442401c854b003900e60008058804f000c47780268067197c99b823e8003168c000401181460122000c5e70bc2011c001803b000a000401983a32156008c2e980b524f6472428a867302fa0a8c1f8808504aa325c60a8621239a029c35a83a70072155c5778a3f00f62aec58e801108da06ea01ccc5d1e5a0cf40db4033800200cc9ab85e70076000c5bc8003008e179c01d85e1000a175c01c8b61161a2ccc4cc843105923dc4021839707561eec40f8a49229a0b7c00385f7077217b423e934122ce0ac413540338bce00ec00189990006011c2f3803b00b62c3401985e1000a175c5bc803900be207c1cb82c90085017e00180470bce0e9c2f08005229a0b7c2fb8557077217b4880900b210d016e019800107a619cc8b98d4f0c0e0c9c98086b48067000402d85e124f64cb400185e70a2a4724509817d0ce645cc6a78607082e11f435a922d182a00cc1a2405b8006179c28a8001008e284c164931d2172022497883448003179c02383710006178400085bf04b22eec73c40018076179c2f0800300f20002023c05f060e011c315805b1fd60e7c34f836913b1017e18380470c1218aa023c0470142016e02f800300f9011e02d801b0b46011a02fc5a300b6006c2f3807f023a0b247be405b9e3e017c63983c300b5017e183916d0006110453d807c808f201c023405b9fd60c1c1b3800f048e036c2d1804680b30a240a8405580824a3a028c003000d00b689b8e248017181c001802d0b6611f4220800b2322353c86281c31e6600a411a8f3d229e014497b90870d622e22028c3fd07f24b74271815e805b002c6a78417218a000c1aa802d12da0712016d0c51a9e070c87b82ed0a96421c01690848017000c028800b0b66003c862805522da49ec3d84055880e3512028d1730c0e237c00185148017000c1aa91730c0e237c1b890c511c23b240008d4f108a014400291c9001501468b9860711be000c8e490c522e6238400183551d9219e41b8800100a22e6c64a40518c0e398c23e82631891013601d86750bc224246b88aad060a17348b98041045a0d3c264404b80060054340867923920054340804b1a6630c427f80950cb2195414e8109068647ec0479128809700543408fc50475011600481a8806f1a3c3d290cd0c690046466833f1659003e303803e801b000c5b74009a17200240708fe71e223a42004ce8d2172038474a848301ba378406f8e65017e3f9c03480091d321124007813d1b3a13b400681cf00220352007cde11a16358c0228bdf077e1baa004c009217201a40708e950906016406e8de101be399405f8fe71a1605240a98d9d1ac6073c0078e9d008a00dc8678bdf07d20fac19886e11d0a1f6c60b82d51d3d01167328d0b05260a7c72e8ff31c19003e0e7800e806f3f9c0a98d0b227e12ac6b140338aea211a016c69f218a353c1bf81c2803f24f404089b28033194c0f7400b80a23a22004c06d001200643fb800b012a196423c88e1001200643fb801f001700643fb8009006600dc32e867d0bbe238c004800b00321fdc01b865d0cfa177c01688190ef23e6c04f85f72202215a01bc03300321fdc03b88988067002400c87f715c606fc23c402d80321fdc3bc875f0012002c01680331166220c435831115c62dfc8ca8478806700643fb875f0012002c03980330cba35946a382650cf900ce00c87f7001200cc02d867c806721a4039807103f23982016c0190fee00240438fc50bae01c4039800b0012195c6b485f700321de4019401f809a007c04a401d8842044200cc01d0032002401e805e803b1d1c00e80ab00321d4c004884b236e0ca404b884e803f196c48240198032007c001804500110066016801f0032002c1f4805507364b8a016c02d003f007c3b28bd90016002400c87f50f7a1ff43ee87c70ea60fa4036807100ea00dc428801d065e0ca48db810b0c82190c1878883002a229401d84230482130c326911d0ce611e460788b30a46229c2a5912916b2168c7b884ff113e3d7403181ab046100de3a3800902ca02aa00fc0310012006401d80090ea61d1c0368239009e0cbc19491b702160c3c210804b00ca215c42e8505006e023404880d70aa60e7430781c70452007c5464037801200542d1807500de027468f8d251a163c44405803706962eb2032c7470155012e055884e80631d4c017c2bf04720ca4187804b083500b63b2800b00e201cc435912b13f20dec4408869074e4d5a00cc8010efe00240568019007601d403887c721ae1d943a987470e32002c03782390156217c42591b717b221bc197884f10a22ea44154019803208e43b287530e3200c401691b717b2026c5ee8882805b1f1c3b2800b00da01cc434802d1d96)))) (q (q (ReplayFast.packedGroup 5 0xb6031800f04720164016806b007a3d0c019800480b30144029c0591dc9014600e808700a201ac029800300b600ea031c0010b49015600e804280571a4402a804d235d00560158014805300a41918f2b045a0e3c9754061894202c2018c4b709a900ae0408030801b00ac0068105256d00ae026802a80bf002c02684e4809f013c01a405d847a0122006c539001901662a6800c809b152c006401b801e006a011c0030099007e21880228013002400f40218012008202bc00900cd0016004800480ab0024572404f801248f2026c0092451012e0048b60808b0024528403f80122c3201dc009133100e60048a0a806f002454e403580122de2018c009138100be0048968805b00244d04025801227fa00ac009129d002e260800c801300b4004801d001601ac01d823900961fdc3a98fb9010d00260048003006900260018009004a08f4327800b00961fdc3fc87531f720ca49b1863d26150026012823d0c9e002c02587f70ff21d4c194863d0006002405a930a801300ec7b78025047a002c02587f70ea60cbc085801522e60c240118443005e0cb40278ff30b4617c40208467068e0d640048b2a805f002c0018025047a012c3fb8753065218f43fc864f0a7e4c2a012c3090072000c01d8025250e00ea012c2390612003c91987f70ea60cbc0858f6f22e6008c0058443005e0cb4260854b009e168c7f985f1008217b42338025068e41c4172800980aa002419c402f9ede2a342118ff2805b19e402d402b8a660032009d0870019002e33c800b0076013c2d18425122217ac2f88d7124ca3dbc02382af06e200ba005c02b08c200c4009800b00064a3c48480411fe63f1c2a5802d25ba46bc7be8e24805b4a3c0208003005900c633c804700020dc400785a508c2007462983df008217c4157802f808a008c2ee80230bbe0012012c09903d614d2006c027001a03f40018027004a2c240068b6d004609ec017867f0a0a2d5a017c049131e2db401d823900461fdc3fa8801042e1d4c3de877f008646dc194802f152e19043218a0316ae00c428287d51eba1a8c936400d801e0032018c04d16d500960238025004e00c4045917300ae00ea018c031004a043c5b64031804a062456b80032476281452b823d07e6322a012c06b0062009c001923b1532011c50283f300162dd4012403180d600ec11c8003006245ac2eb8119004617645b5403180062a5a011c02700b2193c02e803700961fe4018800f0006008c518930a8063000c024800313ce000c02c803700961fdc3a980010b4a08e4008803700b2012c01887f6806f0164007800300c200dc01d8239007e0fa403583110126) (ReplayFast.packedGroup 3 0x19dc648864d04d6015c006801f08c6011400c802480134674002800919a6017401c40098042002400f80171c090056003800f00060de402780290842110c00d8005233a00c41b4800519220054672824b006d00560108015003e02a2018ce8b1a12007c010402d8b4600a62d29169000e003c02d84230842000c86988d51fe600a494785ed0c1201040308099002607ac0c24029873246bc014804c802f08f401c40078006012402d8003005a001c00b803a805b00b400185f5007100b6016800300a900b60318239005a1a64001806b06260ca43ac87b90096001c0898030805f000c01f402d808e01440168053005d)) (q (ReplayFast.packedGroup 2 0x12401c85f50d1e00e402d80230ca61a6c3bf87f10e96005c21982fd1fba0ab40cc803a801319847a985570ab6004a002c005000e011c6e84005808e001c02d80050216003c0158003007217d402480230899001600780070056000c0028029003600b42108443002a0134005805f235e002484c815d06d2) (q (ReplayFast.packedGroup 1 0x1c002803e800f012c005801d00d6001c3a98010800f002c006801d000e206402183ab1b2a05ac004400d8006003c01a400b800a00bc001800f006a) (ReplayFast.packedGroup 0 0x270006002c00085a50472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34292 : (runProg 6 (evenMask 217) (s34292,get4 s34292 0) p34292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h48 h64 h76 h84 h90 h98 h100 h102 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z785 76),(R Z5284 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1644,Z6780,Z1644,Z1644⟩,⟨(R Z2850 u56 56),Z7521,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4311 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1049 u53 53),(R Z5446 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7736 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4614 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R (R Z5618 u48 48) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,(R Z6992 u28 28),Z2244,Z2244⟩,Z3424⟩,⟨⟨Z641,Z5016,Z641,Z641⟩,⟨Z1476,(R Z5991 u28 28),Z1476,Z1476⟩,⟨(R Z2452 u107 107),Z7210,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R Z5331 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 (R u98 Z1746 98) 114),Z6809,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u120 Z2911 120),Z7581,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4376 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1089,Z5501,Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R Z6907 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,Z7780,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z479 76),Z4704,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5673 u48 48) u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,Z7026,Z2320,Z2320⟩,Z3458⟩,⟨⟨(R Z677 u30 30),Z5056,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1542 126),(R Z6411 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2506 u128 128),Z7263,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4095 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z897 114),(R (R Z5362 u90 90) u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1814 u100 100),Z6838,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2946 57),Z7614,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4443 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,Z5543,Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z6932,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R u76 Z577 76),Z4952,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1370,(R Z5759 u107 107),Z1370,Z1370⟩,⟨(R u62 Z2358 62),Z7073,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3524⟩,⟨⟨Z700,Z5220,Z700,Z700⟩,⟨Z1582,Z6729,Z1582,Z1582⟩,⟨Z2647,Z7363,Z2647,Z2647⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4226 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z974 20),(R Z5410 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1844 u34 34),Z6866,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u57 Z3030 57),(R Z7690 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4510 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5579,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2177 98),Z6965,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3372⟩,⟨⟨(R u76 Z594 76),Z4978,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1390,(R (R Z5800 u48 48) u107 107),Z1390,Z1390⟩,⟨Z2420,Z7126,Z2420,Z2420⟩,Z3579⟩,⟨⟨(R u71 Z733 71),(R Z5248 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1602,Z6749,Z1602,Z1602⟩,⟨(R u120 (R u114 Z2693 114) 120),(R Z7451 u28 28),(R u120 (R u114 Z2693 114) 120),(R u120 (R u114 Z2693 114) 120)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R Z5293 u48 48),Z794,Z794⟩,⟨(R Z1655 u128 128),Z6791,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7527 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z294,Z4331,Z294,Z294⟩,⟨(R u117 Z1058 117),Z5468,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),Z6892,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7750 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z436,Z4631,Z436,Z436⟩,⟨(R u120 Z1224 120),(R Z5625 u48 48),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6998 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3430⟩,⟨⟨Z649,(R (R Z5022 u48 48) u107 107),Z649,Z649⟩,⟨Z1485,Z6039,Z1485,Z1485⟩,⟨Z2484,Z7222,Z2484,Z2484⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z5339 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,Z6815,Z1767,Z1767⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7588 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4393 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1100 u30 30),Z5511,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z6916,Z2030,Z2030⟩,⟨(R Z3234 u64 64),Z7794,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z506,Z4927,Z506,Z506⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5680 u48 48) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,Z7035,Z2330,Z2330⟩,Z3472⟩,⟨⟨Z681,(R (R Z5196 u90 90) u100 100),Z681,Z681⟩,⟨Z1554,Z6699,Z1554,Z1554⟩,⟨Z2619,Z7285,Z2619,Z2619⟩,Z3689⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4119,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u20 Z924 20),(R Z5380 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1823,(R Z6844 u28 28),Z1823,Z1823⟩,⟨(R u121 Z2957 121),Z7624,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4480 u100 100) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),Z5550,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),Z6939,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩,⟨⟨(R u76 Z581 76),(R Z4957 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1375,Z5767,Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z7084,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3530⟩,⟨⟨Z704,Z5225,Z704,Z704⟩,⟨Z1586,Z6734,Z1586,Z1586⟩,⟨Z2658,Z7381,Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4255 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z982 20),Z5421,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1914 117),Z6874,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3034 57),Z7703,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z386,(R Z4562 u48 48),Z386,Z386⟩,⟨(R u71 Z1165 71),(R (R Z5589 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6970,Z2194,Z2194⟩,Z3378⟩,⟨⟨(R u76 Z598 76),Z4989,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1426 76),(R Z5816 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2427,Z7155,Z2427,Z2427⟩,Z3595⟩,⟨⟨(R u71 Z742 71),(R Z5253 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z6754 u28 28),Z1606,Z1606⟩,⟨(R u117 Z2761 117),Z7490,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,Z5306,Z799,Z799⟩,⟨Z1659,Z6799,Z1659,Z1659⟩,⟨(R u120 Z2859 120),Z7548,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4342 u48 48),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1070,(R Z5476 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z6897,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7757 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z457,(R Z4655 u48 48),Z457,Z457⟩,⟨(R u57 Z1239 57),Z5645,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z7006,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3446⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R Z1496 u125 125),(R Z6063 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2491,(R Z7228 u28 28),Z2491,Z2491⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5344 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6825,Z1773,Z1773⟩,⟨(R u57 Z2937 57),(R Z7593 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4414,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,Z5519,Z1104,Z1104⟩,⟨(R u120 Z2076 120),(R Z6922 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3256,Z7827,Z3256,Z3256⟩⟩,⟨⟨(R Z518 u12 12),Z4932,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R (R Z5688 u48 48) u100 100),Z1341,Z1341⟩,⟨Z2339,(R Z7058 u28 28),Z2339,Z2339⟩,Z3503⟩,⟨⟨Z686,(R Z5203 u90 90),Z686,Z686⟩,⟨Z1563,Z6716,Z1563,Z1563⟩,⟨Z2632,(R Z7297 u28 28),Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨Z88,Z4199,Z88,Z88⟩,⟨Z958,(R (R Z5388 u90 90) u107 107),Z958,Z958⟩,⟨Z1827,Z6849,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7630,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4487 u48 48) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5557 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,Z6948,Z2159,Z2159⟩,Z3337⟩,⟨⟨(R u76 Z586 76),Z4965,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1379,Z5781,Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z7096,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨(R u7 Z713 7),Z5233,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z6739,Z1591,Z1591⟩,⟨(R Z2663 u113 113),(R Z7401 u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z5429,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u38 Z1939 38),Z6879,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z3055 121),Z7716,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4587,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),(R Z5597 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z621,(R Z4994 u100 100),Z621,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),Z5830,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2435,Z7167,Z2435,Z2435⟩,Z3611⟩,⟨⟨(R u71 Z749 71),Z5269,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6761,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7499,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R Z5322 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6804,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u117 Z2864 117),Z7562,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4367,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1080,Z5486,Z1080,Z1080⟩,⟨(R u71 Z2012 71),Z6901,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3191 62),(R Z7764 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4670 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5665 u48 48) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,Z7020,Z2299,Z2299⟩,Z3452⟩,⟨⟨Z663,(R Z5040 u48 48),Z663,Z663⟩,⟨(R u126 Z1530 126),Z6099,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u128 128),(R Z7250 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5353 u90 90) u100 100),Z864,Z864⟩,⟨Z1788,Z6832,Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z7601,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,(R (R Z5525 u48 48) u100 100),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7843,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4942 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5701 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),Z7064,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩,⟨⟨Z693,Z5209,Z693,Z693⟩,⟨Z1574,Z6724,Z1574,Z1574⟩,⟨Z2638,Z7303,Z2638,Z2638⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z5396 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z6854,Z1837,Z1837⟩,⟨(R u57 Z3020 57),(R Z7646 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4505 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5565,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2164 98),Z6959,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3352⟩,⟨⟨(R u76 Z590 76),(R Z4970 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1386,(R Z5791 u107 107),Z1386,Z1386⟩,⟨Z2412,Z7103,Z2412,Z2412⟩,Z3569⟩,⟨⟨(R u7 Z720 7),(R Z5238 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,Z6745,Z1597,Z1597⟩,⟨Z2674,(R Z7413 u28 28),Z2674,Z2674⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4285 u48 48) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z5436 u48 48),Z1025,Z1025⟩,⟨(R u38 Z1948 38),Z6884,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z3071,Z7728,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4595 u48 48) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5612,Z1182,Z1182⟩,⟨Z2212,Z6981,Z2212,Z2212⟩,Z3412⟩,⟨⟨Z629,(R Z5001 u100 100),Z629,Z629⟩,⟨(R Z1470 u30 30),(R Z5852 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2448 u107 107),Z7202,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3615⟩,⟨⟨(R Z779 u12 12),(R Z5277 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,Z6774,Z1637,Z1637⟩,⟨Z2842,Z7515,Z2842,Z2842⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z788,(R Z5285 u48 48),Z788,Z788⟩,⟨Z1646,Z6782,Z1646,Z1646⟩,⟨(R Z2851 u53 53),(R Z7522 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z268,Z4315,Z268,Z268⟩,⟨(R u117 Z1053 117),(R (R Z5447 u48 48) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z6889,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,(R Z7737 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z428 65),(R Z4618 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),(R Z5620 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2245,(R Z6994 u28 28),Z2245,Z2245⟩,Z3425⟩,⟨⟨Z644,Z5019,Z644,Z644⟩,⟨Z1478,Z6015,Z1478,Z1478⟩,⟨(R Z2453 u107 107),Z7216,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3927 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z5333 u48 48) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z6811,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u120 Z2914 120),Z7584,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4383,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1095,Z5502,Z1095,Z1095⟩,⟨(R u71 Z2021 71),Z6908,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,Z7789,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z481 76),Z4707,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R (R Z5675 u100 100) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z7029,Z2321,Z2321⟩,Z3469⟩,⟨⟨(R Z678 u30 30),(R Z5193 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1546 126),Z6435,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u114 (R u98 Z2602 98) 114),Z7275,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,Z3674⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4102,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u114 Z909 114),(R (R Z5373 u90 90) u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6839 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4451,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),(R Z5544 u48 48),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),Z6933,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨(R u76 Z578 76),Z4953,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1372,(R Z5760 u107 107),Z1372,Z1372⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7075,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3525⟩,⟨⟨Z701,Z5221,Z701,Z701⟩,⟨Z1583,Z6731,Z1583,Z1583⟩,⟨Z2648,Z7364,Z2648,Z2648⟩,Z3729⟩⟩,⟨⟨⟨Z141,(R Z4227 u48 48),Z141,Z141⟩,⟨(R u20 Z976 20),(R Z5411 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,Z6867,Z1871,Z1871⟩,⟨(R u57 Z3031 57),(R Z7693 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4511 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5580,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u98 Z2180 98),Z6967,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3373⟩,⟨⟨(R u76 Z595 76),(R Z4979 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1391,(R (R Z5801 u48 48) u107 107),Z1391,Z1391⟩,⟨(R Z2423 u48 48),(R Z7135 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3589⟩,⟨⟨(R u71 Z736 71),(R (R Z5249 u100 100) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1603,Z6750,Z1603,Z1603⟩,⟨(R u114 Z2694 114),Z7472,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R Z5296 u48 48),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1656 u128 128),Z6793,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7528 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u117 Z1062 117),Z5472,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7751 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z440,Z4642,Z440,Z440⟩,⟨(R u120 Z1228 120),Z5631,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6999 u28 28),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,Z3441⟩,⟨⟨Z650,(R Z5027 u107 107),Z650,Z650⟩,⟨Z1487,Z6051,Z1487,Z1487⟩,⟨Z2485,Z7223,Z2485,Z2485⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5340 u90 90) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,Z6816,Z1768,Z1768⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7590 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4395 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u30 30),(R Z5512 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2043 38),Z6918,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z3235 u64 64),Z7823,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z512,(R Z4928 u107 107),Z512,Z512⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5682 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z7036,Z2332,Z2332⟩,Z3475⟩,⟨⟨Z682,(R Z5198 u90 90),Z682,Z682⟩,⟨Z1557,Z6713,Z1557,Z1557⟩,⟨Z2620,Z7288,Z2620,Z2620⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z926 20),(R Z5381 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1824,(R Z6845 u28 28),Z1824,Z1824⟩,⟨(R u121 Z2963 121),Z7625,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4482 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),(R Z5551 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2131 u107 107),Z6941,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3326⟩,⟨⟨(R u76 Z582 76),(R Z4959 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1376,(R Z5769 u48 48),Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R Z7085 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩,⟨⟨Z705,(R Z5226 u107 107),Z705,Z705⟩,⟨Z1588,Z6735,Z1588,Z1588⟩,⟨(R Z2660 u113 113),Z7390,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4259 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z983 20),(R Z5422 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1919 u102 102),Z6875,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3045 121),Z7713,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,(R Z4564 u48 48),Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5590 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z6972 u28 28),Z2196,Z2196⟩,Z3380⟩,⟨⟨Z599,Z4990,Z599,Z599⟩,⟨Z1427,(R Z5818 u48 48),Z1427,Z1427⟩,⟨Z2429,Z7156,Z2429,Z2429⟩,Z3596⟩,⟨⟨(R u71 Z745 71),(R Z5256 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z6757,Z1614,Z1614⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7491 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,Z5312,Z800,Z800⟩,⟨(R u1 Z1672 1),Z6801,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2860 120),Z7550,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4343 u48 48),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R Z5479 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6898,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7759 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z459,(R Z4666 u48 48),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5646,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),Z7016,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3447⟩,⟨⟨Z654,Z5034,Z654,Z654⟩,⟨(R Z1497 u125 125),Z6067,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2493,Z7231,Z2493,Z2493⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z5345 u48 48) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1776,Z6827,Z1776,Z1776⟩,⟨(R u57 Z2938 57),(R Z7594 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4419,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5522 u100 100),Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u102 102),Z6923,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3257,Z7828,Z3257,Z3257⟩⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨Z1355,(R (R Z5691 u48 48) u100 100),Z1355,Z1355⟩,⟨(R Z2342 u125 125),Z7059,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3505⟩,⟨⟨Z687,(R Z5206 u90 90),Z687,Z687⟩,⟨Z1564,Z6717,Z1564,Z1564⟩,⟨Z2634,Z7298,Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5389 u90 90) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1828,Z6851,Z1828,Z1828⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4488 u48 48) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5558 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u34 34),(R Z6949 u28 28),(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3339⟩,⟨⟨(R u76 Z587 76),Z4966,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1381,Z5782,Z1381,Z1381⟩,⟨(R u126 Z2393 126),(R Z7097 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564⟩,⟨⟨(R u7 Z714 7),Z5234,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1592,Z6741,Z1592,Z1592⟩,⟨Z2664,Z7404,Z2664,Z2664⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5431 u100 100),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u38 Z1940 38),Z6880,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z3057 121),Z7723,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4590 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z5608 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,Z6978,Z2208,Z2208⟩,Z3386⟩,⟨⟨Z623,(R (R Z4995 u48 48) u100 100),Z623,Z623⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨Z2437,Z7168,Z2437,Z2437⟩,Z3612⟩,⟨⟨(R u71 Z751 71),(R Z5270 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1633,Z6762,Z1633,Z1633⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7502 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z5326 u90 90),Z804,Z804⟩,⟨(R u65 Z1698 65),Z6805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2865 117),(R Z7568 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4371,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5489 u48 48),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6903,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7765 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4671 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1254 57),(R Z5667 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z7021,Z2310,Z2310⟩,Z3454⟩,⟨⟨(R Z673 u30 30),(R Z5041 u48 48),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1535 126),Z6357,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2503 u128 128),(R Z7254 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4087 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z866 20),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1790,Z6835,Z1790,Z1790⟩,⟨(R u57 Z2943 57),Z7602,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,(R Z5530 u100 100),Z1113,Z1113⟩,⟨(R u57 Z2091 57),Z6928,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7844,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4945 u48 48) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1365 u28 28),(R Z5707 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z7068,Z2348,Z2348⟩,Z3519⟩,⟨⟨Z695,(R Z5210 u100 100),Z695,Z695⟩,⟨Z1579,Z6726,Z1579,Z1579⟩,⟨Z2644,(R Z7322 u28 28),Z2644,Z2644⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R (R Z5398 u48 48) u90 90),Z969,Z969⟩,⟨Z1838,Z6863,Z1838,Z1838⟩,⟨(R u57 Z3021 57),(R Z7649 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4506 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5567 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2167 98),Z6960,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3353⟩,⟨⟨(R u76 Z591 76),Z4971,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1387,(R Z5794 u107 107),Z1387,Z1387⟩,⟨Z2413,Z7105,Z2413,Z2413⟩,Z3570⟩,⟨⟨(R u7 Z722 7),(R Z5240 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,Z6746,Z1598,Z1598⟩,⟨(R u20 Z2675 20),Z7416,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4287 u48 48) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5438,Z1044,Z1044⟩,⟨(R u38 (R Z1949 u34 34) 38),Z6885,(R u38 (R Z1949 u34 34) 38),(R u38 (R Z1949 u34 34) 38)⟩,⟨(R Z3092 u64 64),Z7730,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4596 u48 48) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1187 20),Z5615,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2213,Z6985,Z2213,Z2213⟩,Z3413⟩,⟨⟨Z631,(R Z5012 u107 107),Z631,Z631⟩,⟨(R Z1471 u30 30),Z5868,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2449 u107 107),Z7203,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3616⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5278 u48 48) u107 107),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1638,Z6775,Z1638,Z1638⟩,⟨Z2843,Z7517,Z2843,Z2843⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z790 76),Z5290,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1649,Z6786,Z1649,Z1649⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7524 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨Z1054,(R Z5453 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3117,(R Z7739 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z430 65),(R Z4619 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5623 u107 107),Z1222,Z1222⟩,⟨Z2250,(R Z6995 u28 28),Z2250,Z2250⟩,Z3427⟩,⟨⟨Z646,Z5020,Z646,Z646⟩,⟨Z1481,Z6021,Z1481,Z1481⟩,⟨Z2481,(R Z7217 u28 28),Z2481,Z2481⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3939 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5335 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R u98 Z1760 98) u100 100) u102 102),Z6813,(R (R (R u98 Z1760 98) u100 100) u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102)⟩,⟨(R u120 Z2923 120),Z7585,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4387 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),Z5508,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),Z6910,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3232 u64 64),Z7791,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4922,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5678 u100 100) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z7032,Z2323,Z2323⟩,Z3470⟩,⟨⟨Z679,(R Z5194 u90 90),Z679,Z679⟩,⟨(R Z1547 u90 90),Z6639,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7276,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5375 u48 48) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6841 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2948 57),Z7616,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),Z5546,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),(R Z6936 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨(R u76 Z579 76),(R Z4954 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1373,(R Z5761 u48 48),Z1373,Z1373⟩,⟨(R u62 Z2367 62),Z7077,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3527⟩,⟨⟨Z702,Z5222,Z702,Z702⟩,⟨Z1584,Z6732,Z1584,Z1584⟩,⟨Z2649,Z7366,Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4234,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z977 20),(R Z5417 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1897 u53 53),Z6868,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3032 57),(R Z7695 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4512 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5586,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),Z6968,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3375⟩,⟨⟨(R u76 Z596 76),Z4981,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1392,(R Z5809 u107 107),Z1392,Z1392⟩,⟨(R Z2425 u48 48),Z7153,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3591⟩,⟨⟨(R u71 Z739 71),(R Z5250 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1604,Z6751,Z1604,Z1604⟩,⟨(R u120 Z2697 120),Z7481,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z5297 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1657 u128 128),Z6795,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2856 120),(R Z7529 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4335 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u117 Z1064 117),(R Z5473 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7752 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z446,Z4647,Z446,Z446⟩,⟨(R Z1229 u84 84),(R Z5636 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2280,Z7002,Z2280,Z2280⟩,Z3443⟩,⟨⟨Z651,(R Z5028 u107 107),Z651,Z651⟩,⟨Z1490,Z6055,Z1490,Z1490⟩,⟨Z2487,Z7224,Z2487,Z2487⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5342 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z6817,Z1770,Z1770⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z7591 u28 28),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4396 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1102 u30 30),(R Z5514 u48 48),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6919,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3254,Z7824,Z3254,Z3254⟩⟩,⟨⟨(R Z514 u12 12),Z4929,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5685 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z7054,Z2334,Z2334⟩,Z3500⟩,⟨⟨Z683,(R (R Z5199 u90 90) u107 107),Z683,Z683⟩,⟨Z1560,Z6714,Z1560,Z1560⟩,⟨Z2623,Z7293,Z2623,Z2623⟩,Z3694⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4194,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z943,(R (R Z5382 u90 90) u107 107),Z943,Z943⟩,⟨Z1825,(R Z6846 u28 28),Z1825,Z1825⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7627,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4484 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R (R Z5552 u48 48) u107 107),Z1129,Z1129⟩,⟨Z2136,Z6942,Z2136,Z2136⟩,Z3328⟩,⟨⟨(R u76 Z584 76),Z4961,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1377,(R Z5772 u48 48),Z1377,Z1377⟩,⟨(R u126 Z2384 126),Z7088,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3533⟩,⟨⟨(R u7 Z707 7),(R Z5228 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,Z6737,Z1589,Z1589⟩,⟨(R Z2661 u113 113),Z7398,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3739⟩⟩,⟨⟨⟨Z194,(R Z4263 u90 90),Z194,Z194⟩,⟨(R u20 Z986 20),(R Z5424 u48 48),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z1927 38),Z6876,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z3046 121),Z7714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4570,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5591 u48 48) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z6973,Z2198,Z2198⟩,Z3382⟩,⟨⟨Z609,(R Z4992 u100 100),Z609,Z609⟩,⟨(R u76 Z1430 76),(R Z5821 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2430,Z7163,Z2430,Z2430⟩,Z3606⟩,⟨⟨(R u71 Z746 71),(R Z5257 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6759,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7494,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z801 76),(R (R Z5315 u90 90) u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6802,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u117 Z2862 117),Z7557,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4350,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5480 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6899,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),(R Z7761 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z460,(R Z4667 u48 48),Z460,Z460⟩,⟨(R u57 Z1244 57),Z5652,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7018,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3449⟩,⟨⟨Z656,Z5035,Z656,Z656⟩,⟨(R Z1498 u125 125),Z6075,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2495,Z7244,Z2495,Z2495⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5347 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,(R Z6829 u28 28),Z1779,Z1779⟩,⟨(R u57 Z2939 57),(R Z7595 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R (R Z5523 u100 100) u107 107),Z1107,Z1107⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,⟨(R (R Z3258 u125 125) u128 128),Z7830,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4936,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R (R Z5692 u48 48) u100 100),Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z7061,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3508⟩,⟨⟨Z689,(R Z5207 u90 90),Z689,Z689⟩,⟨Z1566,Z6718,Z1566,Z1566⟩,⟨Z2635,Z7300,Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4206 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5390 u48 48) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,Z6852,Z1835,Z1835⟩,⟨Z3018,Z7639,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4494 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5559 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u34 34),Z6952,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3341⟩,⟨⟨(R u76 Z588 76),(R Z4967 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1384,Z5788,Z1384,Z1384⟩,⟨(R Z2396 u102 102),Z7100,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3566⟩,⟨⟨(R u7 Z716 7),(R Z5235 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,Z6743,Z1594,Z1594⟩,⟨(R Z2665 u113 113),Z7407,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),Z5433,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u38 (R Z1945 u34 34) 38),Z6881,(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u121 Z3059 121),Z7724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4592 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5609,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,Z6979,Z2209,Z2209⟩,Z3388⟩,⟨⟨Z625,(R Z4997 u100 100),Z625,Z625⟩,⟨Z1461,Z5837,Z1461,Z1461⟩,⟨Z2441,Z7170,Z2441,Z2441⟩,Z3613⟩,⟨⟨Z754,Z5272,Z754,Z754⟩,⟨Z1634,Z6764,Z1634,Z1634⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7508,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R (R Z5328 u90 90) u100 100),Z808,Z808⟩,⟨(R u65 Z1700 65),Z6807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2866 117),(R Z7578 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4374 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,(R Z5492 u48 48),Z1086,Z1086⟩,⟨(R u71 Z2016 71),Z6905,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),(R Z7766 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4702,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),(R Z5670 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2316,Z7024,Z2316,Z2316⟩,Z3455⟩,⟨⟨(R Z675 u30 30),Z5049,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1536 126),(R Z6363 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2504 u128 128),(R Z7255 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z875 20),(R (R (R Z5356 u48 48) u90 90) u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1791,Z6836,Z1791,Z1791⟩,⟨(R u57 Z2944 57),Z7603,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4435 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5531 u100 100),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6929,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z7845,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z574 76),(R Z4950 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1368,(R Z5753 u107 107),Z1368,Z1368⟩,⟨(R u62 Z2354 62),Z7069,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨Z696,Z5212,Z696,Z696⟩,⟨Z1580,Z6727,Z1580,Z1580⟩,⟨Z2645,Z7323,Z2645,Z2645⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z971 20),(R (R Z5401 u48 48) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1839 u34 34),Z6864,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u57 Z3022 57),(R Z7650 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4507 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5570 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2171 98),(R Z6961 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3355⟩,⟨⟨(R u76 Z592 76),(R Z4972 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1388,(R Z5795 u107 107),Z1388,Z1388⟩,⟨Z2415,Z7121,Z2415,Z2415⟩,Z3572⟩,⟨⟨(R u7 Z723 7),Z5245,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z6747,Z1600,Z1600⟩,⟨(R u20 Z2676 20),Z7421,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4288 u48 48) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u53 53),Z5441,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u38 (R Z1950 u34 34) 38),Z6886,(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7734 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4602 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1193 20),Z5616,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2214,Z6988,Z2214,Z2214⟩,Z3415⟩,⟨⟨Z632,Z5013,Z632,Z632⟩,⟨(R Z1472 u30 30),Z5957,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2450 u107 107),Z7204,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3617⟩,⟨⟨(R Z782 u48 48),(R Z5280 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1640,Z6777,Z1640,Z1640⟩,⟨(R (R Z2848 u53 53) u56 56),Z7518,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z791 76),Z5291,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1654 u128 128),Z6789,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7526 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z290,(R Z4322 u100 100),Z290,Z290⟩,⟨(R u117 Z1056 117),(R Z5466 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R Z6891 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7749 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4623 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1223 120),(R Z5624 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,(R Z6997 u28 28),Z2256,Z2256⟩,Z3428⟩,⟨⟨Z647,(R Z5021 u107 107),Z647,Z647⟩,⟨Z1484,Z6023,Z1484,Z1484⟩,⟨Z2482,Z7220,Z2482,Z2482⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3947 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z5338 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6814,Z1765,Z1765⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7586,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4391,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),(R Z5509 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z6911,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3233 u64 64),Z7792,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R Z4925 u100 100),Z493,Z493⟩,⟨(R Z1282 u90 90),(R (R Z5679 u100 100) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2325,Z7034,Z2325,Z2325⟩,Z3471⟩,⟨⟨Z680,(R Z5195 u90 90),Z680,Z680⟩,⟨Z1553,Z6675,Z1553,Z1553⟩,⟨Z2613,Z7283,Z2613,Z2613⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5377 u90 90),Z917,Z917⟩,⟨(R Z1817 u107 107),(R Z6843 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),Z7623,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4478 u100 100) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),Z5549,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),Z6937,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3324⟩,⟨⟨(R u76 Z580 76),Z4956,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1374,Z5766,Z1374,Z1374⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7078,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3528⟩,⟨⟨Z703,(R Z5223 u100 100),Z703,Z703⟩,⟨Z1585,Z6733,Z1585,Z1585⟩,⟨Z2657,Z7368,Z2657,Z2657⟩,Z3735⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4235,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z980 20),(R Z5419 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1911 117),Z6872,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3033 57),Z7701,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4554 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5588 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2191,Z6969,Z2191,Z2191⟩,Z3376⟩,⟨⟨(R u76 Z597 76),(R Z4982 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1393,(R Z5810 u107 107),Z1393,Z1393⟩,⟨(R Z2426 u48 48),Z7154,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3593⟩,⟨⟨(R u71 Z740 71),(R (R Z5251 u48 48) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1605,Z6753,Z1605,Z1605⟩,⟨(R u120 (R u114 Z2703 114) 120),Z7483,(R u120 (R u114 Z2703 114) 120),(R u120 (R u114 Z2703 114) 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z5305,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1658 u128 128),(R Z6796 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2857 120),Z7547,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4339,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u117 Z1067 117),(R (R Z5474 u48 48) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z450,(R Z4654 u48 48),Z450,Z450⟩,⟨Z1235,(R Z5637 u48 48),Z1235,Z1235⟩,⟨(R u76 Z2281 76),Z7003,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3445⟩,⟨⟨Z652,(R Z5029 u48 48),Z652,Z652⟩,⟨(R Z1495 u125 125),Z6057,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2489,Z7227,Z2489,Z2489⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z5343 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z6822,Z1771,Z1771⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),(R Z7592 u28 28),(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4403,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5516,Z1103,Z1103⟩,⟨(R u120 Z2064 120),Z6920,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3255,Z7825,Z3255,Z3255⟩⟩,⟨⟨(R Z515 u12 12),(R Z4930 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5686 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z7055,Z2336,Z2336⟩,Z3501⟩,⟨⟨Z684,(R (R Z5201 u48 48) u90 90),Z684,Z684⟩,⟨Z1562,Z6715,Z1562,Z1562⟩,⟨Z2625,Z7294,Z2625,Z2625⟩,Z3696⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4195,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z954,(R (R (R Z5383 u48 48) u90 90) u107 107),Z954,Z954⟩,⟨Z1826,(R Z6847 u28 28),Z1826,Z1826⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4486 u48 48) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5554 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u34 34),Z6946,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3333⟩,⟨⟨(R u76 Z585 76),Z4964,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1378,(R Z5773 u48 48),Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z7090,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u7 Z710 7),Z5230,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R Z6738 u28 28),Z1590,Z1590⟩,⟨(R Z2662 u113 113),Z7400,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4266 u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z989 20),Z5426,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u38 Z1928 38),Z6878,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4571,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5596 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z6975,Z2204,Z2204⟩,Z3384⟩,⟨⟨Z620,(R (R Z4993 u100 100) u107 107),Z620,Z620⟩,⟨(R u76 Z1439 76),(R Z5822 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2431,Z7165,Z2431,Z2431⟩,Z3610⟩,⟨⟨(R u71 Z748 71),(R Z5268 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6760,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7497,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),(R (R Z5320 u48 48) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6803,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u117 Z2863 117),Z7559,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4351,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z5481 u48 48),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6900,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3182 62),(R Z7763 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4668 u48 48),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1245 57),(R (R Z5663 u100 100) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z7019,Z2295,Z2295⟩,Z3451⟩,⟨⟨Z657,(R Z5037 u48 48),Z657,Z657⟩,⟨(R Z1499 u125 125),Z6091,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2498,Z7246,Z2498,Z2498⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4074 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z859 u113 113),(R Z5350 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1787,Z6830,Z1787,Z1787⟩,⟨(R u57 Z2940 57),(R Z7596 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4423 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5524 u100 100),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7838,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4940 u90 90) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R Z5700 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),Z7063,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3512⟩,⟨⟨Z692,Z5208,Z692,Z692⟩,⟨Z1568,Z6720,Z1568,Z1568⟩,⟨Z2637,Z7302,Z2637,Z2637⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4207 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z5395 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z6853,Z1836,Z1836⟩,⟨(R u57 Z3019 57),Z7641,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4495 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5564,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u34 34),Z6955,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3351⟩,⟨⟨(R u76 Z589 76),Z4969,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1385,(R (R Z5789 u48 48) u107 107),Z1385,Z1385⟩,⟨Z2401,Z7102,Z2401,Z2401⟩,Z3568⟩,⟨⟨(R u7 Z719 7),Z5237,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1595,Z6744,Z1595,Z1595⟩,⟨Z2666,Z7412,Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5434 u107 107),Z1023,Z1023⟩,⟨(R u38 (R Z1946 u34 34) 38),Z6883,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R Z3069 u107 107),Z7727,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4594 u48 48) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5610 u48 48),Z1177,Z1177⟩,⟨Z2210,Z6980,Z2210,Z2210⟩,Z3390⟩,⟨⟨Z628,(R Z5000 u100 100),Z628,Z628⟩,⟨(R Z1469 u30 30),(R Z5845 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2443,Z7200,Z2443,Z2443⟩,Z3614⟩,⟨⟨Z758,Z5276,Z758,Z758⟩,⟨Z1635,Z6772,Z1635,Z1635⟩,⟨Z2825,(R Z7512 u28 28),Z2825,Z2825⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5330 u90 90),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z6808 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2910 120),Z7579,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4375 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5493 u48 48),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6906,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z7768 u28 28),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4703,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5671 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2318,Z7025,Z2318,Z2318⟩,Z3456⟩,⟨⟨(R Z676 u30 30),Z5050,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1541 126),(R Z6409 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2505 u128 128),Z7262,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4094 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z878 20),(R (R Z5361 u90 90) u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6837,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),Z7613,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4439,Z334,Z334⟩,⟨Z1116,(R Z5542 u107 107),Z1116,Z1116⟩,⟨(R u57 Z2099 57),Z6931,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z7849,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z576 76),(R Z4951 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1369,(R (R Z5754 u48 48) u107 107),Z1369,Z1369⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7072 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3522⟩,⟨⟨Z699,(R Z5215 u48 48),Z699,Z699⟩,⟨Z1581,Z6728,Z1581,Z1581⟩,⟨Z2646,(R Z7356 u28 28),Z2646,Z2646⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4223,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z973 20),(R (R Z5402 u48 48) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1842 u34 34),Z6865,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u57 Z3029 57),(R Z7688 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4509 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5571 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u98 Z2173 98),Z6964,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z3359⟩,⟨⟨(R u76 Z593 76),Z4977,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1389,(R (R Z5797 u48 48) u107 107),Z1389,Z1389⟩,⟨Z2418,Z7124,Z2418,Z2418⟩,Z3574⟩,⟨⟨(R u7 Z725 7),Z5246,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1601,Z6748,Z1601,Z1601⟩,⟨(R u20 Z2686 20),Z7442,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3818⟩⟩,⟨⟨⟨Z247,(R Z4295 u90 90),Z247,Z247⟩,⟨(R Z1047 u53 53),(R (R Z5445 u100 100) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7735 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4603 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u56 56),(R Z5617 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,Z6990,Z2242,Z2242⟩,Z3422⟩,⟨⟨Z635,(R Z5014 u48 48),Z635,Z635⟩,⟨Z1475,Z5959,Z1475,Z1475⟩,⟨Z2451,(R Z7205 u28 28),Z2451,Z2451⟩,Z3619⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5283 u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1643,Z6779,Z1643,Z1643⟩,⟨(R (R Z2849 u53 53) u56 56),Z7520,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34292 ok34292)
