import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s36656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235524636) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 1035944469373550632) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 828759097586614280) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911055) (lf 7305703377987562766374) (lf 16040911055) (lf 16040911055))) (node (node (lf 900799099506311300) (lf 136348502523956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 116553870164020) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 6494001588452941152268) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 8560226107782356140102) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715085) (lf 981901276059746388) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 8486511180285328752694) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568218308758) (lf 8191246162823429537812) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309863)) (node (node (lf 101165808402580) (lf 7527172387765978988572) (lf 101165808402580) (lf 101165808402580)) (node (lf 532511) (lf 9150621000632472748108) (lf 532511) (lf 532511)) (node (lf 123709890896033) (lf 101165405241370) (lf 123709890896033) (lf 123709890896033)) (lf 3490133))) (node (node (node (lf 1335429) (lf 9060122664) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 7379517379178834346028) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147913) (lf 936823495189987336) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 909818390100131878) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702001000833034) (lf 1117002666804314164) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6510223437) (lf 792710506137124876) (lf 6510223437) (lf 6510223437)) (lf 3260681)) (node (node (lf 12013707411) (lf 85765396955164) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 954875276826345530) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510733373595) (lf 828753600967917590) (lf 121510733373595) (lf 121510733373595)) (lf 3309873)) (node (node (lf 8043492070650799079562) (lf 954857684640038952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620096901296) (lf 7305541231908302716936) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808136231) (lf 8560027928508030550048) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 136347495235595) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 666609716570521612) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495))) (node (node (lf 647179) (lf 126450682773515) (lf 647179) (lf 647179)) (node (lf 11068532857727317475340) (lf 900819985864540214) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 8191291194421656813580) (lf 1728595) (lf 1728595)) (lf 3195157)) (node (node (lf 117108525670547) (lf 85765799706652) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461588500) (lf 7822320312737077985344) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101304989) (lf 909809594007109654) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 103914654638235) (lf 864791188308672552) (lf 103914654638235) (lf 103914654638235)) (node (lf 14295834819) (lf 5903651732698609958920) (lf 14295834819) (lf 14295834819)) (node (lf 1108013067185733798) (lf 891800693055733792) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457393))) (node (node (node (lf 319495) (lf 9060171828) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 8265123224305089069100) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832771277) (lf 7305604284502109274124) (lf 14832771277) (lf 14832771277)) (node (lf 141303956299961) (lf 936857586492899398) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1433759) (lf 1035933474257109003) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 8043681236124437119030) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804051) (lf 828750302298767380) (lf 14832804051) (lf 14832804051)) (lf 3473693)) (node (node (lf 100615985488019) (lf 8486322014807327686684) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986125593821334) (lf 8486511185782886891584) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967070927) (lf 8560027925209495666714) (lf 14967070927) (lf 14967070927)) (lf 3457353)) (node (node (lf 1302559) (lf 918839882200645672) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 8560009900915381501960) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093896) (lf 828759099465662500) (lf 136355080093896) (lf 136355080093896)) (lf 3391869)))) (node (node (node (node (lf 548869) (lf 85765799510027) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 1035951066443415592) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259986953) (lf 8781442887394336833544) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976881) (lf 8781442903887011250214) (lf 7449976881) (lf 7449976881))) (node (node (lf 352267) (lf 100064618299446) (lf 352267) (lf 352267)) (node (lf 57727112241161) (lf 136347495383092) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 7674593209172499939340) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 8560226109981379395658) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 11879456905) (lf 11879456905)) (node (lf 3288719401) (lf 918839882200645690) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769417) (lf 1044916484390453268) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 1269787) (lf 8043699236229295472668) (lf 1269787) (lf 1269787)) (node (lf 11732417493144888000542) (lf 9150593986731289870426) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1153045214564941984) (lf 909811793030365210) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277145))) (node (node (node (lf 1597575) (lf 100059182333963) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 8264961094718503436332) (lf 15100813469) (lf 15100813469)) (node (lf 128107132035209) (lf 1044909887320686600) (lf 128107132035209) (lf 128107132035209)) (node (lf 811059) (lf 1044926379995103270) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 105562444922938) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452195) (lf 1035940071326974004) (lf 11745452195) (lf 11745452195)) (node (lf 101553310987325458780586000) (lf 936849886958714892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195149)) (node (node (lf 14161207443) (lf 900805692213231644) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1117004865827602490) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 765694405930991638) (lf 120410684874907) (lf 120410684874907)) (lf 3473717)) (node (node (lf 1286173) (lf 1116987273641295912) (lf 1286173) (lf 1286173)) (node (lf 9445602263833815416992) (lf 5682263782215928414216) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726957799) (lf 8560036935707285307424) (lf 135805726957799) (lf 135805726957799)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 94561892663307) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 8043681230626878980140) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 6051207673089068548108) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 8191246178216592326704) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 900825483422728199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1008906378532044854) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1044912086343942156) (lf 14295916739) (lf 14295916739)) (lf 3211543)) (node (node (lf 954848892909928580) (lf 954848888547082268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691307031) (lf 9150485886046581620800) (lf 3691307031) (lf 3691307031)) (node (lf 8265136760400524181660) (lf 1044917583902081046) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3408193)) (node (node (lf 121506572230797) (lf 981884780365135912) (lf 121506572230797) (lf 121506572230797)) (node (lf 1745091) (lf 828747002958528520) (lf 1745091) (lf 1745091)) (node (lf 7047274569) (lf 8560226086891635212320) (lf 7047274569) (lf 7047274569)) (lf 3424627))) (node (node (node (lf 1368199) (lf 105557411659787) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 100059450884148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 8191048000041778364428) (lf 1695823) (lf 1695823)) (node (lf 1153058410315186360) (lf 1071965575314260038) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187857) (lf 918844284206678088) (lf 1187857) (lf 1187857)) (node (lf 401455) (lf 7822338321638029361206) (lf 401455) (lf 401455)) (node (lf 14967005383) (lf 738671708655091732) (lf 14967005383) (lf 14967005383)) (lf 3211553)) (node (node (lf 10805764245) (lf 918820090991296540) (lf 10805764245) (lf 10805764245)) (node (lf 136352328261814) (lf 8265060189303468556360) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 828755800259641370) (lf 53332690018385) (lf 53332690018385)) (lf 3391821)) (node (node (lf 6375612447) (lf 1035933474257109032) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 828752500516749320) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15973564586) (lf 891813892295540772) (lf 15973564586) (lf 15973564586)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 954848891969896476) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 918828887084269612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 1044936277747367944) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726385) (lf 101166210547750) (lf 7315726385) (lf 7315726385))) (node (node (lf 1400971) (lf 864791193341919286) (lf 1400971) (lf 1400971)) (node (lf 57727649128457) (lf 981890277923356724) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 828755799320117260) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 8560289163674697580624) (lf 3350935) (lf 3350935))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 3288702993) (lf 1035933474257109050) (lf 3288702993) (lf 3288702993)) (node (lf 1794139) (lf 7305604289999667413014) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 85231410240267290920763402) (lf 9150566931048665137180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 5460866824533992112136) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 8781587012478017601562) (lf 6913024067) (lf 6913024067)) (lf 3440987))) (node (node (node (lf 1335443) (lf 109960223064104) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 954857684640153644) (lf 12953329809) (lf 12953329809)) (node (lf 12175202411205714526218) (lf 6051198665889813790732) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 1044936280029069354) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 116557292929082) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 1035944469373550644) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 7674737324360576057356) (lf 123709085556881) (lf 123709085556881)) (lf 3326221)) (node (node (lf 1220629) (lf 1008892084880736284) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1117009263874179130) (lf 3959873587) (lf 3959873587)) (node (lf 990912328639266970) (lf 8781442895090918227990) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408183)) (node (node (lf 18143888187405) (lf 109955995041832) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 666607517547266056) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288167) (lf 7674638256163890004000) (lf 135805324288167) (lf 135805324288167)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 8043699245025388494892) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124497688531386380) (lf 7453160222693544607756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023655) (lf 936845485422542896) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 954868683179196480) (lf 1433745) (lf 1433745)) (node (lf 103915728511141) (lf 7527136373262611120182) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 828744804740546580) (lf 1728659) (lf 1728659)) (lf 3326231)) (node (node (lf 1252030384766599174) (lf 1116978477548339228) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101717107859607) (lf 9150503900445091135552) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087631) (lf 828750302701420570) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 121506840682637) (lf 105557411708968) (lf 121506840682637) (lf 121506840682637)) (node (lf 1745097) (lf 8559982879317617229832) (lf 1745097) (lf 1745097)) (node (lf 8121032777) (lf 1071944679627096096) (lf 8121032777) (lf 8121032777)) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 116557292929076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 954863182198259764) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 6125039685380314759180) (lf 7449747535) (lf 7449747535)) (node (lf 25502318700) (lf 1044949475108126800) (lf 25502318700) (lf 25502318700))) (node (node (lf 5435957261) (lf 1035937872303685643) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 9150503894947532996662) (lf 7449468971) (lf 7449468971)) (node (lf 14966907031) (lf 7674638249566820237332) (lf 14966907031) (lf 14966907031)) (lf 3326241)) (node (node (lf 12416458903) (lf 1116978477548388380) (lf 12416458903) (lf 12416458903)) (node (lf 12953559197) (lf 9150593976835685220424) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 8191120065332397817882) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178833)) (node (node (lf 253975) (lf 1008916274136809512) (lf 253975) (lf 253975)) (node (lf 127007083520195) (lf 6494001586253917896712) (lf 127007083520195) (lf 127007083520195)) (node (lf 892973) (lf 7674737337554715590692) (lf 892973) (lf 892973)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 1035922479140732972) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15638012103) (lf 891787498916200456) (lf 15638012103) (lf 15638012103)) (node (lf 1657385143260479536) (lf 7674737338654227218470) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 80999653353768227677749252) (lf 900819990360948790) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940892388331913224) (lf 918844280247222324) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6510223439) (lf 8781415867995595816972) (lf 6510223439) (lf 6510223439)) (lf 3383707)) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 981894675969933370) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224209946) (lf 6272631657866327261206) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178801)) (node (node (lf 120407194837147) (lf 94561892663336) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695665) (lf 6124949611188743929864) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 8781650062872800903194) (lf 1892455) (lf 1892455)) (lf 3162463))) (node (node (node (lf 1089541) (lf 126452897726504) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 1116987273641410604) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 828743704692031500) (lf 120410282221763) (lf 120410282221763)) (node (lf 958549) (lf 891813893100847152) (lf 958549) (lf 958549))) (node (node (lf 253969) (lf 123154362794042) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1035951066443415604) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 909804096448970764) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260687)) (node (node (lf 46732801122309) (lf 7527046286976412385308) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 1035951066443415610) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 7674737329858134196246) (lf 14832853197) (lf 14832853197)) (lf 3440955)) (node (node (lf 1279038238836817932) (lf 123151745187880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 909828290536620064) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 1351813) (lf 1035922479140667403) (lf 1351813) (lf 1351813)) (node (lf 11611185315) (lf 8043735273822407524396) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301387) (lf 6125012663782550487052) (lf 121510062301387) (lf 121510062301387)) (node (lf 13872496543863466164312) (lf 1044931877553242160) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 1008911876090232839) (lf 1695883) (lf 1695883)) (node (lf 846773498580123812) (lf 8486367065097252634678) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531287650886656082) (lf 828747003763834900) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3277083)) (node (node (lf 1237139) (lf 7527091322972686172188) (lf 1237139) (lf 1237139)) (node (lf 1107986675685277862) (lf 9150539929242110165056) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025195727) (lf 828752501724708890) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 8117414157133615939732) (lf 119852807700520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1679493) (lf 828750301493461000) (lf 1679493) (lf 1679493)) (node (lf 16712016103) (lf 7305658340891777351716) (lf 16712016103) (lf 16712016103)) (lf 3539321))) (node (node (node (lf 9740205152083120300038) (lf 123154362794036) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 1116992771199516724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 8781370831999322030092) (lf 6375989319) (lf 6375989319)) (node (lf 17181671612) (lf 130854232637528) (lf 17181671612) (lf 17181671612))) (node (node (lf 3288604689) (lf 1008918475777507404) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 122059885166742) (lf 101165002588180) (lf 122059885166742) (lf 122059885166742)) (lf 3162407)) (node (node (lf 12416360585) (lf 8043645193033766928412) (lf 12416360585) (lf 12416360585)) (node (lf 532539) (lf 8265123241897275113548) (lf 532539) (lf 532539)) (node (lf 123710025212113) (lf 792718202718519322) (lf 123710025212113) (lf 123710025212113)) (lf 3342673)) (node (node (lf 10805829783) (lf 981896874993221672) (lf 10805829783) (lf 10805829783)) (node (lf 15503843527) (lf 747672310840082440) (lf 15503843527) (lf 15503843527)) (node (lf 7449927727) (lf 936838888352776228) (lf 7449927727) (lf 7449927727)) (lf 9060024331))))) (node (node (node (node (node (lf 90117) (lf 819740903148535836) (lf 90117) (lf 90117)) (node (lf 999887088878043286) (lf 1117009263874179112) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535120453641) (lf 7305703361494888349704) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 7674638259462424887334) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 136347495333899) (lf 1138699) (lf 1138699)) (node (lf 57727112241189) (lf 119852807700532) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 828753600296828940) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 999907975236354118) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 936830092259754004) (lf 53332287332425) (lf 53332287332425)) (lf 3424553)) (node (node (lf 101165137297544) (lf 8265042150715703230492) (lf 101165137297544) (lf 101165137297544)) (node (lf 483383) (lf 9150566961834990714964) (lf 483383) (lf 483383)) (node (lf 141302345375905) (lf 999900282681540634) (lf 141302345375905) (lf 141302345375905)) (lf 3539285))) (node (node (node (lf 1597573) (lf 3489988619) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 7527091331768779194412) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077641) (lf 8560226073697495678984) (lf 15638077641) (lf 15638077641)) (node (lf 974931) (lf 936839987864404006) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994520702000933650442) (lf 954875276826345524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436448785) (lf 8191147079233580695564) (lf 5436448785) (lf 5436448785)) (lf 3293449)) (node (node (lf 14161191059) (lf 819740897712603164) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 981896874993221690) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 7305658333195195957270) (lf 122610245066955) (lf 122610245066955)) (lf 3375413)) (node (node (lf 981871590655615114) (lf 981879282806915112) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1153027620096901280) (lf 7453115184498247565320) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 108203214782563847118798918) (lf 6494001599448057430048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 94561490010123) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 8191020978444014092300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 1071957878195994672) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 136348502523962) (lf 385055) (lf 385055)) (node (lf 11068532859376786243596) (lf 918834384642457654) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 8560226075896518934540) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 10537312389) (lf 864776894657495068) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8043681241621995257920) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 936831191771381782) (lf 14832804045) (lf 14832804045)) (lf 3309887)) (node (node (lf 86322065875085) (lf 900819985864507432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646787) (lf 6051225685288554807304) (lf 1646787) (lf 1646787)) (node (lf 1108016365720617126) (lf 8560181050895361425440) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023))) (node (node (node (lf 581639) (lf 3892740107) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 9150566939844758159404) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027432077) (lf 7453178237092054122508) (lf 14027432077) (lf 14027432077)) (node (lf 136905775456441) (lf 108863999901766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695903) (lf 1116998269764829248) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 720657310145576980) (lf 14295916693) (lf 14295916693)) (lf 3490077)) (node (node (lf 10671546515) (lf 9150404801462079504412) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 9150593972437638709312) (lf 12953526455) (lf 12953526455)) (node (lf 14967070879) (lf 828753601236353050) (lf 14967070879) (lf 14967070879)) (lf 3490121)) (node (node (lf 2214846491) (lf 954868679756480552) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 6125057697579801018376) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040681643) (lf 7305703376888051138596) (lf 16040681643) (lf 16040681643)) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 85771235573788) (lf 155655) (lf 155655)) (node (lf 53328528777233) (lf 1117015860944044072) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333810761) (lf 891813890416492552) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944145) (lf 891813892429758502) (lf 7449944145) (lf 7449944145))) (node (node (lf 614411) (lf 100059450884107) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 900825483422728244) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 747674509863337996) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 999913472794493008) (lf 3252619) (lf 3252619))) (node (node (lf 14026940553) (lf 1117009263874179083) (lf 14026940553) (lf 14026940553)) (node (lf 4362477615) (lf 954868679756480570) (lf 4362477615) (lf 4362477615)) (node (lf 1549291054346960968) (lf 1071938082557329428) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3244331)) (node (node (lf 50029859676187) (lf 9150503880653881835548) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581121) (lf 9150621008329054142554) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005126304) (lf 936833390794637338) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342681))) (node (node (node (lf 1204363) (lf 3892641803) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 864785690750566444) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044949476249747592) (lf 5534689831825006821388) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 679987) (lf 792726998811541546) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 109960223064122) (lf 112711552966797) (lf 112711552966797)) (node (lf 783720904639398026) (lf 1117004865827602484) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 101164465717260) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 12013756563) (lf 918820090991149084) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 981901273039798330) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867210) (lf 7305703369191469744150) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506485)) (node (node (lf 18143888236565) (lf 100059182432296) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 5903624711100845686792) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 828755800662294560) (lf 131407277777095) (lf 131407277777095)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 864785690750451723) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 8265042159511796252716) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710733) (lf 6272568601973985820684) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130791) (lf 8560181059691454447664) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 900825487650652224) (lf 1187979) (lf 1187979)) (node (lf 103915460059301) (lf 1035927976698921014) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1071933684510818316) (lf 14295916691) (lf 14295916691)) (lf 3227927)) (node (node (lf 1237015) (lf 981870486713958428) (lf 1237015) (lf 1237015)) (node (lf 7986405399) (lf 7822338327135587500096) (lf 7986405399) (lf 7986405399)) (node (lf 1826911) (lf 1071939182068957206) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 88521223348365) (lf 1008906378532012072) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867593) (lf 7305604282303086018568) (lf 14295867593) (lf 14295867593)) (node (lf 7047274537) (lf 8781587015776552484896) (lf 7047274537) (lf 7047274537)) (lf 3252619))) (node (node (node (lf 1630343) (lf 105562444922932) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 864791188308672564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 8559982881516640485388) (lf 5436465227) (lf 5436465227)) (node (lf 140754200477880) (lf 111063023157322) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1140957193) (lf 1008916274136809479) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 14967005335) (lf 828753600833699860) (lf 14967005335) (lf 14967005335)) (lf 3244321)) (node (node (lf 10134659209) (lf 954848888547131420) (lf 10134659209) (lf 10134659209)) (node (lf 3959775259) (lf 9150503904843137646664) (lf 3959775259) (lf 3959775259)) (node (lf 53332690018337) (lf 7453250302382673575962) (lf 53332690018337) (lf 53332690018337)) (lf 3440973)) (node (node (lf 2080595991) (lf 1116998268757737512) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 7305649318299359805448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1654954) (lf 936849888569327652) (lf 1654954) (lf 1654954)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 1035913683047514123) (lf 286739) (lf 286739)) (node (lf 10625756967207516225564) (lf 954857684640104492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12101532535098593321030) (lf 1071957875511640072) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7315529777) (lf 999900283486847014) (lf 7315529777) (lf 7315529777))) (node (node (lf 1663115) (lf 900819985864507399) (lf 1663115) (lf 1663115)) (node (lf 10920940892388331929636) (lf 1008911876090232884) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 7453250294686092181516) (lf 1712209) (lf 1712209)) (node (lf 3416479) (lf 8781650092559614853200) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252833928) (lf 1035951066443415563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477609) (lf 1116998268757737530) (lf 4362477609) (lf 4362477609)) (node (lf 52232909840411) (lf 693636811892932630) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171361) (lf 5682227753418909384712) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024035) (lf 999883785980543002) (lf 6913024035) (lf 6913024035)) (lf 3473755))) (node (node (node (lf 1597587) (lf 112159246352424) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 981879282807029804) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500821782538) (lf 6124985642184786214924) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1728691) (lf 909820589123387434) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 116553870163979) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926672416811) (lf 1117009263874179124) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 891789697939456012) (lf 123709085524113) (lf 123709085524113)) (lf 3162383)) (node (node (lf 29139004465171) (lf 1035913683047612444) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 1008926169741606970) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 101165136805910) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 112155286732840) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630403) (lf 8191020976244990836744) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 792721501253402656) (lf 128108608413863) (lf 128108608413863)) (lf 3408231))) (node (node (node (lf 1155205) (lf 981879282806915079) (lf 1155205) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 8265060173910305767468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495254455082893324) (lf 675616915825278988) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16577781943) (lf 8191291214212866113584) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 954868679756480523) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 675621313871790100) (lf 14698569923) (lf 14698569923)) (lf 3162395)) (node (node (lf 1252030385236402182) (lf 819740897981153308) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 135802102669479) (lf 8043735284817523802176) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087583) (lf 7674566195271317061658) (lf 6376087583) (lf 6376087583)) (lf 3162439)) (node (node (lf 103914386137229) (lf 109955995090984) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295834757) (lf 6051252706886319079432) (lf 14295834757) (lf 14295834757)) (node (lf 8121032745) (lf 8781695102167609573408) (lf 8121032745) (lf 8121032745)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 116553870114827) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 981884780365135924) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 828750301761896460) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 1071971072872398928) (lf 2105565) (lf 2105565))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 2214731785) (lf 2214731785)) (node (lf 385063) (lf 8043735279319965663286) (lf 385063) (lf 385063)) (node (lf 16577716375) (lf 792714904183635988) (lf 16577716375) (lf 16577716375)) (lf 3195173)) (node (node (lf 12416376969) (lf 7379562406379015110684) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 8043735291414593568844) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315872) (lf 828759098794573850) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211601)) (node (node (lf 6375596055) (lf 1035937872303685672) (lf 6375596055) (lf 6375596055)) (node (lf 13893181639) (lf 828753600028393480) (lf 13893181639) (lf 13893181639)) (node (lf 7315497005) (lf 891802892078989348) (lf 7315497005) (lf 7315497005)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 94567060045864) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1116987273641361452) (lf 10805829789) (lf 10805829789)) (node (lf 13490512009) (lf 8191246156226359771144) (lf 13490512009) (lf 13490512009)) (node (lf 1657385143260282928) (lf 891803991590617126) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 81000833945388945089052676) (lf 918834388602028086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 954873077803057204) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 828759097855049740) (lf 53331750395977) (lf 53331750395977)) (lf 3178761)) (node (node (lf 1812127763) (lf 1117019159478976523) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1008916274136809530) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 6493992586751244533782) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211569)) (node (node (lf 120407060603027) (lf 864785690750451752) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 6272523563778688778248) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 6125057710773940551712) (lf 61029942616135) (lf 61029942616135)) (lf 3211615))) (node (node (node (lf 872488965) (lf 126450682626059) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 7379562415175108132908) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 7305577262904345001996) (lf 13758980291) (lf 13758980291)) (node (lf 958517) (lf 909828291610361904) (lf 958517) (lf 958517))) (node (node (lf 385041) (lf 123151745237003) (lf 385041) (lf 385041)) (node (lf 11068532859376786292772) (lf 1117015860944044084) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322190992) (lf 8191264172823892541452) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293455)) (node (node (lf 10182981046450943836164) (lf 8043555121041219354652) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 1117015860944044090) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853149) (lf 891795195497594902) (lf 14832853149) (lf 14832853149)) (lf 3473723)) (node (node (lf 1279039888305586188) (lf 126450682724392) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 936849888300892192) (lf 135805189808295) (lf 135805189808295)) (lf 3375473))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 8265096202707324796972) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 6272586616372495335436) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583272) (lf 1071953475720118320) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 1008911878707740736) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 9150449851752004452406) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486623764) (lf 693635712381304852) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3375389)) (node (node (lf 12282224791) (lf 7822239228152575868956) (lf 12282224791) (lf 12282224791)) (node (lf 1107986675685277846) (lf 8265123235300205346880) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025195679) (lf 7305649328194964455450) (lf 123710025195679) (lf 123710025195679)) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 123151745237032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1745029) (lf 7305631303900850290696) (lf 1745029) (lf 1745029)) (node (lf 15638257865) (lf 747687704002871332) (lf 15638257865) (lf 15638257865)) (lf 3187075))) (node (node (node (lf 9731907717) (lf 123154631229492) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652230) (lf 105557411708980) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 7674584201973245181964) (lf 7449731143) (lf 7449731143)) (node (lf 909407) (lf 1044957171689521246) (lf 909407) (lf 909407))) (node (node (lf 5436088337) (lf 1035940071326973963) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8265123229802647207990) (lf 11879702695) (lf 11879702695)) (node (lf 135254830104726) (lf 1044936278552674324) (lf 135254830104726) (lf 135254830104726)) (lf 3211559)) (node (node (lf 12416458889) (lf 8265006121918684200988) (lf 12416458889) (lf 12416458889)) (node (lf 4362526767) (lf 8486484170782192386124) (lf 4362526767) (lf 4362526767)) (node (lf 141302345490641) (lf 8191147086930162090010) (lf 141302345490641) (lf 141302345490641)) (lf 3375445)) (node (node (lf 14966595743) (lf 1008918473160097832) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 6494019600652427411464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909391) (lf 999889283538681892) (lf 909391) (lf 909391)) (lf 100064618266635))))) (node (node (node (node (node (lf 155653) (lf 85765799510023) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 1008926169741606952) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 7674638242969750470664) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 792724799788285990) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 106507) (lf 136348770959412) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 123151745237044) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 7305658327697637818380) (lf 16040730831) (lf 16040730831)) (node (lf 141303889002688) (lf 1044943972181147718) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14026940557) (lf 1008922874092453972) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 9150620988537844842550) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 8560226080294565445652) (lf 66526963769429) (lf 66526963769429)) (lf 3457321)) (node (node (lf 101165808402568) (lf 9150485866255372320796) (lf 101165808402568) (lf 101165808402568)) (node (lf 483375) (lf 9150593983432754987092) (lf 483375) (lf 483375)) (node (lf 1153045214564942032) (lf 1044936278955327514) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178841))) (node (node (node (lf 1204359) (lf 100059182333959) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 7822239236948668891180) (lf 10805813393) (lf 10805813393)) (node (lf 14027399305) (lf 8781587002582412951560) (lf 14027399305) (lf 14027399305)) (node (lf 974899) (lf 8560226090190170095654) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 105562176487482) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 981896874993221684) (lf 11745468587) (lf 11745468587)) (node (lf 6510223433) (lf 8560081960708442816524) (lf 6510223433) (lf 6510223433)) (lf 3326217)) (node (node (lf 10403111059) (lf 85765799608348) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 1008918473160097850) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245066907) (lf 747680007421476886) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 981870491076804746) (lf 1008900880973791272) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1153027620096835744) (lf 630578720528236552) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 108203214782563847118798886) (lf 828753601639006240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 819749699241558060) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 8559955859918876213260) (lf 1679437) (lf 1679437)) (node (lf 974951) (lf 7674737344151785357360) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 136347495383051) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 954863182198292534) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 8781587004781436207116) (lf 1745107) (lf 1745107)) (lf 3326229)) (node (node (lf 14295474325) (lf 900805692213329948) (lf 14295474325) (lf 14295474325)) (node (lf 3691405335) (lf 8265042170506912530496) (lf 3691405335) (lf 3691405335)) (node (lf 14832803997) (lf 8560226081394077073430) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 103914386186389) (lf 918834384642424872) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295867587) (lf 6272586614173472079880) (lf 14295867587) (lf 14295867587)) (node (lf 1908841) (lf 909815091565248544) (lf 1908841) (lf 1908841)) (lf 3506545))) (node (node (node (lf 1122439) (lf 9328607284) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832738445) (lf 7674539165976971395084) (lf 14832738445) (lf 14832738445)) (node (lf 141303956185273) (lf 999907981276201030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695919) (lf 1116998268757737483) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8486403093894271664182) (lf 3288719403) (lf 3288719403)) (node (lf 14832803989) (lf 828752501322055700) (lf 14832803989) (lf 14832803989)) (lf 3522845)) (node (node (lf 12282159251) (lf 864776894657544220) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9150620994035402981440) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 7305658335394219212826) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)) (node (node (lf 2214846487) (lf 981890277923356712) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 6272631650169745866760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1949898) (lf 7674638258362913259556) (lf 1949898) (lf 1949898)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 864776894657298443) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 864785690750517292) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 936849886690279432) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944113) (lf 909828290939273254) (lf 7449944113) (lf 7449944113))) (node (node (lf 1155211) (lf 864791193073483830) (lf 1155211) (lf 1155211)) (node (lf 57727649128485) (lf 918839882200645684) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 8191102043237306908684) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 1044949469739286608) (lf 3260675) (lf 3260675))) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 3288703017) (lf 981890277923356730) (lf 3288703017) (lf 3288703017)) (node (lf 1549304248956297300) (lf 5903651740395191353366) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3260715)) (node (node (lf 50029725442067) (lf 9150539909450900865052) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362477601) (lf 666609718516678668) (lf 4362477601) (lf 4362477601)) (node (lf 1153045214564843680) (lf 8191291202118238208026) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359067))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 900814488306401324) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (node (lf 13651122103079349665842) (lf 909828291207708714) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6346382602072256233604) (lf 109960491499578) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 981901273039798324) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 1044936278015803404) (lf 123709085573321) (lf 123709085573321)) (lf 3260685)) (node (node (lf 14161240211) (lf 954848888546983964) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 1008922871206674490) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253867162) (lf 7674638250666331865110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522869)) (node (node (lf 18143888236557) (lf 3892740136) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 7305577260705321746440) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 765699903489130528) (lf 131407277777063) (lf 131407277777063)) (lf 3514795))) (node (node (node (lf 1122437) (lf 918828887084204043) (lf 1122437) (lf 1122437)) (node (lf 801734203301724323) (lf 9150485875051465343020) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1495254455284244554) (lf 6493929530858903093260) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 2040055) (lf 8781541988576371720240) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 900825487919087680) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1116992771199549494) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 8560289126291302236172) (lf 1794259) (lf 1794259)) (lf 3277079)) (node (node (lf 10256632915856606773254) (lf 1008892084880834588) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 8043699256020504772672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338139) (lf 6051252716781923729434) (lf 6510338139) (lf 6510338139)) (lf 3506497)) (node (node (lf 103914654638229) (lf 1035927976698888232) (lf 103914654638229) (lf 103914654638229)) (node (lf 1679561) (lf 7674539163777948139528) (lf 1679561) (lf 1679561)) (node (lf 66527500755017) (lf 999887084515426336) (lf 66527500755017) (lf 66527500755017)) (lf 3375481))) (node (node (node (lf 1122313) (lf 109960223064116) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 900819985864507444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (node (lf 136905708339384) (lf 1044946176573243466) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214731789) (lf 1008916276754251848) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8265060179407863906358) (lf 3154468903) (lf 3154468903)) (node (lf 14161600663) (lf 7674593213570546450452) (lf 14161600663) (lf 14161600663)) (lf 3277089)) (node (node (lf 12416376981) (lf 981870486714007580) (lf 12416376981) (lf 12416376981)) (node (lf 1414162721943142426) (lf 9150539933640156676168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 7674611231267590848538) (lf 53332689952801) (lf 53332689952801)) (lf 3457357)) (node (node (lf 253979) (lf 918844280247222312) (lf 253979) (lf 253979)) (node (lf 113812943986883) (lf 7674584199774221926408) (lf 113812943986883) (lf 113812943986883)) (node (lf 15973564586) (lf 101166076330020) (lf 15973564586) (lf 15973564586)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 981879282806980652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101532535098593320968) (lf 7453376393276635529224) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7047094321) (lf 1044936279760633894) (lf 7047094321) (lf 7047094321))) (node (node (lf 1155085) (lf 900819990092513334) (lf 1155085) (lf 1155085)) (node (lf 10920940888539839889416) (lf 1035933474257109044) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436465229) (lf 765688908372852748) (lf 5436465229) (lf 5436465229)) (node (lf 3482023) (lf 1044957166320730200) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 3288670225) (lf 918844280247222330) (lf 3288670225) (lf 3288670225)) (node (lf 1558297154224275530) (lf 8191048005539336503318) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457325)) (node (node (lf 85232590957989897410068490) (lf 9150620974244193681436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557105825) (lf 5903588682303826657288) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908901) (lf 1044919782925336602) (lf 1908901) (lf 1908901)) (lf 3490139))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 1597603) (lf 1597603)) (node (lf 15101075617) (lf 1008900880973905964) (lf 15101075617) (lf 15101075617)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (node (lf 16510501042) (lf 936842186887659562) (lf 16510501042) (lf 16510501042))) (node (node (lf 7527046286980775231620) (lf 116557561364538) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 1008926169741606964) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 8191246158425383026700) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211535)) (node (node (lf 46732801122323) (lf 1116978477548240924) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1035947767908483130) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 999900282413105174) (lf 15101305051) (lf 15101305051)) (lf 3359035)) (node (node (lf 1279039888305635348) (lf 116553870114856) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1663171) (lf 5682272789415183171592) (lf 1663171) (lf 1663171)) (node (lf 135805726941383) (lf 8560081971703559094304) (lf 135805726941383) (lf 135805726941383)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 981879282806915083) (lf 11074183301) (lf 11074183301)) (node (lf 10773096719422698307588) (lf 8486421102795223040044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1495254455284244492) (lf 5903651734897633214476) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 2023607) (lf 8560226095687728234544) (lf 2023607) (lf 2023607))) (node (node (lf 1302667) (lf 954868683447631936) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 8043645207327418089526) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 6051225691885624573972) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 10256632915856606773254) (lf 7084369465202851627036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 8265096213702441074752) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756454942) (lf 720660608680460314) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 6936696433977169445004) (lf 112155286781992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646725) (lf 6125039683181291503624) (lf 1646725) (lf 1646725)) (node (lf 7047028777) (lf 6494001601647080685604) (lf 7047028777) (lf 7047028777)) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 119852807651339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 1008906378532012084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 7453205258689818394636) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 122058139484248) (lf 2105533) (lf 2105533))) (node (node (lf 3288473609) (lf 954875276826345483) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 8265096208204882935862) (lf 7449468967) (lf 7449468967)) (node (lf 16577519767) (lf 909828289731313684) (lf 16577519767) (lf 16577519767)) (lf 3227941)) (node (node (lf 10805747849) (lf 7527136358968959959068) (lf 10805747849) (lf 10805747849)) (node (lf 105565801250972) (lf 8265096220299510841420) (lf 105565801250972) (lf 105565801250972)) (node (lf 1585320401457250336) (lf 7305703371390492999706) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244369)) (node (node (lf 778271) (lf 1117002666804314152) (lf 778271) (lf 778271)) (node (lf 15503794375) (lf 7305658325498614562824) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 8560181053094384680996) (lf 1957999) (lf 1957999)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 94560953106443) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 819749694074175532) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035271) (lf 8560181037701221892104) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657385142991847472) (lf 8191246172719034187814) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 81000834017446539126980612) (lf 954863185621057590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1008916274136809524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 7305703363693911605260) (lf 5436448841) (lf 5436448841)) (lf 3211529)) (node (node (lf 10134659219) (lf 1117019160754192486) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1035937872303685690) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350219) (lf 7305649325995941199894) (lf 122610379350219) (lf 122610379350219)) (lf 3244337)) (node (node (lf 120407194820755) (lf 900814488306286632) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197630113) (lf 6493884492663606050824) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 6493992592248802672672) (lf 61029942616103) (lf 61029942616103)) (lf 3244383))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 7527136367765052981292) (lf 2885984291) (lf 2885984291)) (node (lf 14698520779) (lf 7453151215494289850380) (lf 14698520779) (lf 14698520779)) (node (lf 2023543) (lf 936849889374634032) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 123154631229498) (lf 647185) (lf 647185)) (node (lf 90673421184014633310388236) (lf 1117019159478976564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1008921229322158224) (lf 8781559983183671934988) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326223)) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703188) (lf 1117019159478976570) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305045) (lf 8191246163922941165590) (lf 15101305045) (lf 15101305045)) (lf 3506491)) (node (node (lf 88521223397525) (lf 136347495333928) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 7674521149379438624776) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996358) (lf 101165807894560) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3408241))) (node (node (node (lf 73735) (lf 100064618266676) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 8486457131592242069548) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832738507) (lf 6493947545257412608012) (lf 14832738507) (lf 14832738507)) (node (lf 1693419988264583256) (lf 8560289146082511536176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 1008911876090232843) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 7527172402059630149686) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531287650685304852) (lf 6051252713483388846100) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3391773)) (node (node (lf 1302679) (lf 8043600157037493141532) (lf 1302679) (lf 1302679)) (node (lf 9076626847213796245654) (lf 8486484164185122619456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 7453223280784909303834) (lf 15101321423) (lf 15101321423)) (lf 3342663)) (node (node (lf 8117414155484147122316) (lf 136347495383080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 954875284611940484) (lf 7674566185375712411656) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 136904835915977) (lf 828755800930730020) (lf 136904835915977) (lf 136904835915977)) (lf 3219847))) (node (node (node (lf 13490004101) (lf 126450682724363) (lf 13490004101) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 109955995090996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 738667310608580620) (lf 7449862223) (lf 7449862223)) (node (lf 210014640652382) (lf 936857580050448454) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5436219409) (lf 1117004866834595916) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 8486484158687564480566) (lf 16040468655) (lf 16040468655)) (node (lf 135254024700054) (lf 7674737328758622568468) (lf 135254024700054) (lf 135254024700054)) (lf 3227943)) (node (node (lf 828750302433935496) (lf 8486367050803601473564) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 532535) (lf 9150566957436944203852) (lf 532535) (lf 532535)) (node (lf 123710025113761) (lf 8560081968405024210970) (lf 123710025113761) (lf 123710025113761)) (lf 3391829)) (node (node (lf 10671579287) (lf 1117004865827602472) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 828755799051681800) (lf 1646665) (lf 1646665)) (node (lf 909359) (lf 828755801064947750) (lf 909359) (lf 909359)) (lf 105562176487435))))) (node (node (node (node (node (lf 286725) (lf 85770967138332) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 1117012562409111592) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964745) (lf 792708307113869320) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976913) (lf 8560081975002093977638) (lf 7449976913) (lf 7449976913))) (node (node (lf 221195) (lf 100059450884103) (lf 221195) (lf 221195)) (node (lf 57727649128487) (lf 126450682773556) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 7453232280287582666764) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 936859779073704010) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 900825483422728250) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 999880487445659668) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 101165808386184) (lf 7822338307344378200092) (lf 101165808386184) (lf 101165808386184)) (node (lf 450607) (lf 9150621005030519259220) (lf 450607) (lf 450607)) (node (lf 1013431976714698912) (lf 7674755346455666966554) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227993))) (node (node (node (lf 1335431) (lf 100064618266664) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 8043600165833586163756) (lf 12953329821) (lf 12953329821)) (node (lf 15638012041) (lf 999873890375893000) (lf 15638012041) (lf 15638012041)) (node (lf 811091) (lf 999890383050309670) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 105557411708939) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 1008918473160097844) (lf 11611234467) (lf 11611234467)) (node (lf 53331750363153) (lf 909828289194442764) (lf 53331750363153) (lf 53331750363153)) (lf 3178765)) (node (node (lf 12013723795) (lf 864776894657396764) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 1035940071326974010) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245001371) (lf 6494019608349008805910) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 981871590588432522) (lf 1035922479140667432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027619828400288) (lf 8559919828922833928200) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108203214782563847118569510) (lf 747685504979615776) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 819749693805658123) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 7822320301741961707564) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162635) (lf 8781316788803793485836) (lf 59928820162635) (lf 59928820162635)) (node (lf 974903) (lf 891809489148756016) (lf 974903) (lf 974903))) (node (node (lf 647215) (lf 136348770959418) (lf 647215) (lf 647215)) (node (lf 103915728511147) (lf 981884780365168694) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 999876089399148556) (lf 14698586323) (lf 14698586323)) (lf 3162391)) (node (node (lf 14295408773) (lf 918820090991247388) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 8486403099391829803072) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 999881586957287446) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 103914386186381) (lf 954863182198259752) (lf 103914386186381) (lf 103914386186381)) (node (lf 1679555) (lf 6493947543058389352456) (lf 1679555) (lf 1679555)) (node (lf 8121032807) (lf 936836689329520672) (lf 8121032807) (lf 8121032807)) (lf 3359091))) (node (node (node (lf 1237127) (lf 105562176487476) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 9150620983040286703660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990906280989769868) (lf 693631314334793740) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200477928) (lf 1044943977549987910) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7600842271574581133446) (lf 1116998270033264704) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 120960574963860) (lf 7674584206371291693076) (lf 120960574963860) (lf 120960574963860)) (lf 3178785)) (node (node (lf 12282224791) (lf 900805692213379100) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 8043699260418551283784) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 747682206444732442) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 270367) (lf 1008911876090232872) (lf 270367) (lf 270367)) (node (lf 12027736542807803314182) (lf 6493992579054663139336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1949866) (lf 792723700276658212) (lf 1949866) (lf 1949866)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 900805696441352220) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 900814488306352172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874249) (lf 101164197281800) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449747505) (lf 936849888703545382) (lf 7449747505) (lf 7449747505))) (node (node (lf 1269899) (lf 864791188308672523) (lf 1269899) (lf 1269899)) (node (lf 57727112224777) (lf 954868679756480564) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 8560036924712169029644) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 1071971067906162768) (lf 3318163) (lf 3318163))) (node (node (lf 14027071633) (lf 1117012562409111563) (lf 14027071633) (lf 14027071633)) (node (lf 4362477613) (lf 1008911876090232890) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248956297288) (lf 828747003898052630) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3309867)) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 936825696159399948) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214430625952) (lf 8560226083593100328986) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3391835))) (node (node (node (lf 1597579) (lf 105557411561483) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 918828887084318764) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 101166478983210) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 112155286781963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 1008922871206674484) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 7453376395475658784780) (lf 123709085556937) (lf 123709085556937)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 981870486713860124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1035944469373550650) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253801626) (lf 792716003695263766) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359031)) (node (node (lf 15944730714125) (lf 105557411659816) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 7674512142180183867400) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 7305703374689027883040) (lf 135805324288199) (lf 135805324288199)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 954857688062918700) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 7305586270103599759372) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130743) (lf 909823887658270768) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 918839882200645643) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 7379562420672666271798) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 8781650055176219508748) (lf 1728707) (lf 1728707)) (lf 3293463)) (node (node (lf 1252017190627065862) (lf 1035913683047710748) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 101717107957927) (lf 8265060184905422045248) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338127) (lf 6125039693076896153626) (lf 6510338127) (lf 6510338127)) (lf 3522881)) (node (node (lf 103914654638221) (lf 1116992771199516712) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758963845) (lf 693629115311538184) (lf 13758963845) (lf 13758963845)) (node (lf 66527500754985) (lf 1044923081460219936) (lf 66527500754985) (lf 66527500754985)) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 112155286732811) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360931) (lf 918834384642424884) (lf 100617059360931) (lf 100617059360931)) (node (lf 6376005711) (lf 6051252709085342334988) (lf 6376005711) (lf 6376005711)) (node (lf 140754200363192) (lf 114361558040656) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 3288473613) (lf 1008916274136809483) (lf 3288473613) (lf 3288473613)) (node (lf 385067) (lf 8486421108292781178934) (lf 385067) (lf 385067)) (node (lf 16577716423) (lf 765693306419363860) (lf 16577716423) (lf 16577716423)) (lf 3293473)) (node (node (lf 10805764233) (lf 1008892084880883740) (lf 10805764233) (lf 10805764233)) (node (lf 12953559213) (lf 9150566955237920948296) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 765696604954247194) (lf 53332287299617) (lf 53332287299617)) (lf 3490125)) (node (node (lf 6375596059) (lf 954873077803057192) (lf 6375596059) (lf 6375596059)) (node (lf 13490512067) (lf 738665111585325064) (lf 13490512067) (lf 13490512067)) (node (lf 893005) (lf 1044936279626416164) (lf 893005) (lf 893005)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 1116978477548142603) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 1008900880973856812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399367) (lf 7674737322161552801800) (lf 14027399367) (lf 14027399367)) (node (lf 1657385143260479568) (lf 1071957877524906022) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 42334217805837) (lf 900819985864507403) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940892388331929608) (lf 1116998268757737524) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465225) (lf 8191120057635816423436) (lf 5436465225) (lf 5436465225)) (node (lf 3514795) (lf 1071984262045827160) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 954873077803057210) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224275482) (lf 720658409657204758) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506477)) (node (node (lf 87421711769747) (lf 94561490010152) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288670369) (lf 6051162634893771505672) (lf 106115288670369) (lf 106115288670369)) (node (lf 1900708) (lf 1071941381092212762) (lf 1900708) (lf 1900708)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 123154362794024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 1035922479140782124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893214411) (lf 6493920523659648335884) (lf 13893214411) (lf 13893214411)) (node (lf 991349) (lf 999892582073565226) (lf 991349) (lf 991349))) (node (node (lf 139275) (lf 119852807700491) (lf 139275) (lf 139275)) (node (lf 59926403964965) (lf 1117012562409111604) (lf 59926403964965) (lf 59926403964965)) (node (lf 8265082710607389065360) (lf 8560181039900245147660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3244303)) (node (node (lf 46732801187861) (lf 7379472334386467536924) (lf 46732801187861) (lf 46732801187861)) (node (lf 100067571941522) (lf 1117012562409111610) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853205) (lf 1044936278686892054) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 1279039888305635340) (lf 119852807651368) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1728707) (lf 6051207670890045292552) (lf 1728707) (lf 1728707)) (node (lf 135805726941351) (lf 8781442900588476366880) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 1220741) (lf 1008900880973791243) (lf 1220741) (lf 1220741)) (node (lf 10773132748219717271556) (lf 9150503889449974857772) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027432139) (lf 6051225687487578062860) (lf 14027432139) (lf 14027432139)) (node (lf 2039929) (lf 999895880608448560) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 981890277923356683) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 8265006136212335362102) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 6125012668180596998164) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 12282159251) (lf 7379517370382741323804) (lf 12282159251) (lf 12282159251)) (node (lf 828762948696850582) (lf 8486457142587358347328) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321435) (lf 6493992588950267789338) (lf 15101321435) (lf 15101321435)) (lf 3227975)) (node (node (lf 8117288054694580748428) (lf 116553870164008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1745101) (lf 6493974564656153624584) (lf 1745101) (lf 1745101)) (node (lf 66527500509225) (lf 828753601907441700) (lf 66527500509225) (lf 66527500509225)) (lf 3506553))) (node (node (node (lf 9740205152082650513412) (lf 119856096297012) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 1035927976698888244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 720652912099065868) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 127555697705048) (lf 1810621) (lf 1810621))) (node (node (lf 5435957257) (lf 981896878281670732) (lf 5435957257) (lf 5435957257)) (node (lf 909359) (lf 8486457137089800208438) (lf 909359) (lf 909359)) (node (lf 135254830104774) (lf 936849887495585812) (lf 135254830104774) (lf 135254830104774)) (lf 3309861)) (node (node (lf 12416458901) (lf 7822284264148849655836) (lf 12416458901) (lf 12416458901)) (node (lf 4362559543) (lf 9150539935839179931724) (lf 4362559543) (lf 4362559543)) (node (lf 1585320401054597152) (lf 7674638252865355120666) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260753)) (node (node (lf 10805829787) (lf 954875276826345512) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 7674593206973476683784) (lf 15503777987) (lf 15503777987)) (node (lf 909415) (lf 909817290588504100) (lf 909415) (lf 909415)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 3489988615) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 7084369473998944649260) (lf 12953329823) (lf 12953329823)) (node (lf 114912455614601) (lf 909801897425715208) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657384043480219696) (lf 8560181054193896308774) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 81000834017453136196747268) (lf 1008906381149601846) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10994466657705893576714) (lf 1035937872303685684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388905489) (lf 7674638245168773726220) (lf 44535388905489) (lf 44535388905489)) (lf 3227913)) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 1117002666804314170) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610379350171) (lf 738672808166719510) (lf 122610379350171) (lf 122610379350171)) (lf 3260721)) (node (node (lf 711654513434574986) (lf 918828887084204072) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 869298094524989600) (lf 828739306377019400) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731273252903) (lf 738678305724858400) (lf 57731273252903) (lf 57731273252903)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 136348502523944) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 7822284272944942678060) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 7674512144379207122956) (lf 14698537163) (lf 14698537163)) (node (lf 991351) (lf 101166881636400) (lf 991351) (lf 991351))) (node (node (lf 385035) (lf 126452897726522) (lf 385035) (lf 385035)) (node (lf 11068532859376786292748) (lf 864791188308705334) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229187940496) (lf 936825694213242892) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178773)) (node (node (lf 14295408787) (lf 819740897712701468) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 7527172407557188288576) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 8560181045397803286550) (lf 15101305037) (lf 15101305037)) (lf 3522875)) (node (node (lf 88521223397517) (lf 100059450884136) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758963907) (lf 675614716802023432) (lf 13758963907) (lf 13758963907)) (node (lf 1108016365787996326) (lf 1044936279357980704) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3441009))) (node (node (node (lf 188423) (lf 100059182432267) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 9150539918246993887276) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980237) (lf 828747003226963980) (lf 13758980237) (lf 13758980237)) (node (lf 1693419988130267224) (lf 8781695110963702595632) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 1035933476472012864) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 7822320307239519846454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287650886656020) (lf 6125039689778361270292) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3440925)) (node (node (lf 1499287) (lf 8264961085922410414108) (lf 1499287) (lf 1499287)) (node (lf 1107986675685179542) (lf 9150566950839874437184) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101321375) (lf 738675007189975066) (lf 15101321375) (lf 15101321375)) (lf 3408201)) (node (node (lf 8117414157133615890572) (lf 900825483422728232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 720650713075810312) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 765702102512386084) (lf 16712016073) (lf 16712016073)) (lf 3375485))) (node (node (node (lf 13490069641) (lf 126453166161972) (lf 13490069641) (lf 13490069641)) (node (lf 26940786663461) (lf 112155286782004) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8560027917512914272268) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 8191291226307494019142) (lf 17249018081) (lf 17249018081))) (node (node (lf 9731940489) (lf 1117004865827602443) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 9150566945342316298294) (lf 11745452199) (lf 11745452199)) (node (lf 135254830006422) (lf 891794095985967124) (lf 135254830006422) (lf 135254830006422)) (lf 3260711)) (node (node (lf 87970997764232) (lf 9150449837458353291292) (lf 87970997764232) (lf 87970997764232)) (node (lf 532527) (lf 9150593979034708475980) (lf 532527) (lf 532527)) (node (lf 141302345490593) (lf 936849887898239002) (lf 141302345490593) (lf 141302345490593)) (lf 3424597)) (node (node (lf 14966579355) (lf 1008922871206674472) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 765686709349597192) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927759) (lf 828759099599880230) (lf 7449927759) (lf 7449927759)) (lf 85765396856843))))))
set_option maxRecDepth 524288 in
private def p36656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe1c6820e9337266c1bc89989ffb07c43804ffb81123dca7fcc34902991d5e06486b70f961d5c7e94ff78ea61a6a7fac05d01161a3c7ea4ff39f3e085a797c2ed1e5d3fc60888fec9fdf1d543b2c7dd0ec93fb604882f901cd1ace02e80c90d661f6c34d8075000e3f1a7e7c05d1f9d3fa602e8fe89fd7032435986b70fb61f2c34d87571fd301cc00483e29fcf01a417d80e69fcb01e47bb82169fbf07b40438fde9fc7034c7f0c0e506411c061a487009fbf046c7eec3491ee53d9e06486b70f961d5c7b34fdb807602727ecc0d306493ade07a84731d6d3f56235805d075a3f527ebc05d1fab100c1f24fd19fa203227e9c05d08060fa27e8c6b70d3e01d27e7c00900e51af635e80c89f9b0ab4190414f80ba053a7e5c34304e93ade14884090d170174345434586960d1475b4fc98d6603227e3cf3104d13f161bc89be9f870174140803f00e13f0634f871c9f7f03cc14282e70e013ce61c583248e0301747b187a10e02099c00980071e713d8e02e86a30d9e3d8a7dec05d02a51d063dc87409e7f032479f82169f77033c07083249f730e0c453470f8f421c3a7dbc24305b91d763a2875c8df31be40644fb580a20b347d9c24304b91ad635a80c89e8f0dac0648f4703213ec67c8838e9f5f040c18e4fad9eee083a7bec0551ef93eae02e80eb013201cc7d4c69f0d550a761b5829c9e5701a47954fa781120a727d2c2931f471c143ea4f858c6e3e127d0c13102fd1cde3f187369f3f3d6c3754f9d8f721c327c7c1031f1d3e6e08683249f331de43a286b08d5f1c3c3d086ae9f2f040c169831c9f2b0bec1924f6f811a040c1698f6e9f2708d42c74f918fa21d2a7c7c2d306413e3617d82749f17196c7c4c6710f9e1f8c3f04f878e521c163e187048d2f1a5c3c04f2b85f63caa25fc4bf0ae53e1631f865a8f1f1f8c3c747d18fa61f4235dc6bb01911df63f1877c9df718ec196833c8e0f1c1c77d83169f070cb419d4f81890a039a7bfc4910ac91a4607f86909efb090412e4f7b80c21ae437f80c90bfe09b27a2c29f01923d143844f798fb61c1a37ec7cb0df93dde375869f8f961a7a7b8c061050a3dc27bac05f029d3dce02f81548e6b1fbc39a4f71807a01c2354c7dd0d513ade31686711d6e1f1a7b7c05101593da63ee87089eaf01847b446f98d661f6c3534691811a011c056468f8eba032434886bc8d0f1be438086870d1e1a6c3ad8f569edb1adc064468b81921acc35b86870d161a6c3ab8f579eae01d27b5c7cb0ead3da611f82689ecf16847b2c3ad07d53d8e038800502993d860258eda8e371f7438d4f5f81263d7623f80e69eb33d640644f5b8f961b2a7acc6cb0f961ada0aac0c90d6e1a2c36581548e431a3c3904f5780120f92363c7db0d8d3cf602f8f3c9eab017c01f80f31ea701c4796c0c91e5a1a6a7a8c7b90db13d3e3a986e69e6b3cd437c4f4d83d605327a5c7db0df11b563ee86d48ea71f6c3a94f4981921adc345875707c53d1e36a8f458fba1ad27a1c6e704213d0607c820f01923cfe79686e68347023c0d14f3d82363cee06486b70d161b2c0a746cd8d9a1ee437f4f39829a01c479bc6c71e6b1f6c34d46c18fba1b02799c68f0e013cc638080c90d1e1aea0d3c08f034d3cbe11f8266834f04940d34719862e032438c8f2d8fb61aca795c24104e91f0630c86958d2a1f02761c023006a09723f6c04d1d851a663f686990fbf1f7c3384f29811e069a793c65506c6057c199835a9e13142425285d11e113c1678287349e4b092431a46978d2e1f5a791c15f06b93c860c781b49e3f12942b84f119e221cd278ec7cf0e4b1f8c3924f1b9dca00da397c7ef0e5d3c662b8877d0fc61e9a78bc4c51e2b15140a284e69e0b1fbc3914ee7867a1c9e3388ee70e4d1a4e34987e11e09197631b865c8f931f24316477f8fa61dfa789c12b0c691e363f7878c9e231fbc3e64f0f8dbe3c363e987269e1719f430b87ed0fde1eea784c6591e0f15c425fc7d10fa61ea225ac4b501a612fa782c5ef0ce13c0e00f803307b93c0612182cb05553b2e1dc8eca9dfb3bf4610840118313bfe33f866e9dfb3bcc6118405182d3bee3ed87189df3033c06985649def19343364ef586de19e2779c40b07fe3072778c06b0ca20fea000c009000a000423683ff07c6053c777c7591ddb1ee436645af87f616bc31a4eeb83f61592774c0d901be00da773c7d30fc93b96122863489f3194427c806b090e0fea771c64d0ccd3b8629f84669dbf192c33647998fb61e6276ec0cd01b608da76dc0650852020276cc57d090612f276bc0650212020276ac065084e0202769c10d1da30e5c1924ecf89521d4c3ed87709d9b0bf43024ecb8126121c22144ff89fe18bc27c45818b06160433c4ec98af615e433c4ec789f613e43288ec49d7b024c1da8ebc9d8b1204035841707660fea761c065021610940404ec183f615f424185649d7f0194240841f07f53af622b847f08853aee2a38eb986e619e275bc7ef0fbd3ad612382aa9d670aec758c6710e2a1f0c3f34eaf8a7e19e2756c5b91d3d3aae25684b301cd3aa63e68ea78fde1fb2752c12d03413a8e31785c10b7a0c0c13a4ea18c6e175c284865e899718dc321865c8993132426580369d3f091c17f827c889b17bc2264e9d861e17c415d4e9b84c60a4a32cc6370cb13a6624e84a516fd) (ReplayFast.packedGroup 6 0xcb439a836ca1833e2432c50bf918221f485ec32d06d942e60458085217142ee7c4865ca173128422850b7810e021410681b6a16742cc3c850b5826e21f2859c7d10cb942c6261851aa15f01843ad8f6b1e663db40078268a15b023408080e6a157007c12e50a98a7214c282bc20f20ae0262853c053015d34560f881ed03ea345282fc10f20bd42963548754a14703dc07580f5193d42861d68409213f0f94801cff700e93bbe0fd810f20051f8e02f87e31dde053284ec6c70d4d426e0d88098a1330ba41c68388a12f15040ef50959fee01ca849c047015d42462b084cd0a5516360fe8125033d161e2c686730b0d423e04c9057042142360848ed5809a3b52845c1f106920532844c4cd0a6a155c2955087823e07dc0de819ea10b067c0d1812d0a55420e190908181ca12e283fc111064141f62da863487770eec31a4f4781120bbc7a3507b9e6a09a283cc3490db21b34133507783a241dc1cac39d072a19e283bc1cf0b020c9419380e5015612ea83ac48107f541ce2618514a0e308ec7e18f3504cd41be0888324a0db10641fd506b88de1d42834c3910cf1419e7d4809a9eab11e47aa506585fa0c72831c2fd06411e7e033879ea0c30bc47b6505f8afa08da82ec36b03da064280ec23d2039416e2b784a8a0b301641ee50578d521ba27d6c03b035a3eb282ac6c30d55414e206856f00f23ddc1084edb82163b6a357c2b10d5d414601d8070a09f1a6c3639030a09b15bc108504b9eea1b3413650499eea00667768018a08f120425b4f7b82023dea822c2d70cf1405603c90150d35410e1d983dca07f1d4435e869b0eba40fa820c40d00f140fe03a903d80120f8a7cfcf9f1ee93d0e3a88f42a07706a40a44fc79f8e1afa81cc02704b940de34f8074a06b123c819c3b307f540c60f5811b1ee940be24780e6a03b407414f502d813240a681486aaa0571a7c03c50298d3e01c280ac6c7029d401e082846301611abe04c86af053d1c1e04482af047a1c1a7facf5b1ee93f9629f82369fbf0edc31a4fdb83de1d427ebc0711e6e3d327e4c66506d13f1e3638f748d331a6433e4fbf8fca1eac2b84fab8ede1f927bdc58109793d9632a836086bf3d6c0a6435786ae18c41af46b780d21ada7aac1ef1e793bf602e8fe48e0f0b9438346f9810a1be2779c0611f8d3ade17a8f7a8b5f01ac2d747ef81163ada3f5c4731fe91a1e03186868fd307947aa44f989f213ea14ec08905391f9e1798fde8fc711d47b247e1810a3eaa3eec5c51df91f6e0f290148fa701ac803414f83ca053a3e5c1e51f7d1f262368fd68f8702147ed47b980aa09723dbc40d1de501d602e807480e30174038407780ba01da039c05d00e501e602e80788323021c0c8426780c2099a04ec0850139027e042809e853f022414f4193810e064a1f3c06307cd0f9603183e48133021404c4431811610c21f1c06307c50fae03183ea87d3018c1f4426d80c209b2134c06104d109ae030826a82a3017c0a8415380be054a0a6c05f029910be045842e8867022c219409b810a026a226c4a108990cfe31d833e867b18ec19e43418c760d0226fc63909bd137631c84dc89b718e426d433b8c760cea151c0890545196e31b865a8cbf18dc32f44d98c721362150c08905411ed63e987c88f631f4c3da47338fa61cca381c7d30e051eb63f187e08ed31f8c3b447118fc61c4236ec7e30db91e1e3e587868d871f2c36147518fb63f223a7c7510e9d1cfe3a8873e8e5b1d4439646e58ea21b923d5c7ad0f551e563d687948f031eb43c0476f8f5a1dba3b1c7ad0ec51b8e3d686e28f471f0c3db476d8f861db23b0c7c30ec118b63f7862c8f431fbc3d847458e8a1e8a3c5c7450f151de63a287788def1e8437b47898f721e22376c7b90dd91a263ee86888de71f7437946718fd619c23f2c7e90ce11f863f086708f8f1f9c338468d8fca19c2316c7c70c59006634680188d131a2400c4fad81e601747d6502786d607b417783889e5f01847974f4d8236017c7a6502183c640827c6c0691f193e0e31d8f82a04b19343354f0181223c02811c0591da93b660878ed88887024c22140b5811a02d2058c08d01613ab60348eac84eb01a413a427d80d209f213cc06904f109de034827684f701a413d42ab81220aaa75ac0911d690fee03583fa815f023405740ad811a02b2059c08d0165020603280809d4b023c75241a1811e06820cfc08f033d069604781a49daf012c76b4f6182163d8274fc0691d3d1c1e383829e9f5b3eb40385021810e04640d581909fcb15bc2068fe4a03f1a1433c4f718e521c563e1871483af03d47b841d583ae19dc0ea501d8dea1c2a38dc2e901f20e3418b47098e361c2280dc68306de3aba80cc1ed0db23e7c1074ff981a21812365c70b0f961b2c36cc1ed00c23fe20cac087032a1b641514f9d8aca1d0e26685308db33e7436c43a78f421d0a1d0c6730cee0e821cfc3a70cea0e7a369c7db0da5405e04280ef0572010c04c46f58f961bd412a5015822e0532809c3630649404604781ff2009403e17d83208f3f07e407346b987ea13f2064c0c90d721ee43cf8554a01b019402580809ff3046c7fc500b8b923c2a804c6b90191401e088848101cd401608890038906039a37cc6f9013940064a9837d12c93f2e17e83248d6f0174064805d0d6e1f2c3658fcb0299)) (q (ReplayFast.packedGroup 6 0x165c02c90caa3970a942f351c98be6025c8e3c7c70eda11528e2c673086e119a8e1c54d0a293eae7d5844ca3830dcc05582dca37f0f0c1ea8036a37b014c05a51bb8c761f028dcc24f231718ec8c551b787ea1702334c6810cd141ee83d8074a36b18dc28490baa36738c465682b11c8146c624e86169f5b078c7d651af805a09d28d6d1210ae546ae11a8180a35308d41d451a78a8e119a8d2c6050bd9468e2f887aca3431eb43e7865e99c3338466c81ad1871467e3e787251df546767cf8216a3371a0c33c5199879612f28cbc33d0e5a1f6432e51958c7e3e228c9c53d0cf14646195833ca31f14f4880518d99ba06b4618518b8e4e3e0a8c4c7cf0e4a3e0a8c3c6431f1318dc7c491858ba6196a8c1c5c50b2d460626184daa2f3024c047853722f145fe26d917d867a45ee3968782a2f3131c2985177803a00b412e5175811a024416f51738f8e1a5430b47c18f821f1a8b8c38306f222428b7c2dd01ae032c19250a188e642828afc72d22bd45b625e8466a2d70cb477351698a9a145a8b3c03b00e63ea43e15165812602442f551638d2a1f1a870d0e10d19447688e84d8a18318dc86051618c9a1a04335515f8fb2196a8aec1af18ed456e67c8d81035e32aa8acc2ff048e09da8abc2fb22a1455602980b0a2a7092c31a5151848209da88fd11f06e602ba836c3b320d9453e0868397063945362d083e8a297022c23a8750a2930a4470a514785e607d47b65145821a450e0fd80e6a2830be4190513f890212e289dc2f9227544f671a82f91ca144ee162913984860aaa89bccad008233ea89ac4c30a2d44b6033912ca2671864898c6950fa944be1d68473080e425684a83e2a25b01ac27f512b821e040461f512988da100c801d00307d1449e01d8449013544962dc827ca2431eac3f2511781ee11ac79d51159d7a30f2886c5670a15442e08b811b1859439e0958f289e77017c79d50d3822e06bc36bc1eb1fea1b5c0c850c980b200da863c6530c691c2617283170e123e9a85fc2e5047a0abc14f4f5988f6166c1f2491b81ca034c13b802101011dae243876a922707947ac8152864f040c058431f864e034418f490d9e1a1d2a483c5470156077a47dc4911d9923062fb85cb0c3121f6753867c90b308d41d1483b888214ca409c5410b111e4e340867888a3047c0cf444f9076246c43e844f0cfe2164489444f90fa114437180850f26204c04381b7040a1e542278859122643242c784af218d114643e87950ede1b8c3c98813010e022c04281b7040a113c42c89132192163c24984af08a223ea42cc6e3010e02143c98813037204c43ca808b10b243ac4839119121921f646089070c721f9422785ef10f921663c9910d10251e4e3c989131076246c33f90be8f27113c42c890d010e022c87587930eda0f3422688faa17f113c470c5df1dc523061e8844e90fb0f3447d485991c2021c044837310b221f4460832d06da1cec38a85f121a53c061808f0091c314ec41d891b11c219e285ac6390f8d2386340911511c123c608284ba8ed70ee41fd444fa16a445c85a910b10b21dac09888f1089e244c28190e7224210f4486444f889e20ec48d867f217e19e2885c8f10ed604c485a83d7120e17c489289130c7220ec48d911d09ba130c885890ca24b18e428190d9a23a137a85ac085011623ec2f790b49d0f18ec3e3476b91e24364483876b1226140c0428e87219e129465f845709693a1e47890d9120e1dac48985030116448447d849b096a3a1a891c7c70d2a187a890c08b010a32e423184a51d0d447e08280b0a19f014c22f90cb876a0f72862c32b0e5a0cea3b5c8f121b2241c227883b123619fc33c876b218a42fe0438085217e0dcc867476b9076246c47890d9120e022c043876b21622434865910b11f544763c087e4a21719342668557211213dc21c843507f5432e0458085216b114c3b38735217d1dae3cb873f217d113e2278913219214d42a08791121a204c3bf84c3216a1372227c08701160214281910b2162432c48688130a7223ec24d844f0ed61dfc85a84dea217022c04287930eda44744868539221544763c787a70a063c7e2a68f1ea1b3021c04580852232243488085430a7a23ec489849b21d61e4c3b690d8a23715342b951198a6e131c27351138c6e1eb241dc83b0f9e1f343c78ea7222623ec88c890d099a440a88cc087011642c488bc3d7120d44561bc88c0a22720ec888c7d10c6e443e2f7868ca17317bc85c510d810e021485a81b8a20714e431f843d0a56440c2f2510b91f6126c227510982be441e32a8500a20b19541ad483b8c7e20ec32d51038bea152c33e43b78b2e01641db83dca203131427350ff887a422287ec5570a591ce639c90fb9e1a3bea87cc65502be0d6a87bc22f074543d629c843d0a5543ce37187e4a1e31e9c2b850ef8caa057c27d50ed8c1619f2875c54d0a3143a63be84dea1cf021c04590b121cb130c871c79121c31dfc26d50df8c7e197286ec7a70f521df43e884db0c46197286dc4a121b317bc22850d7898e14aa86ac4cd0a5942fe0438089217d0876116821d01cd434e042808906e20dcc470885921a30c3c15f50cf8e7a21f440986e3219b04dc0dc483b8ba620ea864c087011614d429e90c8a197021c04585450a76432648690b1120d431e2f788faa18b17c442c50c38fbe) (q (ReplayFast.packedGroup 6 0x3d403580691bb2321401f82b91a7b40a43e14879860a0a1491547fd804a006c1b8924c8b0719e406d806b00d2019c2c1839123be38046958daf193a378c6ba834901e600ec1408fd68b0701ac03492091c0236bc64e8de301e600ec7e1869d0d521f0c04d82ad03520dd22bdc3e107fa01ac7418e65081a39fc43c81770b110f8606e806b0d060f842c187fd0af641bc72447fd80d64824722840d1c8d160e34180dd0806101c2c1857b241239422c1d21b1d150f861fe80df019a01a4033805b01ea1ff42018409080e34f41428dc71d16351c74a85950b0612e46fd8dcd088a118c01f81e507c2331a6e3c0670afe15ec6e38d431c3b0d243e54d3d9c4e15ec71147fd80d601a43fe8e1d0af637c23fec2e7050a1ff45eec0f51ff91ff603580671a7634f4206857b1a71125e2e68bad07fa01ac0338065225a491c3ee925b17ba37c460b8bbb183a16545f5823b24c61a0c2bf920917b6300c07d827f092e1ff25eed25b00d601943ee912d07fa2f746108c2908da497c2ca8bef24c201a40328bf90476019c5df86830afe48245ef8c0701f609fc3fec2e703ca016c1a4838d04ce1ff47984bdda4b601ac03287dd225a0ff4034806707fe2fdc5de8c230b2a2fb493186830cfe15fc9048bdd180a09fc41f80f900b618fc7c287cd1d4e19f423d838d0ffa48d2931d25f24c305dc2c7525f8052006c272925d8a7e0f7292dc06b00ca302c60783ff1819491e1fe80df019a491c25c5259833e2f2a92bc5571d790f86173823b05721be404e83e10d561bf41345255872241ba929c0250036009c3dc83732499493e0f28216a49b0f5c0a45247975a173489684571d920f5c06e80250036009c0a4837321d30aac2f54e7d856a2fea43cc0290036118427283dc8b9b39f41a39217122a493448885cd10f139f61a39217122a240c28380651cfa0ff403591fd0fba340432f4e7d868e485c48a89030a0e39f41fe80df019a100c204924701be03340348595097a388c740d2531bf139f61a390e91cfa0f5c2499217122a01ac03289030a0e3a046f84e7d868e037c06683fd097a39f2913c625067921e61a39217122a488443c86551f0a227c90cc7cf0e4a464273ec06b00d2019470c8e7d182d43a61fe80df019a00a400d84b707ba37c491086550ca24862740cc191cfb2ecc2ca925319cd37c603580691c36489c70c4ce79be610346f84bb3976610342078e84976739f42088e80975b2ecc0358065175a339c67e840d19fd341e01f823b05023f0c34e86a10de61bb412a8211042e0ab40d4838b06e9340687487ce99cf01ac5d98d01249e48f25d9cbb30812101c6848bb3068e0ff468391fd080649542ca8ce6a4ab01a46769253850220da683cbb3080e100c6838d03249f0194033924b8afa05fa5d9c0651766493c1fe91fd2495493e033806502fe15f4925cbb107fe2eba48cc7591ed63bb47b6800d1ee90d1e2b38347094a0ff406f80cd00d6019448c84bd182d24661a383fd01be033425e84a5242e037c06e806900ca2fdc6108509249e24642d08605184949262938564a4270f841344347a49217142529213080e490c9254257847600fc07987cb00e20d1c34e833d0de6095a928c2f30e01492e9098407249212941fe921701be033403484bd1c4616546fc8281107d484e90b925124961424281891912124884440863d0caa228c8c892130e45492e25283fd2495494625283fd242e492c927c5090a062424926c6512441492e06f80cd00d64932924c4a507fa037c066806b2492492c208924d897a39f2925c3fd01be033403584bd1d0149262038409094a0ff406f80cd248f12f474652458e4a0d022a1c5432201490e783865ea483101c733523f80ce01940c2523d87fa47f282ac1b120a948ee32891fea47318fc33e5237887a179291ac34905e6244a347c68f07d548ce1d6842e978307ac79e4bab81b600947944b958f9e1c9419d4b9397262eac5c881ad17512e4e5c98b95035e2f025c9c1b103562e4a82ac09b20aa04ea84fc017000e427a918c69b0ea60f8a852d0a5013548be3928749245b0c4c1c7522b80d601a40328bf5245337641458e00a44f01ac034806507fe10345fa488d86262232912c27f0502301a911c0670692350a90ec0df01b601ac033921ca44301ac03384c509f9487e2d0827f1071487627e84cd0ac9486e8378e56a433227c4888263106d485e89680df01b601ac03385650c9a133427e52158c8a485243ec87d0f4948562b887a524273a9c908c5f70cf9241e1b98906a41f1c9419e520d822e3cea905cbd5050e2f5a904c0dd019a0c92903c2890522368a902c53b0cf1480e8bd8efaa4030a141408de0a3ff01ac03485c0a3fb037c06684bc9fd31a843ac84031fd142660f39098a3f70b9c77946878d0e09a28fcc633049947de095812103b147d629d81dea06f12a481b8774a3e7123c1fd51f18b6645426d4cdb5050a36a28f7c45f23db0ed422151eb823206bc0c945258a4a3ca28f4cf2504e9479e08081bf0159479606680cb076a015c01b51e385da09b221ac539086a42428f0c0ff0101477e0e28450a3bb0dcc0ed909723b7047c79451d980ce01948ebc23502fd47560348277005a039a8e9c4c523a3195431a4ef58d063bd28e7c65509f545fe311862522fd47362a0858a9e0317ac78085e4a197) (ReplayFast.packedGroup 6 0xa400d80af07ba06a46014c1980d60ff406f80cd003630645d984b7223e1602627c7cb022e01ac0348c4f1e7a104470f8cb183ae1a6c363908a990b115c75e911907b9313e3e58e65007a0ff40358c4f1be20a140eb869d0de616546738c85196210346594c8584760ae412a4c4f8262037c06680290036313c25b918f07b9313e627859510f1313e22b844501ea00f4038869b0d3a1b1c3548595190a0b9c68e8ed9189d34766838fc6989f01ac02d8cb5195e07cc8a547cb81ea00f403583fd00d2019c6918d3b050a10342088d3900e234fc34e86a91ef6313c3e58445013a0ae42ca8d1c9ef7037c066801b1ef6118c88f4ff5857202627f2c1f302993f1e03580671a3a045c8454fa1861e0e3a7cbd23d1eaf15f48964f3d81ea01ac03480671a76386c74ac28505ce3ff2742c2d1175539961cb92089b9b07c49284c1b81b603342a38fe49833118c5d94c17839e19e260ac06702fd300e26b813a97eb15141ee417d84ae04c4033806502f921e643c806b24562fae1408de297b7045c7fa4bbb909e095a5d5c01b2071204684481a0808b01ac03282571816011460c409f836203b404d404587fa036c06680290036011426b85030a0e0f74408884f013e14fc11b83671229027e04f867907363b74480c57f2259027e032806b01b600941c98e8524b2019403580671776045c7ba86c90d5200a400d83dd088a01a45fa80cd010e027c5d090cf08c602b460a8c17059e0b542358c031b9a03f479e409f808206bc04f82ad06e920461fe804509ae00a400d806b00ca0f7422285070a06019c5dd8117026203740d4854710222e840208bab12022f2c0ee81eb06e63dd436486a9013603bc7ab4bab80ca01ac5d08bdb01da3992480c1c10cf21ff40358065183615fc90b891490230ff4014801b07ba151c034806b00ca2fd40338bbb219e118c0558c15182e022c235889b18060b9c07e8f3b03ca07ac5ed91e717950116032806b00ce04c406d80251e622eac5d08045179606840df817e808b019403581311e622eac5d083fd019a006c02280af1022150c480818f116120462a18810909f01940338fa0808b019403580671776045c0f58f750d921b045d58ba1026206a409d804517d6213c0bf4dc78a8a4402427c06500d60374014801b03a2073c33c839b1f2e300c8808dc707ba02ac4274bab80ca01ac0338bbb022e2eac5e581eb1f8e3a527abd14f18053cc60358067223213fc2ab92171207240c28489089d2b01040d7813a9d07036c0128e829d0b019403580671776036c01281eb17963a0e0e0819e9cff00a400d853d24b93996032806b00ce2eec0f2811700d22fd473282110dd63d6c8454e6581b601ac0328025035206ac92c4e49808203b482a4df581be03743024df38ca217026e6c2e705da2fea69ec34302a5349632885009a0f0ae404e4bad8aaa1d14368489ba4120e661cc90688b4717dc2d146978d2e197a416c72d0681206e31986310a01095e12b87fd8a9644b22e6c65b1e3a0cf22c1c06b24b615ee2bd8407080639ba2bdce63092f103473043e180d601941a387dd07c20ffc6114347880e0d1a1f0c06b00ca1f74614434788061024746425787fa03745d685cd092e0f8412b8403080e497c1a3857b1cde3b4c2c7457b87fa101c92f83e100ce019433c8583030a037492a4347892e095c2038403175a17341f0834724c239ba2bcc23f1de50d1e5d685cd092e095c2038583081201a403383471b9e38a46a48e1d1cb10d1e5d685cd092e095c20385790b0601a403383471a2e34bc6928595050a0b9c68f8067080e01a4692823b01e6036c02d91df1a26021c0f18fc30d363d2c9098750868f2eb42e6849704ae101c2c1834700d215ec7028db30b2a03cc0f28d071bcd15ee5d685cd092e095c2038583068e01a407a857b1b4e16540f28ddb007e0a2c03886a10dda1d7e1c682168b0715f40bb8e748af7125c12b84071036111422b875f08c60ab42c1857b011632e23afc49710361d7c24b8285175a1ff4416481b87fa1f2a3afc2851035160e1738285080e111422b857b18ee32e42ca84730fd231f22bdc28501ea00ec69e457987c219e212bcbad0b9a125c1f083fd00d6095c2bc840d24c639822bcc06b07fa498c7314257975a173424b857b07c201ac03480670af215f42c18e631a76386c6e080f303ca095c74282890cf21d7c72382e70e011d7e035802707221d7c6f9803f00d601a470d828901ba0334038869d0de60c8c11d82ad04a91ee61768f568ebf0b443dc42578b8a019c03585831a7617345d684970af615f46e081e501e601a470d8493068e03742ca84131be61d7c1408fc30e4a1a843768217071641bc12b8e468b0717345d684970af615f403380650b0606123e5c0df019a12e22c1c497082217345d6857b0afa15e41f083fd019a01ac03380290036160c6e18d3f01e607946e686791c920f7488f8145196e019c0358d3f03ca03cc0348e1f05e60d24380889b0f96200c1408e4b012e37d416888449c93019c0358d3f00d2387c17987010502494c6fa4dcd80ce01ac69f80691c3e0d0c3e58e4b01ba03348094daf850241c22c1c0cd07fa037c25c84450b9a2eb424b857b0afa15e41f0859508c619e42c187fd10f236bc1b9881b105b0c3c4164dc7861e23426d7cbad004a006c9264c8590f2)))) (q (q (ReplayFast.packedGroup 6 0x62485e527d80623ca293dc131067949e6195833ea4ef19fc33c5275860a0e3a7d8cfb10cb9086e10d80e6a4e7194427b45c38ca2170a8b5c63b22d549c677d8f1d1f0949be1218596a4db171c9088f319e621fca935c4d1006d49a60af84fea4cf174432c526583fa04940d052638b8a197a930c65d09b71f3c392877d09b5497e08784bca4bb12bc2c252278f5a1a343e78f0d244e196a92cc5d924b1213e252884ea4231914908525b8c9a13da92cc64b0b79494e7868340a49b2a2c1be8a6ca497087c1b383a2a48b49143e752498986470a923c137248d1ede2688634868f0d1c3db5247841a48f68c8890d921a0e3a7c8c38f1f22196a859c63f216548ae28284dea4530c6c1704f05a17a3c147c152238c260e3a90fc5dd0b7d486690c84caa4373c3419e52138c6e18e4559520783ee039a8fec7ad0f9e3e12489c05f1225479e1b1835690db00a443651e38a0614144c251e18626448a8efc64d0c69477617c8324a39b19442f0519d9e1e0d02407c029101d4586252861ea2bb08340da514f823e052226dc4db229b18ac19e51478c7e42ea894c5030a0a2a8281bc0f7206d44962a091dca11f03b484746af81de1aba7a3c1ed1e8d414e07b90529dfb03dc77e4c0381f2300a2d1c6450b453fa607b8fe89b53481c6d45121899a43ba88fc061228d427e0798210a13703dc89447e383e61f8a83cc2f320f11fae07b87ea9a0f010c68348138452204a849c47b22991b5e08d86d6a117010484d429d85de0a723f0c03b0fc130960ff8c24a0e307fc3fd4543a31e150a04fc041013d403e084900ea0bf0c0c8925057820a447a82ac1fb20bd1f6e02f87da8f8703ac3e1452583fe149281cc67f204940b602391e0a0530d9c8b04eb585fe3ad27fec5a10d0d3fd6043808921793fae2488fc98602039a7e3c4a10ae13e5e11a85889ef704c41a0422f845e47327abc24104e93cf62c2858902d23b1a3e2c76f0f893cc63e88f849d530bec13d4e839fd6000c00890949d03090413c4e7f877641d2732c4430bd5391e30f91310cbd3916319835c9c031a6c0394df1855e1c6a343d09f0d0d378e11f91e29a7701540a4449f893e45746aa4d398a7a139a695c111021a161a4f9c6530b791f762e385d313e50d1e1a387dc9767042419247b7868e308c3db8c28868f0d1c5d94c4f8076313a292c12d0a49348e36681529a3b08ec179826699cf03fc8494cb3898e14b2228c1ff08a132c628290c0993b16ac8f94c4f81d640b2294c12d0a523ca25f5d229050a2faa612c4892491306e21d85e4983300f407a8070977b19442de44a7848209f212bc053015901167b583e28053019c1fe8257008a00a425384070806350c8fe80670052011412b84a7080e01942018d4302621ff49258d46894f019c0328131177e0ffc2538bbc980b151c0ef4c0383623fd25fac69b00e11bd637a86aa97db06fc0574bcd89861362484c4c109b1240e33e8ea90cb923e6098918e909f44842bb47fb8a4e0682360c765086105560f281548b0707948ce43e1836205f6076905680b702140458c868053095c022813100d2016c2038403005205f41f08e2323b2482472880f5050a0b9c2ca8df9244641c20bec2570262019c032817d02fd127e0d881ab18cd05f67ab8029808a127c1fe805b080e095c201811702fa04c4034806700ca485c0bf923d1c46160c014889b196239422c1c0691c460e5c7288285107d00a606d80cd0052006c11b8c1b17e9127e1fe80df019a12f402d80450812100c203806b00ce0f8427f854b2486127a2a1c06700d613fc06f80db0b05127e0348e230b2a3a0202dc2570262016c2a183fd01be036c03580670052006c27f849f07ba160e88c85648a87011402d83ff0a860f8412b817d07fa39fc2c186c10cfe163c034806517ee037c06e859517da17647698605180a487c61246c180ca04c4033817f0452463c40a8909026e22022c1c04500b60ffc032854300d22fdc1f08257080a04c406d8067004a141c798918f0b2a05fc8ec822917da3e1410288d1034208ec1bf87d9179a41e43a7827f071d150e12b805b0262129e4278f5707fa037c06684b7093f150c90b89030a06141c48a405b84ae04c4033806500b605fa0aac0f91e75016e0be804504ae0ff40328f97184211b43fd88f9094e127c08b806500b605340aa86c9010a022c00186c1174a307c22f8c02894f019406e80fd094d127e1fe8065093e39fc0f58bcf1d06160a47cc06500d20d245fc449f80ca095c0be8117008a3e5c610846d093d1fee034806517f2037417384a79da6301a24fc06501b603343fd8237183201a45fc805b05e60d240f88155094e127c07e88f9180e306c44d4c19810a021c5d281bf179d1fee034806517f2016c1cb8c0705ce03f41a481f102aa0d8c3fd4901871e15dc3d5874c8b07240433c417d82fa160a5ddc5951bd505f67cb817c90f307943e5c1171ee915ee0f98f74839f3e4432f4045808a01ac0e78bbb07fa15ec7ab91fc839f2eec02283fd00d639940e78e47081a10447228e4b00d63dec64e80eb00d6019c69580691c02165443c8de305e60d2483841cf87fa2eec12b8045007a01ac066801b01ea1f2c08b8c4f18323dec6f8828505ce075c34e86c10de61654673823b20e20d0c601846504aa0ab405681cf0cf20e6c7e44c03819a) (ReplayFast.packedGroup 6 0x4e7e0148830a73b0c0c13b539b8cfa191459e939986f22d92481c63f12054e5e589838315b54e5624d8576a7270a2c13f8bf2a723304472082851c294e3e8df938d8caa134419a86348283151426480370282139a9c5c15d04053c8e32a8f22a713057c1ab5387981e313c65553858bde430e31d90c2a60b4c1457c53838a0a2b12981d30316922d642818b62a6074c0c283850516894e0671f838d1b794dfe6ff920118014df619b8fdea6eb03dc741c0631d054db6585936787062b4a9b2c37d06f22b329b0cb5f0a9a2d8a9afc54124ed488e2f78b20844b048409186348437089410d51f7a6ca37fc1448c0096c314ec2954aef86ca0d624f3c32d06562b223e2d1891f0908b69ba859704b2093c02c85eb076a08b42458093085a17d41b9935f087a14ec9b086790d0a4db43028ecd26ce037416e8037012a066c296854b0c9a18d4194833523ee08143e289e716c20df419d87290e461db4753844d24222bba5b0cb610c8e19f43f887250ed23e0c2268b0896c32b642e589c093cf488c1be8b610b96279a911cb010b96272a3e2c63b26f61f1419d872b0e5a1c943d586710e92488c2ba47c58f8a2b441c18b08a6f74ddc9bcc37d06f22b229bbcad707062c3a9b6c53b0c96180c8ff8635006e04848fb812b03ba14b40fd90aca6cf08b41b985eb26ea165c02c825926be14ec33c8685076a4d8421e848b012610b42fa86051d9a037416e8037012a066c296854b0c9a18d419a91f7040a4d9c9b6937926ee15d425089b30b962aa29bbc7a70ed2436c9bb5379935e172c54a536da6da1f149bbc37d14dd4db63e28a8ca6cf29d41be8a92a6bf0ed4245809306e6110c8f7854723820bf419280cd021a00dc483811f03b51f1625085ef0f8a436a992c49d26d143f62a69324845b17ac245809326ce096412d822d26be4dd41da844321fa194c30191ff26d943f61da848b08864d842a090fca6eb16549b3537380ce0d5a9b8c72d0bde19c29b6c54106e6087401b936d03364dbe05081daa6db150407381990ab600dc9b5c4d50a594da62f79122a24b057c27e422d8156470421e82fd064a033c1169124a6cf0dcc16f82d901423f2a9afc3730bd6122c049825904b616541da844326be4d8624580930c5e135401b80dd23fe18129afd35f0c0619449b05365850e0a445f9536394d60e0c53d53618a8218d48ff8337043a47da9afc541091643f6049860501ba00dc0cd90fca6bb098c534535b8bde3e2274dcf871d352d9e25284a116cd4d662a58f319e6248e29abc2fd05b94d5624591eca6a7150477a53518ca216fa9a7c2b9189d4d3632985bea697150433f82290b1d4d2626190e30a2d4c9e99387dea68f12bc2c744ab896212ac073533ba676139a9a2ca8d07962a2a9a1c7110e914d067cc84a8a67f1e3489a52bfa57e1a3299ed17b09b94cee0988ee6a673177477153378c46145a43ec87d0ae54cd61b2866aa05f01ac817533389f613f42468564a663016412e53078be2171c2fb9306a65f174c4f251478c6e451a996c30f061a2792995c30d0c314ca62e9830d1c8d4c9e3c68516a64b126c28193239e322f32334c3670cd14c8618989a28cdb193c336531f861e186298ec30f061a279a336c3650cd94c6e2668634a36f19448db5319977a4c5e1818274a62b0fd4215531386c643e2988c3f517793c1e783865c9ecb057c7b2530f804200d41ee530d89d618d285dc6710e5a0cec31290baa617130c8b450c18be24302984c30d22454c1e18692e885770c3415d53059606140c5735303a6062d52894d12915422aec2818ab2a2534c14894850915354c1654e8507155d4c0e2848b40a6032bd42838ae2a2db023404980cb01b245b25eec2f317b94bfe25084a515314bf62508616a5f7473431a52f98ba2174c4d852f78ba22a728d0c63723414bd6047808d03b9445e04591169dcf18ec77352f389423efa978c3290c7e465a337c3670cdd4bbe8a68516a5db176433652eb84a20cea3e2c7c50c2d4ba68998f84a5cf17dc2e38616a2bb04dc8ae52e5826e20b2971c5090ba24682970c25125614b7e3219292a5bb15348789248a5b71eb496cc749071d4b5e2a69210a5ab131492d52d385d61c62968c20d0ae54b3e0989100a43718dc90d52cd8c6e42ea965c49b0ae13e461068f90897f12fc32e52c58c6e1a3478692c523214b2609881b8a58f04c48c8521ba5261a34312921aa58b04c427352c38c761eb295bc305256d4af639692bca583130c88e52bf9e1a4af6312833aa2fb45f426f47a18f421f3253bc64114ed4aee2828ab8a57318fc9495291849e165a88ec6392239132e94884caa56f08141c744f78ca20fd427b52b580a202d2959c50525254ac6195833a905b20b43384453812e114a18ec111063943168628670a55f122c07342c19d620b02956c0970fca1dbc22952ab8a0a4aa609b9260a54f00a444a52a580a202ba94cc32b25314a8e2829261a2fe4982950c7e50e4e4a7e19e8781253b18ac26e529b820a02ba94cc24f06754a5e09b9295a29a1372949c63b21752e565ca8f84a5230cac5ca528f810a021c6368c6124b2021c042844f22b2168462c528d8ca218d2945c16909fd3c7678e865ea5130dbc3c95287a10e1622479c02911e5232e01488caa50b063c85e50f18f1e43c2941c10b01014a060988efaa4ff)) (q (ReplayFast.packedGroup 6 0x159c37786eb28b11bbe2ca83c90d3e356c9748c9d0bcd0d2e07683df17a216540b68bb50b06079400282170dd61ba4377869f1eb61e1c354872128ca101c5e38bc302a6143415c82e91a0e0d2c9ad8316a8cb2f3c6bc945f1abd518e8b28036a8c33c94a034bd1a8c2101c2028bd0a8c32f3c2048d948b0703b42c18bb49ab72f2c6ad8d750076517e1458070976b2ed468984071a2151763768216a8af03b41c5856728ae5154350945b8dda51660f38216a8af1a0c29e80ed288e06b4102918f0b1206a4228838b0ace135c5e781e7042e1bac3c3850aa8ab00ec0395453917e085aa28c0cf01c612e2a27c2050d06513629e858ea89707fc0cf54498112021c62d4709847a0abc3844707986e30c43838c34a6fb00d4019937c9fe707947f9814ca88f0814341853d288b1fb42c75443835a010c04d544186e64d7aa1fc67f0b1d413607d904ca87b17642cb543b848e0bfc13a543982123e52a1bd0af07ca50d600880171de550ce17e8fd91d99416e1ff905aa84b11f4238857080330d34a12805f003150c621e90a88bf717ec2a7867ca85f0c0c13d542d91b624e2a15c15f030950a633f8ee2a84f0fdc2e05425869a07c47ba45e9853617a2a11c48908855086319863109f51e6e2aa81930daa1e6aa0fc21f073d5076220852aa837134427e541986c6089c1cf54178c6e47f2478c0591c55116e22d88f0a1db1e9c3f890ed0ae13d760fb808f021e3d729bac1f7033d305e0e88c16a5d313bc27491529fa301747e851ff9e4a09e28f3c5b320d9427601e8119035603cc0c993f100e53b7604882ff01cd397e23983ad07c5393608c81e3032538262b581e9213d381e09290708fb7027c84e87da9beb041423f845b015e008c2214cb38a6e32ca698c0f500e93026350807290db17bc7d547fd8c9a21b43fe8edd0caa019c032836903091ff641b87fd181214144368d311e2e2342698c8370ffa3024282865506fa3c5c44e4d01849e460a604c86d181223ca3fec86d0ffa23cc90b8c098caa24561be88a291e7193447147fd8ffa18f432e87cd1d4e21b432888f32422237a479c65511130df41bc888891db10b42f248e980d2019c8f348db826e464245fcf7700e522e606d80250cf20dc40cf486d917221b432683d111e521b645c886d00520f4432a88950c5e0f5c45f92c509ca150a45fc5ef11d121b61e8886c9173195445c885d0706218245cc0df01b644b42b286510caa20dc45c88db11420e0c45f48db91b618f4033806502fe04c447685051a021972476c8350b9e49c445848dba25a019c03280250036089c0a48183072608142a5863d073612fc41a85cf1e6217d46048678897f141425f48b98c9a195445183831185227e898865a906f20dc46d802911da227c2ed8914913f236c329889f070622e248ad1ff11b737d448a88da981314742f2491580d2019c45c838323ce227a488c5d3061a17c497448dba82e236c18980cd01ba0c9448885cb1c0e38241309217122a178432083fd230a1f543e686951d4e01ac0338065242217dc7268d31181218740f8847926e9382648888db0626033406e832500d217dc7044e0780d601a472f8e4b0b42381aa0bc06b00d2170aa0ac5b92739492e340924a980701046014fe988da3fa2337c6810cdd08be341822e9a0f03bc68348138cfe204a845c0ed21154f8e29a93e2a6d714ec9b553358c9e19fc99a523580c248d242cc68310b141de08290769233017c48c46ff8dfe1a84038800704d142567f484031dda053c00a800521292f060438bc0921b243477d50d98c724362a09c31b0632039aa08c1371df5503e02b83dca81b043c7c04f0f9e1e3beaa05c2fd228948a60509228a8134f6c1905407979e357c6b38d1305024942a02c08f012614c2a01c165280313f49e584faa7ff4e949d753fd82be43bc9fdc63322094fe63178631025d02c607f80b0a7ef38ac29853eb8a764faa9fac37914f94fce32a84fca7e31b5434e53ef8b6e18d29f6c4c309b94fae5b08531212207fc07353058ca61702980d30126094fa612c8596a70f303c6f69387050238429f3c6551fbd4f962ab93e3038216229f1c55721a94f864d8850913711ede32887b6a78b19d40ef527da4fa0aaa717ce2f1c7e0ac46554e2b81264f126efcddf1c56328415a8de69bbf377c15782b91929377e63e82b11bbd28761be837914394f7e9d291d0a6d7066c9b551d1899a47429eecf9d0a5d4f6e17c82fd0bcd4f6617c82aaa7af034415553ab8b2e01649d55331848a4cc2855c03121554f567108c1f050a393a9e2c3b5006d4ede9db8b1b0a0e2cb29dbc505276d0ef61de8442a6034c0428493c4a7a717d42f352138c76484a9e8d21d22594f3e0df81c3030d4f366bc838d1aa94f2e24683faa79311042f253c7833214b29e2cadf15c6141457353978ca64e9431a5365a6ca4e5a9e1c37915814f0601e8072a77f17cc16153bd83ca3cea9ddd3a126ff3f144e05201a6fe2fa49008dd6a773094414953b78a122c5a9dac2511f054ece5ac835d86f22cc2094c35d025218d29d8c401081e302a9d7c6550f6d4eb65258505148d4eae2f58fb30b2d4e9619993a4a6e701a49b9500780a6401a9d4ca4d14ca140c52f53a786d2061a9c9c4cd16c14dfe9c9937e845b08b42f353a5866a00da9d1c483096d4e861be838313a1) (q (ReplayFast.packedGroup 6 0x536620d94908af302242bc54d78c1a3112a6ac28704fe0a146228c311722183c7b08c3ea9a703f417a828520f7100c73e46b38b3a41ec35954d19856533e2788c42a0f7000c007907a8e031c0461554cd851630c2a65cf6b07d1532661c94c782e653165c894c3880e3102a5fc1e7297d53063078c46a97f05c461754bd82e630e2a5dc2d3200d4e0e2d48634a6f3106464e4ce197e233827becf7d06fa0de45654a2b943a287c1c18a2aa6ef13a42778f249a374d9468d837926f20df49c14d1ba6da14149bb4c4d81e6083a624cc49056a0abc6264c4998920ac468d54b98a0a2a4c282813712f552de5ac897f026e2a5aa5ad3a52209059e0b391cea78f14ec9e354b386d60a8aa58c02307f552be3648f69053952b60f28152a2cf03ac8b354ab809e0522a54c05702911ace17a82890d65529e8ac915705bd529679d8919294700541f154a1a94237bc70a828118215286a50828905062fa2a50cdd7051e2fca9c8c2210b0d32061108588978f2f1c6408b9d050e2e62640c289052232025e3cca5178e2e9a905d1f72721147e0ff851f034536a66d4920b17c1438e26190e30a29527e1be8ac8a93b15948c680e6a93704ac0cf549986fa4f0aa4bc1ad211d525631d91c8a9270424a48c04d0101523e22e851d1a214a7609b929d1dcd5236262928ca7bb12842bb4c8f826e3b9a24fc49f191d4b6e31b92daa31b036406a8093011e4f726a6c08d012219d416f4cdd812e115266ad18d19a931be6378d4d035e33728d2cf6b1cbd45b61e6916c98e306bc6384be79ad232440d68daa97372e6c5f38b97055e2e725f3c2b1056a2f9a862c24f21892fee06c80d7012602448d24be5835a08425cdcb9b17ca0ae45fd548ba48a3e12a44c76b20ea119a854c03309a642a4a25852aa90f0b7ca42c103015d520e19781330679520631b85c70f8151fe2a590f4a2bf190c8af92b0a8fb03cc039547b8ea61e12a3ccff71cbd51de1738268a8eb02941704ecf9d9e397aa39c463214d51c609b8aaaa14b03c472f8449214951be354809aa8db07c43e5546b8442157c2c45469932604dc5c254678bea48e29dcc65306c13e1e7c393b8a8cb114429540b5809e02d2a31c0572201517e24e861ea8b34ffc01b540b8922502aa2bc49109121792a27c4cd0779511e18989a0a81b017407a82e520111bbe5e1828b0ddd4cde26291258caa4492984c5370cf14ba62a69238a4af14d42a081a08163011c05851db82da4402877c4c521dd46be02b918e9ffb057c0c14c5f8c8646125f8cffd17e2317a834c2b9002e002437d86f304a93c2e2fb86451e154066048830128193ff60d88c5e9f8306c40d58c5884d70bcc1354f7d96220e0c56c4e7d88f63ff26efc3971f95376607580749bab079c07d86bc9aeb1534753878d266e19f26abc585021e16226a8c6390f59337e33f866698e731cc6194cd780460202647cc4119b606b46714c7399ae06b466f4c5f98e606ac62f4bf1835e354244fc89f0c3d2fae2f891228deb010c15c86f51a0d2f8e8d780e6978f0a146474bc3807e517a5dcc29100f1251601f80728e3f1bb438f434b86962f1c2f54801850a1bfa2c1c27b04ee0d4c792434b8a7a3bd4341820501da511c1a5918f1efa0e2c2b382190dd61ba43548bc707a220044a2858f0b12120c34f845117861bf402b8bc504722ee42cc85830c0a17922c1c0d10b052f1615583010bc92f0e29e839903092ede01d8098928b463c2718f1490030814341853d231e162404a855f0aae20048ed8d7490032edc1e883b3040a1a0c29e918f0b1e16242418ef109c6015c076834b0716159c10c86e90d5200ec04d86350652089404c86eb0d3e01c403589451efa04c4a238095030a41a45e18bc5100200da5e2d2e91dca377a5e1c5f30716086437587870926135c208850d0c6e4c22400c5f31dce20025dbd1650a7a1a0c102918f0b12163c1e885570abe0e2c2b3834b01da086437486a90dd63d6c7be84e3288e476c09f82050766120c778806b00ae03b401b8bb703ca2f0a5dbc3b300d6015c01b84831de24ba47728bb7030a41a473e4bc39eea001408d809925d23b945e282b5178525161a583d11efa08148c79447128a06140a2836713092516098818506c605144948957128a190c8c287cf0e4a3bec4b34bc78a7a1a0c102858924ae163a5dcc0ed1d6a3ecc5dc8bc717d62f8c6ed8dd9080e51525f5c2e704d20a145db901917852f1e68d8d57203237525dcc0ed202e2fac5e38bb920322fc25f5c04328aa01c47e18beb080e38127bec205231e05b4341853d0b1e16241cf811109060f442c14e7d8086405c73e80989aeb0dc40ed4d65a2a60aaa6adc4890a4e47b2688c48923d92f4620384091a112f2e12385ad04ed2ed628881a08ddf3f0418b434ba8ae0ff4a2782050d0614f41a5839f0b12120c088858387ae12e21a5c2050d0614f42c4918f0352114434182050a7a513ca2b83fd288e06b42419069074a015c271836f00520e2c2b384d707920d2c2c186ef2156165a377c16d06de518c2cb8f7d1dca3bc45e58d111aea38746b2458389ae159c1c59447035a515ca27853d0d060ff4241906906960f2402b816d00522ed42c18ef1044a1bba5dac567288e06b4a2b853d0d0641a426b838b06960f2402b8029022a1bbea31945707fa06b407694470716) (ReplayFast.packedGroup 6 0x1b541d384ff04920d4c1a194e5185e01bc0ff910b068a091c8ac815b1da216f21a2c1ff185a30d41b5902720ba08342af89da849301bc0f080cf01c22e3413d827528763d5c2cc802104720924a778c351862020461d83fd02ba30ac20f81ff185a442c1b58f75137e1b24368948d0ac63da43ae89d713b20a741f384c3056e0ec41a2441f81c209d4a77815d09fd01be20f8c2b297a01ba20fc41f0e0e01ba20fc0e104ea00d4010827b019e01bc040900f2a1616e420f8c452a42311a807c0e104ea0084067806f01020ff4a728c2f287630d40448241186209ec0f08c3b213216b4622828d187230dc8078c3f01f611b417794a4a01f038413a943b048241bc807839105bd426661d80e104ea0084067806f010250ec61a808904f60784623847b05e22ef41fe94e5185e10a461f80fb29491c1e3838ed1819e3b52383cc45202616c661b87ed2a35080e23d8c4680df07840708b9100de454413b915904f630c484c8c3506860a2ca7f8c4701120bc461b8c2b1da241bc3838c3f185e543c07b81f722163dca037c203188a2e4402e81e1019e03842d685b30b62311c61d847b00de30ac0fe81f9185a30bc17b808701e61ad47b4911504ea50ec11c8c35053a0ab418693ff864230da88ac0db01aa09c4a7f835502c24324618406f840631142d68c470b6630ec23d8b9100de2e4406780e104ea0904618828b186e0c94768cb9118720a2c61b83970e0e30ba037cc3b188e16640f0834302a61b443ae83e907d601bc008801505ee3dca101cb91019e03841478291186230e461b8f5706a230ac1018ed1185d056e07082770b5a3114a0a8c3b04ea0d0c2cc81e1188210140ad8c2b02a61b44776875d0d420f9c1f4800908da01dc61f87ed17214266618828f0516311488a8c3692271b443ae83e88fd30d0ca1d8c3505e202240708275048230c4010827b0bea078406787e9010253bc1fe8c3b08f6529407d8c3f08522ef23f4cb9104061fa4622847b0b6630ea383c203188a2e4407981e101c2017438383431eae50ec13d8c31186a16cc2d68c3b188e11eca81869f29862512383c203188a2e4407980e10e0e30c41458c37222a311c17b9099187616cc13b9159186a4ddc0448c4308fa244a88ac0cf01c216b4831832522b253ca84cc1e105ee11ec48c891301123f5e0088c3507d616648ac4707840616546224203972203cc07080db01aa080c623870721320a3c6188c3904823d5c8ab93ff06a60d3c1a18599187618d42048fd7188607fc6168f4d0da23bb43ae86a1219201cc26a80090f920f9461f8473222942663838203188e2e4407981e101c2017484c83431e5630c401f942f04ea50ec03885b9047230d434d869f18760bbca818f7908f2310c0ff94b3185942665c880f303c24264618803f1f7a01c284cc203188e2e4407993ff187610247eb807918861a6c0ff86c71ec73d3461647078406311c5c880f303c2038c0708c37071a0a4475683431ec60e9c39090990e360ab475a8605186a16e41b58c3b0e0e30b47eb81ff18853ab65c88291071a0ba40798f57186200fc37782af186a3ab474f8c3b0b32178c8508c3c84072e440798203185a07fca96552fa876022461a552d8cf6310a9ffc0e10b7245427ebc0f303c2033c070840908f23a0c17482ef186e30d435bc2c50641080e17b81e11722021c1018c3b0b3611ec204868b0d6e0a3c1208c30840708140a5818904064ddc17b80e117221adc23b8c3d1fae0ee407080db22ca3d5c02c93ff1c551ade08d808703c2038435b4fd7986200fc1478fd7068609d25facef30ea2001c5fa552b85d20bdc61b8c47022212147f355298b323f4aa93c4891885404e08482fb202630e2a92c2fb22ae09eca7f8c30aa4704343cf4ebf8bc630d266bc41f19ae3afaa90c60b187d547e3068c36aa3b107c61f551b8c2a30faa8cc3fd2065545e0f8805f0692412c7b68f730dfa004c136504b801a003c82555158c06179a84dc5ad188a034c06780d10196426c5c8810b2a12533ea748c3ea13716e461d85ad188a03a401f8409051e01d434d8f79213642fc61b509b822230fc84d846d08e230ec2dc8c46a137044461f803f0b32533c84d8c3aa99f043461780e900ba02242dc8c4705e21fa43a88c2b03d2533aa89c23d05da0a041345511822230fc236846f299e30ea7decf371f79543e236846f18764ddc62154fb83e607a46158c2f02de53ec5c8550d802a005c7ba86cd04d11d6e3ac875b1dda3ccc7ba801304d1542e21085b312360feaa84c0650212039aa83c1a9033d54160f382e90ea1540e04482ef1ed954060b88c389fe30b9c1768c371fe230d279acf3500f153fe1408c3906a230ca864cfdf219153f630a8c449e733ce410b4bcb85c60b9417382eb186a30cc5e58c46a9f7538c61b80fd051600fc03a869b0ea653e4623848b1cbe30f2a7cc60f186d53de1578c34a9eb041c8958b9129c60a2c01f94e6a873091c120943929e70dbc16f5439848e0904a1c82daa9df090461894ef004253c620d8080a9df091c12780d3020e042c0848c3705b6106c1238c35055e310461f8c2f0ade00d41fd93770b66161c622828d134953b63078c3ea9d70e5c61c54e98c2a30daa73c0f700e953960bd8c38a9c70ffc62054e186a230e2a6fc47b07d1537603b8289051e30cca6dcf571861))))) (q (q (q (ReplayFast.packedGroup 6 0x417a7eed38d083e0b8c01882749f9b1f8c6154fbd85ea311c03784851fe10d163b58fbd186e0d147e1c41918890d16243860b06893ef6243906d29f93e0612385e69ec711c423d8477187e30ec61e80930fa51f260f887c91f7a01de124807700e51f260f8805f0492000c0048005007e053461886d11eb6455c3ae85990f9230ec2dc8c471da711c417b8f6c9da3018461a80890d361d4475bcc391bbf07c4a5f8c2a9a630a146984d23895211144e88eca9a3b123c03782fd22ca54224e8c5110aa9266617e8f808eaf09fc1438c311ec2311235ec1f50806092423d806305e2022480487510d7a3bb434d875d13321d5c2d08c3322ae3aa46188343007e01d4a928c2b29463f923abc08905e211ec03182490ead266603182490d7a1d74a9448fb85e20a7a3f3c5990fce30cc17d832506421fa61b794a68fcf16642d088fb188d0ec661b8c450c1a311a141c91907c5056e1d993cb02b630cc2dc85b3188e3114305826b8fda30fa0adc4f118564f2c2cc87ed187e09ac124815b188a16ac62382f52a2d056ea728c2f02b64f2c2cc84f1185607940f0426b8fda30fca728c2f09e230ac0f293cb0b3211c46238c9d188a056c0f0c3491a4609aa0adc283050e30c476b8c36817f3ccc6f14077881a3102037cc4100de30cc03b8c3f017e11bc621820118560d240fd8c2f03fe442c124856f0fd23fca05fc077187e09240ad80bf076230bc0378c3300c2078417990090dda1f9c6158201188615b410b87e9819e03841c5838d064a30da3f3c06f186601dc61f82490e0f0bcca8b40bf80ee30fc124806f1866021c05f8c2d03fa545c61546d98b5641b2214c59518610ec603b8c3f049201bc61981e103f207dc6158c2d2216021c1798fdc849303dc07d824882b716640ad8c3b07622e4420d815b1876038c81943b1876201bc20fc2f318650ec62cc815b187601bc61980e3188241b4622828913a2000c3f443a78112022c61a82b78bc630f20adc15b02ba30aa0adcc4100ee30fc236806f1866056c61794e503ee2e4461680f70fcd056e03b8c3f07fe11b40378c3300c2078407d856f02b61b447ad875d0ef21e2c1f183e9212612a428780110bde3db4173948082b701bc6198349295901de0ad8077084a2e420adc0771722033c806859700ee2e44a728c2f00de30cc15b8c3705ce03e40ad42b78852038c06780e1064241bc25e901b28a1056e03b8b91085201bc619841f1886056c1d38087001a30b40fe8c2b056e0d241d8441f883e0804615441f83fe30b40378c3306921b641d8c6cd0761056e23c815b18750ec60378c3300ee2e447b08c31047610a40708d1d04da09fc2cc8c39186e4954837924b0bc10e9e03b8b91297a30ac03b8b9129ca30bc037923518650ade0f08f7482b711f423a8c47083e30f203bc077188a01bc61981e101c20bcc0ad8c2b03fa08040fc8c2d188630bc04380f3056e30dc1d887070dce0e9a383c06f186601840f0914b0ea230f423e8479188e30ec20e841f877232721d8c38b20dd0ade0ad8c2b03f230bc0798201188601bc61981e1050a0e3415b83a7842e15ac62042b782b630ac0fc8c2f01e607f461680870402310c0378c3305e601840f086e90dce3da43a8841f056e311a0adc06f18660d240f0815300de30cc1a481e101c603843678eed1e66056c1408285186230dc61c907f1da60b146178c3501e6022411f8de31d6e16641a2cecd188d056e0378c330692078407092511a3a3cbc07a8c31186a30dc162907e80ef01bc6198289068a03cc61781f903ee30ac616834902b641e43678eed000e3ccc35080770b3209aa1a2c3b100de30cc14481e1068a30ec2cf840905e650da1a2c707187a022c0378c3305120d1462183b103c226647e180711862001c76285991de647ec17683a69333022c0378999186527460378c3305120d14621841100f2266634f911e8e0f105c38347e980de30cc03081e11ea6021c61681fd0e011c1e07180cf0b790ec60378c330512038c06780bd068a310c23a8c3d07620ff42dec45709710ec620f8c47017a0ec434d8078868b01bc61981e10689107e05e80c700de30cc0f0847d1886080438043b19ef202f40378c3303c20adc62183458402494461542b7817a031c0378c3303c211d461e870103fa30b42f18c35047e52ca157c0f901ea092661794e51721058607a8bc280ef01c403b80f7081230fc7628c3a82b707e40fb8f63185501be0ad806f17225384124406f82c2056c0fc8c2f01e607f4616806f019e0384038869b0d463de439082af04ea50ec11c8241186a30c46f8829d1f9a30da157d4e102b505860ad80e101b6035401f8c31048209dc13a865306aa0584864415b80de30ac0ad8c47068a0abc3f482b6855f30ac03781e101c22e4415b80f31882054c77686a100f201c42088407007e311461d91f11861056e037815b068a0abc102817e855f09041238c3500de033c61781f7185a30e41b58ddf186a30c461b82db055e266215bcc2f03f6310c03782b702b619ec62342b7985e07dc616806f01c6038406d80d5171a09041238c31186a0dac10d821f124a27440dd86e50dc619c43a682b7133249d416d43a7986e44ec61a4345849253940378181069e0d4c1a294ef0776056ca858c47188a404ca8f4345a9ca06046158249068630bca5686c90d9e) (ReplayFast.packedGroup 6 0x7843e98c3b081202f405c80bb0b06310c802848300d230cc82f859f2a1a1d6c1f24583985645941578c37049230fc037806d03c21f4c61d8409017a02e43f1858307d201a42cf8c328fc710243ac875d1dda1a940a9857b06860014a6e41e1972203cc617950118560abc61b82fb18660a2417e8c470b3a02e40f0458380de03a41248c3f22ca0abc61b8999188e1f4c0738c3b08fe160c1d68c3c894f017474f84a7186a30c404482ef007e3d4a3afc5b31f0209da367c7531cbd160e2048f5888b307a48a543a78ad61d7a1afc14b02fd09b60888998817f30bc5c8826d017e30dc0358c3b08e630f405e80c700d230cc61c80cd08d20d246d78c311d0a226c7648459097509b68b2806f04da0bf480240bf80d202fa136cc2f172230dc13680bd018a11a470e8c33071a0d7c1a183a70ace3fcc10b8605000a1bac2dc85ad0d3e30ec5e8947c874f11a4037856523a20d3c61c435f871a2e4413680bd018e3ab47ab8c45186216b43778e9f29ed09b618180bf9c3a30ca003c06f0056009401981591856001c61d87e3185a02fc234847b08f211cc2368c47188630f461f852708863b046128c2f09560c0c17e8c33186e1fb470e8b90817f1f8c616815918563f7408a8025005601bc1af8c43017e09b462383a70922039c2c18c3f225640446178155186d160e2c186cf185d160e0038c3b29c609b4623835f18863024a728b9102b230ac7ee805f017e160c1d381f1207d30261368c47181230cc1af8c43004a00ac3678c2f29ca502c5c88285186d1b3e05f826d188e0e9c1af8c430b0605646158fdd022a4ef2136c0bf06be310c0ac8c2b181230cc2c18fdd000e09b461d40bf981230cc0038c3b02b230ac7ee80bf1a4a311c136c5a12a2d02fe0728c091866001c61d81591856045405c8249055e30fc61b826d05fa0be40a68c47186a1b3c2d080be9a4b3024619815918563f7408a8301186a07c41a48ffa9813349417f8c3501123f7417d8c37055e056461581f1181134961af8c430fc630b4096812b02b230ac7ee81150062160c6928c4727de0e9c13e834303e23dca692cd25000e30ec0ac8c2b022a00c46988b910806403c2cc83e90eb23bb413a834302a134c60188275202653e2692c35f1886160c0ac8c2b004a00ac61f8eef185e07941af8c430fc630b40ac8c2b1fba045479d808b187a1b362938ebc8b070094015806f01d209240738483187d0d7e3668c33006234942c182af186e0bec1af859904ed160e2c18007187604540ac8c2b1a4a3f94368875d1eb61b3461981f30fc630b4095805f1fba00c47b99503002230d41f582ff0b32441413e4583800e30ec08a8159185634947f286d10eba3d6c3668c3303e6017c7ee85831ee6540c7eb45838fc630b409682af186e0bec2c1859906bd34963668c3306860564003854b0fc630b409680311a4a09e2366c15918560d246988c37000e30ec7e18c470b421b340ac8c2b03e63f7408a835f20963dca366c1591856045417c8c3506921b347f24fc39a6230dc0ac8c2b03e63f7408a82fd204e3f0a698c159185607cc7ee8115055e34c46238fc3874e3cea698c2af02b230ac0f9800718763f74400c5a129aa2002604c1151e752006857943507d51f8e0ac818927f2001ca0d43b19faa30f21afc007187605646158115004a00ac03780e90492039c61f848308fe310c3f18c3c82b7120461f4007800e0564615835f02b6001c1a180310b7216cc7c683b08b7750ec2f3426d82b230ac015806f0b75056e019815b07f609b420b8c3e8b7704447f3835f869230ca136c159185607c4019815b02b20d7c5c8824907f60ff461581151eea09b477684710d42311c7f8807918660a249bc8c4486bf00cc0ad841b07f509b6019815b07f60ff40ac8c2b1fba04547ba8f3b1dda000c604415b82b230ac7ee811508d212342438481188630f461f81f30116092479d400782b230ac7ee8115000e11a424684870902310c61e8c3f03e6022c1248f72800f007c7e18007187e056c9418b9082b7056c61b82af00663f0c1fd85991fba31048858eed0d42200461985b3188a10445dc415b800e30fc012802b00de04444cc8fed0bcd001e0198fc307f616647ee82490b76310c620815b172234c4885840d186e1b3c776835f1e661a846198073000e09b2698cc411fba442c3678eed1e66103435091151a6230ca2ddc24900663f0c1fd859909a205646158fdd022a07cc2378f73010e412c6168c33025616ea7e1c3fd22163bb4350841b17223f0c619835f186e44561578bb92133479c6224ff188e23fc4623435f806201bc1af82fb21313f0e20d8b9122163bb435086cf1e660ff47ee8d311f8630dc05e835e9f870ff47ee911505123f0a88ad11500e934c61428d31222b001c133510b82b230ac08a815086bf0564615805f1fba0454019910b05fa0bec17c8c47186630d40f8808906be3db41248c3f22761074622859d222944ee1fd8599222b0544366c6cd1bc5442e0ac8c2b1fba04540198025005601bc07387d32a1203a40868c3f172230bc0f2814d1ee63bb404380030d4230b4039812b025a0ff420785af188942667b18c470b7209da83fc411188141e61448078a0bf01bc1438289186e54245c85027804a00ac03780e90492039c2428c3e8b7716ec31a500f806209da7f8c031271a)) (q (ReplayFast.packedGroup 6 0x311c248848b0762310c61e8f6b0116447a35ec26b17220bd42db8281186230e41628c351bbe1af43f58eee81b309ac5c894eb185e03cc23480e501be036402e806f0566401423f8fbd188e310c61e81e901163d9a2dbc26b1722092483d43b184d62e44159848b076230fa2d8cfe10cee02f462294a70b5a311c2d88757187d16c61358b9128ae310c35e8c35094e50ea18cc0e5064a0a3e1cc8c3882b7100ca73402f817a31140178fcb188e056c61985a11876166483680e5064900be0ad8c330b3202f4622802f20c60c8462380e50b4241b461d402f817a3114017828f083230ea147c02f07fa02f40ad8c3306320a3c61f8249055a09ac5c885a108da1f9c62385b1186a178c1628c3d18620a0401f947900e916c6621824904d62e4402e808905da08fc0fa8f44805f02f40ad8c3306320a3c61f82ad0b3209ac5c8802f187616842018c47080230c41628ecd0b07122c2f54401850208ec01f94e704aa1bdc351402f8b3201bc017848d2a5a123c623402f80d600bc073428f8b32311403782b3188e168461d84810fa61074017c02f07f5056e2cc82fb22ae45640ad8c3f20de53cc190415b8b32456461a806f051e311c17d91d502b630ec1358b910d7a1f9c621428f85f6418c3f48324817b09ac5c89165017a16642db828f186630548ab8583186200fc0ad8c3b0b361024623807509161a6c3678c3c82b70bec1358b911a62056a147c0bd22ca01bc2ce859f188e30ec0f0c2fd205d02f60f0826b172201a4619828900ce02f4179870083c345941358b91000e0784144828f186630c461c8f2b04820d4c1a790c883c31004623916504d62e4403785b118661c747f680e7186a07843dc8f4b0d3601e4135907f172116c62d8840122ca17140378fe707f22ef22d8d16504d62e4403785b11866305417d91571862160c5e58c3b0fa634c461f4bcb84d62e44204803f08d2400a2d8c401188e45941358b9100de0bd438e8fed01ce30d40f087b91e961a6c5e58c3b08f616c25e5d51904d601e45c8471d85ea45941358b9100de039423485830b6230ec3e995208b631024343458384d62e442c180bc880345941358b9100de09b417e8c3f01ce0924207848f091630ec61e8fd50eba1a942d885b7214200fc6189157080230ca2dbc26b17220a241478c3322ae30c22d8c06f22ca09b461f826b1722122c61e848f18763f543ae86a50922310c2078249080230cc2db807304d62e440038005007e30c4795824121920d0c1aa8fcc880309ac83c8b9084d716c42cc8d1d04d6100461b426b84d62f2ca7e45b19796311466b871d18762f2c6228df11866167c2d884018e3a30ec69e8c47179631148b294e5185e0194037826d05fa3b041928c3f01ce30f41c5824908da100424883ad18860f940f4856d28ba1d626f8cd3d188e2f2c622916500ca01bc181939d1a3a039c2428c3f287218549ff4d1d9796311466bc1090216533a38ecbcb188a34f46238d1d186e1c74085951a8e3b34f46238d1d186e123c5e58c4522ca5394617806500de039c1718303060230cc61a8287047e335c2cc82690dfa1c746f88c310c2a54748064cd79a7a311c68e8c371796311466b951a9237020448d94b099af042c66b4d3d9a7a09aa7a4cc3718621ade17c86b69e5f0c8415688fa9ddf549c61e4d3d9a7a2f2e7978c47179630ec21083b319392f2e8468c37179652f46158eef187e5394617824918823ab623681e507fe3ab400894a49e5f423461b8eef29d93ab61ff8eac9ddf013476d4ec189160bf4a844ead83ca0a0a742cc3b18660b9c031824908d2183c623848b092230f4621808b075a538c7a481e9185e53945c88e5f0eba1a9403c4e7d860a311c2458c3d0922310ca7183ad0116018c12484690482091c6188c3505ca53ec7a44d319a62123c623875f1a7b182c6224d318f9201bc8ea4d2580de123469282fb0f924752692cc41081a123461b84f126ee30ac88a869b0d8e09e41a181f102a530560378fe70f933aa40888c3f094f30e41a183510f9230aa13ec0d122a230c43518721094e30ac1a8817104fa079c61744a78d3603448a88c310d461c8436381f11a7a09f607480d1094e09f474f950f186a44ac6f88c2e981300fc074947d00ea30bc145810d186d2f4614282af20552e361d98615188a183c9bc8c468e0330ac0f887008fc7101c61d848120d91d5e23f85e4856f00fc17582af1cfa01d4619869b00d23de403782eb217e39f461a8edd18650ace159810b17221f8c61b8c45090a0adc619828505ce0abc3ab85990b2a30c411d82691e961a6c5e14757856612147fc42b781a216b430242b39882311461c87e3186e1d5c3f68b91056e30bc15784850926302403c86a30e420acc60a848500de1c6e8b280e6856717d45c68301186a1c6c15991728eaf1214037899918660a143ab8b90856f121403794e5021e2e4415b82851866266618185ad23a90ade620810f055e121415b8d25186a1a6c7bc8bd118660c0c4cc4d25a9ca2e4424280791813101c36c8c3a97a33d2c7978171069230aa15bd4e5172201bc80c806b005230ec03c8ff71cbe0ada4ccc06f00d216b476e9151186a42fc618489b87664de23f1cc45090a044417e84230eb630e41cc906e8eb712e429f84bc8b0703cca808c2e817b30ac8b282af186e092461f806f00da) (q (ReplayFast.packedGroup 6 0x97a147ca091602113c12fc25f0ea1099601780bd021a30bc0888c3f04fa30ec620856f09e234ac62180d901d209ac5c8805d0b320d1461e845904c209944e5427d81b21d4c01780bd021a044461f80e904d62e44201846d2126397c6238c3d0bc630d41768e83297e061a134c0d90ea600bc05e8111187e03441358b910f9216648f484ed187654447e940d9988200bc1358b91017a036461987c90ca21a6c0888c3f019a032c003840d181230c4795824106aa432206cc69b04d62e4406c8289050209262148c4481b300bc05e8111187e03a41358b912082310205ecc41186e02f461982e704d62e44142802f01d203642068411187e311412487e30dda166437f40d981b230ec1358b91186e02f46198bd10dd609245c68c3e8493036461d84f11886310461b802f01d2043c61781e9074d036661b80bd18660b9c1358b91050a036434d87531e960ec412482a304d2005c1f3424984d600bca80811281b309ac5c88c37017a30cc142802f01d2532403c40bd805e03440af80bd187613b427a91e8817b057c61b802f01d203441358b91017a1a6c5e194da817b057c61b802f01d203441358b910ea630e4a638f571cbe30c461e828b178609f42cc83e908f6311c84d8ebe805f02f461f80d918762e3401740bd851e036461d806b005e02f461982e704d62e4414282af00de1204124916501ce0c0461a82b305fe15e2159c0d9056630ea124c0d918760acc1248c3d01160bd406c8c3b05ff166476242f5851e00bc05e8c3305ce09ac5c88285055e01745fa42b383e207d4a684249988e0a3c06c8c3b005e02f461982e704d62e4414282af04921dac1fe841d188a1c0435984f10d6d09262cc8c4701b230ec147802f055e02f461982e72a2e0922147c02f017a30cc17382af04d62e441428701018a036461d826b172200bc05e8c33055e13c46208c4308de11f461f8c47056610445e886eb187205c41d38c2e81b30364062828e81b302f461980d9187e0a8c01782e704d62e4414282af29861a1a15bc47f0b6d0a8e2d0859f0566311a147c02f017a30cc17382af051e311c23d8800851f036461f802f017a30cc173826b17220a1415782b30b3e10243f78c3d0bc630d479a87b881b30f7c01780bd18660b9c1358b91050a0abc03794d31d0a100c2368c4701b230d4048830101ce019c61581f10ff2017481f40d9817a30cc044846d04d62e44201802f05ce0a14157805d1d6e40fa05ec02f017a0c0c62394ed017a00bc06c8303188e18342118c4481b302f41818c47005e535c05e82ff0606036461d85b30ed617b206cc0bd0606311c072802f04d62e4406c859518620ec415b40d984d62e441458428817b01a401782af04d62e4402e806f017a30fc7af8c3d01160a3c61d80d908e60eb4148828b056630c461c8c4722a23d5c1a882eb0b3230ac0f8868e851f02f461f806900de120438d40d9817a30fc034806f01b2310c241871a81b309ac5c894c308e6022c05e8c3f00d200bc157826b172203641598c4705d607d43458fd10b3200fc8a88c3081b300bc1358b9100de45940738485188e166c17581f50fdd02f60178305017a53a462240bd805e02f42d694c0817b02f461d802f060a01bca7c82771cfa475205ec75f0b6601bc24791d4805f09ac5c88c37017a311406c828f187e00bc61982fb0b6634c2017c28f187e30dc06c806b00de0c64017847108d6311c61e82fd0126039a124cc2b09e254b2017cc37005e0bd461a82ed051e30fc124826b1722017475b80891eda1bf46f186bb0e1e08fc1c182a286330bd461a823f05da09ac5c8828f187e092461b80d900ba0394234848d091e310c62381f501121aec3878f2e85eb09ac5c882f505023d2217ac28f187e092461b80d900d600bc03783e51fda0c64234848d090e123c6188c43187a311c11d808b05ea07d477943e598720a3c61f8249186e0364035802f017a31141358b9100ba01bc61a808905da1ee437e8f330b620f940738469091a1aec35bc1f518850f9604983e5107916c661a8089049209ac5c8805d05fa311c6ef8ed287cb16ac2f643198d6e30da147cc3700de02f462280d909020c64619828f00d63fb461a823f083a12f43ad82b3188e00bc18f82ad07ca1bec7b488fa87cb0c7c1358b912a26378c618834305a230e493b836886330bec2d991d4851f02f462280d90902107414740d9817a311406c831907ca108c147c75b051d0f962d880bd188a0c6406c83e5187a16de21185bc87cb30ec05e83190566311c23d802f075a0ec41f287551ed20c9418f82f9055a30d411f88fa876309aca62431981b230ec017806f187e0c6461e83b1186a02447f68fe71866019c615826b172207c417987ea876330ec017826b172230fc18c8c3d0b6e0ec461945b785360c6406c80bd188a01bc4cc85ec8b633e5461943b185da3adc3f54319987630fc236826b1722100c12480d9005e017418c83b1186a30e46ef94cb2a050ec603792091fd90c6606c806f01263f9c6198c3b005e0c6462382fd01ce019c6158ebf08da09ac5c8824900ba30e46ef83492a061bf46f1431988da09ac5c88403049200bc02e82f50b6e0a046188c39072e30bc0f386b7186a3b44a818f6b1f9e0f9206ccc3b01ca0c641928fe108d200bc05e826b172216c461994eb185e03cc06c8c3f0d7a) (ReplayFast.packedGroup 6 0x2ede1588bb697234d441fd45bd88fe16f25c6c62f1c89299e29e89998cfe161247dc20d120123be2fb917290fb18e47d548518c9649642e0883d8b2e0c0c7ab42c38e2a0b0a400c5f51e611fe62f792fc8fdf063c99347eba266196a3f4c5f1282d1f9e2f8868c8fc7463c2628f3c8fa714f47cb42bb8be20aea37dc13709bd1a263198333033e4fda197c1370369094e2c787ed02fd04ce24284bc80c309fc11d80610572010c04286fb20d21aa43798689202e341c129832f0bde04cc77347c98ca213f23e0c29b1fda44f42be8db28f7f4fac21f80e70f73158c9e347b18c9a513c31a475f824e0cda3adc5eb0bca1d5e1808604894f129c6248c4a8dff42ac69d433f865a0cfa37ec3131c811b3e31c90e0817f1b3c05f86fd0bbe1bde1bc8a2c817f1b3c37f8505148e02fc2f783cd149d02fe37f86cf0a0a291c31b86f70b8a02fc2ed8a5c8eab190c38ec6371f151c3e25093688e13448c3d6856f25b11bfe2b393a90bb6297c2b393a90b8a1c3c37f46f78d9e1bdc38485050ace4ea438785c50bb61bfe28286ff14cd1c3e2f783cd14ad1bfe2fb86390dfd1c2637e83130e111bfe3d691730fe21bfa384c5df13391c0626690f48dff15a490846fda052177c51d46f79342511c18a8309147e40a44d086cf0b8a297c37b8a5d14261bf45128a5d0c82196c3e68ea70bee3cc4974854b2242296237eca5f0c82196c3e6872f1d4e1f543d1826306560d340f885f714be190442885a70bf6529237bc6cf0bb6291a367c56707fa140c28493a9205228fca2385030ace14241fe93a9094a171437b86cf0bb2297237bc3650bb2268451285c514ba192413185f70c3a1efc38187b1052e101c2d346cfa05228fc32285f70c3a1eec753867d06fa152c9fe8a248d970cb433b933a8d7b462486f46bb8d662d6235bc50921bd1ace1b290248d173b8c1b4468786c63c8a2f6c46d212916de0f282108b630f649ef45838b5a50ba2bcc19f034a07fc29544a7812a312468c82b91a4d116608080b2885301647d9441f92b20df44ba43e788f215ac1f1947b0a150f9607c838d06d61c221d8ce091eee51f211fc23f0d960a721d3c55d0b0e120427f435fa8ca1d0a1a9d0f31e410d4608f81a0809f013c94d4349823e07dc0d04345820202be02780ae8633153443e42ff8bd60b7c24591ee85eb00d4155830118350bb617682f517ae0a046d142f5851609fc5ea42ed9b3a2f4c1428d9a85cf17bca0b42c18ba646147d1829485670dcc0ec42af8cea19dca3542a3869e09c49d790c8851f024c0348303255d09f60498489228509ae1358e910c1a394a135c60b0c1e3972134d39d0bcd099e341837121ed0996034826484bf4f7c1b44249826e480c26f42478be64ab2101c5f3012e0b020a8c72725c1053609e890681b310f42f540c7820a02b205fc5f70f8102f63fe93d080ef19cc9e2406f81f641aa017c0531c55004e2c18604801f040c1649140801b117c8aa4007800e107c00380c7005e032c1358b9100de0ba4a958c37187e129c0074007817a00bc074826b1722001c00680bf225601dc3808c32801b004c61b826b17220a140068c32817f09ac05e835f185500360098c37000e09ac5c8800d2999004e00380131876031405e8c2b005e03a406980d1019609ac5c8806f02223d8c61f8c4700ee30cc928905f188a16ac7664077802630ec1358b9108de11c46218c470b723492009c0bd185600bc135846d08f611e461f912b188e02fc621400d848200bc068826b172209dc0068c37052231148f885ad040630ea006c02f01a201bc0888f63187e311c23685b91875001e05e8c2b005e03a41358b9103e2001c619834901b1001e0068c37000e003e1358b911e5630c401f802f017a30ac0888c3f03e203a402e943b186a540c34f8076801b001c1358b91001a0a2c142814d18620904619400d805e03a41358b9100ba02f461581f1001a3db437e8f5b001e30cc1a4824700260542007c00704d62e44007803f18620904017807581a209d2007c0bd185607c41358b9100ba00bc0748f53001b001c05e8c2b005e03440448003001e30d40068c310486053403a869b1e96091c7ab8c32848f0d24133414d805e03441358b91050a09d46194075805e03a413580711721003600380bd185609ac5c8828b001a30cc1a48828801b54bc003c0bd185607c401780e9019a09ac5c8800706860924619827d0112022c0068c35187a091c4788c3100ea30fc088814d186d01d60038089186a091c0458c3d005e03344788c31001a000c1a180bd185609ac249825f186e044c03a869b0d8e054203ac26b17220a2c01780e901a601d4a7a8268829b053479b8bc284fb0d0c05e8c2b03e200bc074826b172201743a88f6d0dce3d6c13e80bd185607c4017826b1722001c0378c3f225604446178c371e9a0e346169507189909f605e8c2b03e209ac5c8805d005e03a43a8869b01a6033406580070926097c61b811318720d3c1a98265186200fc14594f51fa209a661d840f2131099612090c884bf09ac2538b9084930d0c05e8c2b03e200bc074826b172203669288daf0512092205ec15f017a00bc1358b9101b230cc3e4865104d1036601780bd021a30bc13e8c3b09e2310c0f48111187e11bc620856f04d62e442068d2b01b203a402e8265051e0fd44f88ae311de)))) (q (q (ReplayFast.packedGroup 6 0x65412f854b0d6e2ff490987ad0fe20df42818379159a2c7c0af86b9167a17dc6194bfda4261a347868b8515762ceca0889928d6f2ff41bc92130d1a1a267868db686bf19dc26685e90a5a152c0ca86370c7e0d7c3d686b70cee13342f4852d0a96065431b825f06de1a246a887ad0fe248e41af85052606346c0af86b90bee2d5a6a8c6890cee13342f4852d0e860dbc0ca94050cea354453d88a5258a2afc88c9337076a015c27893a51b463c941b04d519aa204c488c4d518d1219dc26685e90a5a1d0c1b78db322320ed402b8d51065a06547734d51899a50141c193df14d51ade87691a086bf0dbc3448a93161e0cb41b9897b0cee17a40ca867506be323c5aa435f961e1d0c1da86b707a20d7a35bc38315ad1a261b786b71be21adc33b84cd0bd214b42b1854b0e860dbc1b9819506f218dc266940510c2250410687ad235a0df43d3850514d23ab45409337027e051c1dc8689006e3c947b246b7832a505c1bc86b70ba6276a35bc36f032a4ae4a0b863704be1eb43e783790c7e1adc9598d511c9a4edc1fa8eb69c9b133488c81311dce0ca431a4d51899a13f46a883d102be346a6a8c379162e4cdca4c45e986de0dcc0ca84cd0b1a35442a584511c9a18dc3d687a70bd20de475692b9282e13f488c93b707ea3adc28285c716713ade2e38b2e9d5b37c44a092d10a0a446454045e9832a39341b783731aa2114475685e91be2451c2829119151d3ab64bd91470a0a44644bb45e986de06541b98d5108a239340c4854b0a4e3ab431b87ad0fe248e431f9119259a17d42828b0b0bd2430a756cb0f065a323c88c8b549c9b0dcc6a884510312097c1b78195223239325fecb3b162625c4544820d17f93936909868d0fca3c343718e4d16762c4c4b88a8922ba2cc2726c3791b6f52dc77d8a969aa30dcc2c68d19899a13ea20fc0ed0139097e1b9825f0c9a13349f18557083d097e33a867706e6097c726819506de34646db8a7b12822a045428d51041a1d241c78313135936de1b78373032a097c68c8db706e619d433b8e4d06de2c2c742c37d0d662b1272ec5f70ff136de33a8d191b6e18ec6f4c7e50f024a726dbc9650d660df44a94d198cea19dc7268d191b6e37761bc89429b6f0de45468a93151e36c44708a8a9b6335443d386390936140c86c85770362471a68cce4d1a3136be4b9850312f534663598d191b570de41c189549ab325dc4adc37d12b534661968c8f06f24d9a12fc67504be3b8a5fec63b23592fa65f48db10c1a372a5f4c6150c1636da12fc37304be10d433b84390c9a133427c856328621634a4d8dae89f3133427c4b9f826e45aa4bac6390c7626d212fc4350c9a19d499c8d191dc5065633a8b9f0d662ff42ab8373032a17bc1b78be912ea097c6968379169614145a74d2d96421414592497584be34b44ba8b4b06f22c82696cb4f06f22c924bacc9f255625d25f4c373173e2ff42b18be89a331334a18858d20da13f24bac96912ea251c4c5832d1a312fa62668be92861346631f8379232e2c8409b8968993f2a341bc8a7e97fb2e7c266867706e643542c691ce8fb734b46788c9f0fb636c25f4d49b23a12f9e86f94b697b33c3c1974b9f8bde0dcc1b78b9f17b20df42668b09086a10f487a94310eb6158ca4d928c97b30e0c5cf44f989f214aa5e4c4190b2d2e7e1b783730bde1bcc26690f5086a13342b1843d28621794780875b29364e0c2cb46f395a20de4561441f8b1a13ea1afc4cd2202368c99b835f18121daa179c64d204a476c27e425f96520de45a841958bde133433b94050a220dcc33a83d107b60f241eb9101027e368c1af8027047209649f484f920e24f7c12f82a70bce226c72e84f302d205ac792836f06e6107c0ca82f31bd9065612a82ad032a480416a86f30d4e3de414f8be68de71bcc5ec8bc91a322e7a379c2810f86320a179cde91bba2fa46ac840706d62c5212ac2f305de37f20cac255000a00fc5ec8bc917fa079c1b5819484ab407412a8dab17fa1bcc079869d00e139769f482a70bce226c27e87c90c6239726d1c4cd280a44046d18d9b1cfb1ff491044f9899a43542c684f89cbb1654153824d285e179a12fc4cd0cee0f241ed86751b460dcc1af8e4d07a250141b791db09f236cc12f4e538c6213f2726c3d1099a19348808ee3204a0f241af816d0bb213e49e584fc9c8b4aa44b24df1950a378e1bc8a929bbf51440cf4dd9a7c6155c9ba858a9b671ff490e4daf8b5e13f26d1d3e30aae4a1a6cec5790a61366e09f8147006d2f2e0f18bca9a7b17c498f4d318a7a1f8a695c53f24b91ae632886b89a4f078c84e4d2581f63ab221cc43921513476044940c9a3303b4a214bb981ea2ee266bc371245130b62a08c2c989b0a148a44c4b88e648ca099c11102651f4e34187d29893024c7604c4782224192622c0eb28a9310e01d8dd898831944a13445b88fe116a61fc1ab1c9930f60348edc98770d8ca0f4c398a6e435a1a2c1cb06890d260de8348986f0214a2441a783fa069a61ac10528e530ce91c939a986313349f54129866a04a2617c63b21751c9e31c8726985b19d49f24c2b8be24ca2357c2e50d5d305629f934698130ccc8634bf58bca17ac2478fc897db40d42f24be58202429a5ebc6370c762ada5eac417208d2f4e0808bec97a3015478d4bcb81da2f925e1c2fb2289) (ReplayFast.packedGroup 6 0x3d40ca8373055e068c04c803902be344c02f865506860dbc0f893cd02a608cc82a8f5b225a364c27f942109020d841c28c3d1b1235bc23a9502807306541b982af034602646bc856706de0ba46c08039279a08cc82a817702e205ec8968d9309fe345466d8d13179e0e143e5805f01ea36247ad808b032311d47b6403985d20dbc33a82ad03221a2c1478bcf02e605ec76d81791a26355401c804703e2319c24f908e851f0ab407a86ef050a357c6b382cb1eae0c0c2f3419185d206446aa817702e205ec66d8d13179e30640ebcf3728d906460f383e4813319dc33a80990b1206440eb81711c7e19d433b80990b12075c0b8816f02d206241b7906f05a20b5415682fb22b64e1a0ebc1910cea19dc04c8c81225a355c2b3819506de0ab427f8385051e0b1c16a82d1064a0b8c36587ed0312345414e871f047a52bc8188d4718a62efc07581d6851f395c727828f1a5d1c3621685ea853b38dc694828f83de1c320c8c6770cea02642c48567032a0dcc15681911bea0b3c16b81ed051e1b2c38f829d1c6e1c34694471f9bf6347c386c51308ea2eb4818429d847a0a74385869f1eb605848188bbf02f634ca365ce331bee350411e94af20610a3e0b8816f1cd60ba40f68c0f00ba03d473a80870a2611d406441918cea19dc04c8c810b12355c0c4819506e60dbc0c880ef051e4ff4365870d1a6605a473a915b0a2636ac4b6470d85d22f0423a8e748d970a3c0ca8ebd1cd50e1633a870c851f03bc17481ed060a19d433b8099190244b42c48d570ace06540b8817b09fe1204147838503ae1b2c386cf5f07723b2c69582a50bce180c83a46cba7aa350460f8dcd1c410e166a38c271d2a389a147c305187a0b6c12094150bcd075e043851308ea03245e0805d177d06461748cc7195605dc0b8817b000e314c5d2903101ea3bb45e086a108ea11f40eb8cb919960a3c645409981320644655823f0afa06441b986750d960e121f2c0f9062e1c7c10b4385830a061c0ac94aa832302642be8373032230d463b41918ace15f404c8191070a0ab40f180f307ca1c3462990310d923d6c7b486eb042e0e3465082c705a2325463e823d05390f960b68007059e0b5c16a8cef19d233cc14583e4870b01b41b9836f026205fc0af87c103560e1437486d51b5640823e0cc770e1b0dcc61a438583c606ac84f4191813215f42b381910f821c34776903107091f062b3857d0132064408c86eb0dd23d6c36a90310f8206ac5ef8173174a0b3c82e8bfe97bf0dcc33a8bbf0d96314a386c5670afa02640c8870d070b1f040f181ab042203e41c2817318a60b5469747c197be05cc68b470d8e1a04c404c857d0ace0dcc33a814b03d605fc3e086cb03120ab463b849f042203e465082c7053a32523e0c1eb026206242b387c118ee127c10880f919420b1c1688c95047a31f23e0c131029605fc1b986750d97339c60a902c832306448188f5b0dd61b2c0c881eb186605e467187c101f20842619c373186a2e923e0c18906e630d424f46cb870a05e400382d519e50e165d282d5180d02662be823f0ace06541b9836f0cee19d415686cb013206b40f18bcb211e1bac020803b1eb640c40c8c19102da05e45df419199a605cc5d84099812a15f42ae855f010e06246d394290d6607b4619849f19c6046402087c102e613c45ef8dc100ba03ac04c86a70d521b4c75e81911b8a11cc1c286b48f8302542be8189093e124c68b817f20621b5c032810b1ec21b241b591711b3e1aa46d680e7202e1f02619c16d02f2345c5ef90310d923bb435486a11865369e1b4815f1a2e40c43648eed0d521a84129817917be30ce3e18c45088a0ff45fecf0329511b2e3658373055a05646de81ad03c6423c01c8041029233e211fc37306de19dc33a82ad098a463c698813f08a215f461a823f00ce057c8ed816b09e645949be8d9b17a23c946c08dbd195606b49c3423f8cea34c42be918f08a2159c11f81791b02159c8c786751a6215f411f8179186a32ac33a918f02f234c42be85670d9734cc8188f5b0dd62f2c6de423f986a131433b8675030a2ff411f86ca869f03ac828423f898a01ac27783b30c6a061409f834f1b363c948a9823e869f00b40488337069e08fe6198c53192a08fc6454c3383da30cc5df8d170076525a619d0311eb61bac5e58dad047e369a5fec185186a114426286770cea344c6aa8c6703ca03b45fe84ef076601ac8b2813f1b362f44a304bfd898a1b2e179933706d106d60da86df0db63c343c692ee8d6f1314763463d8ba246821afd2032301097e909868d1e1a451c5fe41958cea19dc0ca837327c616342ab84cd1d8e16120cac36f04be06541af863d0caa1adc9b286cb186646d46d1c3d1293135461be837914d130ce1b7819504be0d7c32a86b726ca30cc9b14d1b870629aa619c4cd0cee30cc9628abe8d970dbc0ca825f06be195435b93650d960d7c32a85e88d9719dc2668c33258a2b2235bc35f0caa097c1b7819526ca346c8a345e9950a0e0c53a435f8cee13342f4852d0e86097c1b7819506be1adc6a88db31b460df453c86cb159939364b88db786ee258a6d1d119099a19dc02b83b5280a4f7a6a8cb13152e30ce31d868d1e1a4a0488c46b78cee1334296825f06de0dcc0ca92130d1a3c3435b8bfd9b6e2c4a35bc36f04be4ecc1b78373099a)) (q (ReplayFast.packedGroup 6 0x18fc2e643bb86de19d433b8039070a0eec54b468b87664cda1ddc3bb0ba20f4454543bb85ce0f5c5464385898a1934a14903905e6476c20c83b309f617649e5418b82e2162201cc36f0072062c1c284ff02be4db21c2c36f0072062c33a86770b0a355c896819511aa0abc0dac38517e900e60ca818b0cee19d42c48585225a355c15780390c9a50a481c817109fe0646a10841d07760e1464e85e480730dbc1b981950072062c0c886770cea162410281b50d161b645898a97296e3c8436f8f0d28211b662838b0715160bee0c7813717b106d60ca818b0cee19d42c48d570b0a34ac25681b522ca1e7c17d84f7077a1b5e30185e485f719d433b8585095a065475e875a851f4fa48df41b58cea19dc2c284ad09fe0fd4765875a832319dc33a858912f22c34548832d03222d7c2838b431a561b5a0c8c137161a193481c8171282213ec39584c105f5062e1b78039051e19d435981b5032a0dcc0c8818b16be25e45a98a910a0e0cb45a184af0daf2d342f78c8e831706442a5837306de062c31584c312ee063c36b8519085a0dbc33a828f0d662d640c8854b05de0db439f87f707ca48e236bc36f151e19d414786b316b206442a586d68317064433a828f0d66152c1b9836f03162d645478977031e145c36bc7970f2a1cfc3fa90bd24721b2e14d93d28317064433a828f0d66484c12f815f0caa062c0da468b92fe141c4b9418b8abe152c01c837306de062c345850712fe239c0c787ef0a2e17bc3ca8b510fea12ac8e592110c062d92345c37306de23344b98b49031e1fbc28b85ef0f2a2cfc3fa84ab28ce472a0c5c1950aba157c25782cb22ca062c75541918cea0a3c359836f0072157c12f815f0caa06d42ae8195162622a45858507160e12bc0c88eaa851f06542a5837306de0a3c4b28abf161a2c2c16b864709861c8c753878d0a2a19f4304c42d07cb17d42f2428f9b560a3c1c0c38315a90a3e0c7936d0706130c5358517026e43ec3c841b586de0a3c0ca8373036a259453d8b0d16160b5c1adc13709864cf217dc78109b906d61b78373032a19dc33a858f040a152c0da8daa85df10b414d85ea836b4db41c18a6b15aa04dc0da42d7957e236c53d42d58cae0da20dac18f03690a3e33b86750b1e157c2ae823304be4594073828f01ce0a942f5843b0bce0c0c7b283d927490a3e0af8655032a0646165818b854a17aa06bc3031ec900e61b9836f0cee19d415780390b0a163c2ae823303161acc12f81910e360a3c5898a7b01ae391458540d781ae057c8d7918f266e05dc1d994b4851f0dbc1b98195055e00e433a86770b0a163c2ae823303161acc12f81910e36152c1478273120617d48e542cb9d960ef427e42738d762a5c5af94b706bd097e0af865500d201ac27e86331ec906461bc819080fb4fec27e402380fa008c1f7808080fb057c12f807d279609cc1ab428f82be195411991af231e488499b81770766097c38d41918316057c33a86b30caa19dc01c858f046616142ae82af032204c40bb9373003a46bc99b83b304be039c1ad886525e2231a12fc0d7296900760bb937302ee0dcc9c4938d187a0524a558d3b003a2f0c16d41918316057c33a86b3032a19dc01c858f0b0a152c1b982af03460ab48c78191051e17d412f8d431b1640c4869837f0d9232fc7b482cf05ae38d41658df8851f0a3c4818a89053b04dc598428f920625c212fc373055a097c16382d505a230dc1478471053a04641778d2918a603c40d788051e8d0bbe81890d30d92325463e8f6906fe0b2e11e8fa6853b344c633838106fe045c0788f3a851f352c66590d31b2d097e1b7825f1af234bc36b81af19420b3c2f3425f8c1e184c30a8d971a9646849d986d7026e2a220c8c15f19b6334c681808703d640c47ad8eed02be334c02f8191176205ec67c41918d4203dc7f48ed319fe342c035889b1a124594207940b177233ca0c5c6770cea00e42c782330b0a15742a5819506e60abc0d1836f032250a481c817702e205ec8c7818b06f2097c66d8bb119a6340c04381ed00ba03dc8188f5b1dda3b4c7f48d0b0db233fa12fc37d031b29a44a981371589062e0c5838312aa29ac56a8ad3026e0d7a0c5c1a31616259445288a914f62c3409b80e719b62ec46698d0321c60b8c0c6818b222d064633a86770b1e08142c2854b04be0a3c4b28abf14f62c4c195864303210a3e1be8a69159a18fc4818fb10c124a4a12fc37907062b6c4aa8a6b0c7e0cb40c8d197026204dc8c7936c813336ac8004039832a0dcc15781a30132360401c82c7032a0dcc15781a3013235bc16882ad04be0d0c0af81911a26357c11e8d5503ca054c17786c91ed20a7a12fc19506e60abc0d1809900720b5463382d11abe010c08885670cee19d415681910b1235542ae81e7211e03b424f816d02f2501c03482fb17c5064604c819506e60abc0d18039058e35bc17782d5186e319c088836f20aa05dc0b8817b225a364c66d8d1309fe34545e7946d00be0e140758f5b0322362211fc149030500e60ca8373055e068c04c803902be344c33a86b3068635e411f856706de19dc1568d8105d20a3c14e8bcf01ea1bbc6af904518ce07c40a986c90d521f0c2f7825e853b05ec0bc8d5519b603e408b8ff2851f06541b982af034602641478bcf02f64f32147c19506e60abc0d180991af2) (q (ReplayFast.packedGroup 6 0xd4c1bf850512d61a2c597864113ae173c1898f908d17111c0e78353003a18441bf8505116222d438f93b686ff0dcc930896b041a0dfa308c44706a6073c1b792a31615112e1d993ca888f0d4c0e7836f088e112c3089219157d18460e7835306de111c2258611162219043e091968c2319dc1b784471152229428bc4c51812440499b83b31b35112e28483d1160d111e1b98353039e19dc223844b0a120f444b3444b900e202c880814721be1f3c392833d06520cac4a986551fbe2222223c353039e0834223837f86fe0e3c7d887490c4a483a1bfd21b0c22083490d865f0fae1eac1bf44478a12112c284801d1cfa111a225c3d11159111e33b9101088e368a1a9c1cf003a06541b7867711a20d4c5428a7b1506112c540910110ca2184223837d14d1112e106850521ba446a1a9c8d1003a06541b981cf0cee0ab41a9868b156a2abc261818f0cae18dc26e877b0f061e043c686e50fca42c428b81b9085a112c2a58095154e119c3d78867034a336c894850722ce10945d4486789a2056476347afa952134408e8ec68d1700741a9836f152619dc880887b106e0ddc2238a7486a706541b788e711a20dbc0e7818f06a608342a6868b151e14149a4468b86de073c4688353041a21ac43386772202346c223c1470d150d4e0c786371e420d4c36f86db0dca1dfc3c687af12060de4547854d0ae614642ba8509088e4d12481c505230123461b9894106de377228ac10720190a763c7930a839f197400e829d06de073c468851491db18948c248d19bc61414468451586de007414e81cf1bc60a740e7819506de1454473c379152114561b781cf053a197446883730a2a250c0c790b3261523461bc8a8e91134e948e9465d8cee4b3a14ec1310cee440400e819506de0dcc28a81cf065a0a7432b865d16aa2d4c46888d512ee2b4c0c7888926061c7c4f18b570b9e190432d87cf0e6e1e3c466c36d05de43aa444c36f0a2a0a7432e8ad30caa073c0ca8b5306e625dc0c788d511a222242608623119a18d41da93a507b2508c7659108919b17ac78085970536171485e8f110cb122261b7851506e619740e7819516a625dc0c7801d16aa22243e7865706e60dbc5f348898f1e45a232ec36f032a0dcc28a813712f20074a5c8889049e165c2e2865c91130dbc1b98515003a52e435e81ce910f19042e7865a900b083491647f38bb6165a3f1c2a70bd51c7e2ed871e8e9737b471f827f1c211c7e9f4938e8df317842cb465d8cbe1f3c309c77d179914561bc81ce86ff184c2bb41cf826219dc880837f0cee0dbc1b982af032a00740e78a8512822a0c540820d098613643be87a72235073e1b9837f032a073c09b896d098624942e9865f0f9e1df426c41cf86e619dc1b782af06fe0dcc4b5801d165a08344eb85d3039e48b21bfc67706de0dcc157801d026244041bf8b2d12d608344eb851506264b6a28ac373026219dc880801d06fe4edc1e6922286ff14144b7813715090a7614e836f06e619dc1be82af8262259453d813722022c2a14ec36f06e600741bb829d29720654321865d0f9e1df41578137179a2a42157c37306de2f344bc429d86de0ddc098867722020d0c9b64191955e1534556407d8916110a01cc55d0b11007601c837d0039010e544829d12e1007600e803906e60de40218131231e0632021c195003a00e403e8379158e19d433b8a69159a1c7c15785530aa216241028043071e1d240c8874a808729a4566863b00861f6433886111f09010e5348acd06e6254c372872d03760d0402187cf1f0a0a344df4043910e010c1bf82ad01de1be4534863b0d250abe15792390b12081428a87490f9e0e3c3068f848a2b17d4392878f067a18ac28a471f807200740ca807d06f229a45668ac70a960abc91c87e30f9e1c948a6871e8fc718fc8c289be8e3f17d42a5878f0a2b23b428a42af8fe21fcc0c8c7250fa20d046808f8480fb40e4a14864d0e3e065433b86750fc6152c2c28d5700fa062c15781908fc7007481c94290c9a19dc33a8805098a463c3f191db09fa10649be855d113616bc090833722a6179a402c03906fa50a400e8039032a0dcc1bc8ac7158a0634261880506f248442ec8aca900b1fc43fbc77d09b91fd618989c88e3f00744448038879f019c0328182877700a41be8894870b1fb4a154335862624d212fcab71e4225420dac6110b99035e470896680fb062c27f401da2ca057c157801d04be19dc33a807d0b1e157406b817f0216039c33b86750b1e042c0af8655032a0dcc15293db0bd637d416582db182a403206bc37304be035c9c694a881af46bc345407d84be08cc157801d0aba039c0af865500fa13f431980d7239501f600e84e9055e15740af8655032a18d403e8bf50caa0b2c1dc876b079e4e9203ec01d055e157407382a52a2900760ca82af003a19dc33a85851aae44b40c581b509fd008e32a807c803b19541b982af02be0eec1c2823f21f218cc19a942109fa1c6c2ae801d01ce008c0c1423f80360094032823e8e37057c0c0942b009205221ddc6770cea08cc2c7810b28550e1632a91af24421a2a01cc36f00720eec3e086750cee0e148c78131235e1c6c36c88e70e3d1f06194832b065a474c55f471f91c64d94345d1d30d164e9238dd1650b8a0dbc01c918f07a24fa41e488cb1b351bbe2f78ee68db3) (ReplayFast.packedGroup 6 0x1414525407580ea020216dce8f0c1a3942163c2c703a90b3e01e80f300e10b1e8fa81a684af02241728f6c8377044425e41b58e4e0cf20cacc4b1fde397a0c8c52508a2147c27340d784ae119a021c5ef0fbd0076153824c80330dcc00e81b50086006406b81bb12e220640c8898d058e36da0c8c2cf01ae0dcc0da81bb12e206448dc80d706e606d40dd801d032a064431d801913260b3c4c892c10b2e171419a8708859f065406b8373036a06ec4c884c3003a264c16787810bde262c1e691e309b10b3e395819101ae0dcc0da81bb12e20cb402185ef13160cec12782af8b2e0f342f041bb803a06d406b801903760de459d41bb836a065406b80190322083415781bb059e48bc50341bb85e6063c00c820d036a035c4ee922f03220064179818f036a035c1578137041a010c8c8833d06822b34194824f27da1e0c3a786e5071e06ec182809505b645647b242f383220abc00c820d036a065406b832f0dbe1b6c786878d26160b3ea088b36855f0abc17d80d7036a231c00c801d0086145c163c3c1039d0abe00c81b506ba035e00c8191008619dc33a82c7055e0b3c06b82f305f63a1219fc37d15890bee1bc801885e7083417d813709864cf409b820d23221acc4df88e10fc62b0206bc01906e619d435982f301ae23844ab40d786ee035a179c6750d660b3c00c82af06e619dc02182c712b6140c17987a71e3d0bce15785030c260b3e00c819506e619d4167896d0d660ddc4ae42cf8cea19dc02182c7003206541678b2b0cea1acc1bb8af2859f0abc00c820d032a19d40c881370d660bcc167890c85e72b1c4ec8313248d0abe00e80190cea0de4359949e8033064402181b5003a06541b9836f0cee19d400c8b0f16b625ec5b182c716aa04e61ad9410803300640ca836f0cea06d45af8b0d0d660e0200cc6750cee0dbc1b981b50086006409c82af1626063c5ac8b65032218ec1e88b490b9212943ed90c305af1b2c8b942af8cea19dc1b781b50086006416386bb008600641b786750cee0b1c9b6413992fe0b1c4bb4019803a0dbc1b981910cea00642818139055e0a744708dae855f2384583429d831e0beca08856b267e1c8a09cc4d7036a00740ca837306de2c4c4bf818f26c244d434487908033064402181b5032a0dcc1b7801902722c4c0c7897e82730dbc1b98195036a010c0c880190cea19dc09c818f11c225cc2528273979a1df43d3825f8a9a15c209cc6b304bd006626b86770cea0a7439880190d6609cc5894019898618ec12f832d06be04dc09c81350a9a25f44aa880d226a19243c889270f6a098c2c985910031097e4b282af05ae45ec8c04191808600740ca837306de19dc33a825f058e06445478a9115260cfc4708a8b094a140c17990f122690bce2a68a90832319d433b804304be0b1c00e819506de064432e42c7858e3b8a0c8c67503221acc4d583771359064633a86b303210b1e359864d098a0bcc163937d0e3d06463fb819106ee29d20c8c313041a0e3c3a687ab11c2493425288670aea140c0c847f7950a2a0410688e114fa1f8e28188668e3f10649e5465d86e6250412f86750d660ddc49f433f9522250c0c78a7a858f1934262871e84bf00740ca8373036a0dbc33b82c712a22a5c55d820d04be1e9c2ba84a509422a841e68aaa84bf2a244a88ab7031e2a5c55d820d0dba1e3c12f91350262440455942c7803a06d40ca8ab70a9a2aea021c1b51016010c1b782c6834707fc0d142c795120de454b4043803a06d41b9819510160b1c1b7804316262d7c0c7865d296e2d649b091350f223c343bf833f2302093c3f993028cbb0dbc0da880b00862c4c163819516be063c00e8b630cba1f6e2f783d716a119761b78b130c76430c3ef829b27a635d2021c1b510160de4021851786fa2b32021c80b036a0de446388c30a2e010c00e81b5032a202c163837916762cdc598820d0cba1d241c7831313b9197626187f6808706d41b9880b0cba0de4021471fa04a476c27d471985d6509438c42cf86ee1fd2163c19506e60b1c0da880b13210b1e0da801d06e619d443282c70d66264a163c67506e606d443282c72672206440a871e858f19d41b78373036a0654403886510d618ec40788a512e220644c284a502be145c4c691e306be04c449a8335271a17544339123040a17bc4c583d9059e0b1c1e38ebd0fc600da168d3db20dd0b1e1ec83430cee1f6c23382c705a20f1c715939704e247e2167c2cf219e17aa452c6750d66219228bc6770a2d21ae359895090cf0c4c252890090cb19d41b78373036a201c726880b8cea1f02403c97f0f8317647714611a33e3a821a9c6430b99073e99b844b21dd06d61a981b5039e49c42e88610878339f41e083d3111118460da83790c211ebe250861e8e37057c0c0871b024243e2308c19506de0dcc3088353036a0cb40e78ee70f5e0f441eb85ef167d1ebe9518efb0e461cd43c6832d16a625dc0c788cc8c230d4c0da81cf003a06541b78611168a2d6c1e88b550d17130c99e8efa8c230de40da437f8bae276a0dac37f06a600740da81cf07a22c6c2e884470bde0f5c59244478c6e489a1bfc353003a06d41b9896f039e2cb493093b706fe17bc1e68b2486ff18dc6f441b586e60d4c0e784470c220dfc282896b041a1a2c5628643065648f40da8ee68d1718441b98447039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c44f49138b8e26ea466c5d30b8e233450448f18b8e27a2151d18305461f748b283d507860f342e688f0921b034407284ba8fbb17443ee471fa71a15d2151c15f054617142cb825b27d2459438f83f7113d0a8e2e2859722ca3b0c02c82a29203165c02c83c70547173415148fd858a17aa2c5c8331a71156e2ad858a91e745942ba48f18caa45942e2938d051e18d41ea93ab1f66513c24585e691d308940c148e78caa500a471d2a505b923861ed883691bf4cc42cb423781a6038c11b42a382be194c87c82a306c1234629a8678919b141450047b9899a1ee213bcf2704ed232e11a944c918f0dc48fa48c3898e18d21aac63306aa140245fc01905bd22e64b3820d163522d6a48817e916318fc2a68f069157124417e80e682cb059438f48a384e24c12450c19b06b9227e2e686d6913b133c9464895860a227a446c5571a31222629f858e91030dcc438c0ab0a8e076a435c68323512186300860301cd2176a4c8acf29320e0c5834845890e179241fc0d1210120e648392b705a9037e1b980de902b41f48f940b3820602ca00dc01b10290cd600d83348fef006c3fb471f80361c7a359c01b0d65164e00d85928daf006c36b468980361a2241bc01b111120d600d8bd09067006c6cd428f80360a3a3dfc01b0f7d09f600d827c8547006c15145b1803616c2418c01b1ebd00be00d802e904f006c478426d803609b2410c01b272d200e00d949c9003006ca0947fd80363d723d4c01b2815086e00d821a8f27006c61846ef803638aa311c01b27bd050600d81408957006c25545cd80364e922bac01b237d132600d8fec895f006c8a244a7803642b210ec01b0439039e00d80e6806f006c01b43cf803613221c9d0850a5d086688e8623259906d61b885470f25037e05582de81bb063c04b81b881b7006433c40cda7b63eba05ec01b0b26507401b406b8a7219e2034c10d23b90196138934c804f499c2e891311031006e06d90290036009c06d80bd0aea47641b1939f1042209c257832b106617bc1e88821026206d441a4027804e01ac032842b0036009c03483fd079e037a034c01b107d00a63198e52804f4e7c00dc01b01b600a401388e91129009e01483831155006e05e80db00360d8c2ba401b8b9a006c40180db004b15041b8919a8037009c06d836f03521a0c012801b0432464c0a440678bde4682013c0dd019a01a4032832117564804034806501ba03341908bab003606a405685cd01b61a0c2b383fd00ce009c377867911720e4c15582ed07821ea406d838b00ce01945cd84a701e63fcc10b8005117d1ea606d836310891bbe012801b0a7a052410cd1d901b5084e321889e8173086405c82128b9b036c341823523b2305409885cd18be1f3c3928383232221822e6c88111fa170e19586ee8aeb036c0338065046a06122b9ccdf0c5e34e22a1c46d07c512fe288844281bf20e42ed883081b7036c32a80de879f01ac03384ff0a9649b21ddc5c705cd037e034806701b60d8406d863301bd036e01480db10d622521a9c32b06a50b561b980ab05c1036e43580da847f413c62240db847e036c40088a281b70b5406d423f847e20dc033806502fe485c09888a31cfa2274282926110b908fe41b80db040a05dc89685430a96227490b88a3097e1414320857311421ea491d87d124c5037e035806727e5036e2e180db106e037c11f83bb00d601a4033806509fe48fc1e7854b040a04c443887fd09fa2e3444e8643065646442e6872b0b8a1eac21584930ae9036e06d80cd00ce01941e78185028a08da2e1c88d07a20eea06fc0df0b864dcc48a48ad83d20842446c06700ca223211fc4d700ce01948968185047e08a46d9488d911a06121ddd3730776170a446c229047d037e9b9886b254e3bdc2ee80dd01be1814066832510d6228441385f7111a390a435c37d0b8721ac896854b243a170c47948a585162fe2435c8cb225a152c2e188e31003177ca1445c38b8649b446f45c380d601a491d85c30b8a2002115c22b26dd219e3208643139921962f285eb0602359240cc5ef2361205611284e317a1203e12085968f8711243e14049809202023f1c7e319a9202e30586151cb5201e0c790c28fef023c90347e398de06c40d58c568fb732b40d88dbe8f070d6c03a859682af0064170407580ca012c1208157010201d40658783076651623dac3651dbd1e462f7918a8f07055c0258081048201d4065806502be1c7a141d4a500220a0a291c0850116318a1dec52309120ef2398c9131ee91bf62e986fc8e4f36d465281ad1af91c7e32a84fd0c661b5a384c24104d11b7e235844909523e6404e46d7a7ce516235dc0871ea91ae60d490708d6718d42c9c4d50b251a2635c84cf24d5197611485410565164e2698036860739e43078e3e82af4594120806502ae4e3c7404157848201948b2938f0836055c120842700ca164a0abc42722ca106c120806502ae09d474083031779055e0ab91be8c2726a418789ea8b273a8c3e44269a2b209a20ddd06f01ca06ea0c5c5350cfe133481c864d0aae062c27d45918dae1d6a232c465214d147e11981128a2f30fc9f882ce88430a9c2f343c183e207b40f38d0c871f18ec972435f8bbe3bda1aec4d5025d0d6e210950b0b6600d448d80d104ed0cd60488fea865f021c7ed42fb819e038c25e42f38a0e) (ReplayFast.packedGroup 6 0x459432b83db0792336c153803707920f4409385371259136604885970cae035c26c84cd09c24c3c781833725f51386048801909b2195c06b859722ca0f6c1e4930919b60a9c01b84e10d09136632b83690122035c68a8f03034a006468f833717fa0bfc2cb91652306178432f889d0ca21f3c02986350efa0b84260806909b233846ac4d158122006468f865701ae165c8b283db079200dc093c4c50bc23554a4681270f9113868c791cd0449100633b82e081af0ab42cb83fd0846109c1b48c331bda38447378401181d02462cb80d709c20244497c43d246e16a426688648123035c2cb8c3309c20c7c32b83690bb645948c1892f261e3c0c68a9201009a0f742c98091076617d49ac9272925f035c2cb84e10cae176c1e4853706ea24b698484f90d09138606b85970cae176c27083d719aa165c06b8c330cae0da418f91830bb613841eb874b125a24bc28389a11abe271a497c7e9133924b631b865f0f9e1f443be868d125a24bc2f889a09abf17c43aa44e181ae165c18f8c330cae0da42ed91831a2a4804a4880d323da357c342874b09c2359e6bc941689c3165c2f285a906ea219427086789abf165c06b85db1866195c1b4831f23063454900949101a647b42f285f50fda08cc9ac85869a2b267ca0b492f979a1bec4db492d925e2f344964867a922041c0c040d7a306345443383cd01ae357c6b3486790ce1be26afc63f0e3a18fc32d87cf0e4a17c46af8507126f24dc51088db141d219e2cb91830cae0da46198d33133e219c38e4d79949e17c42f785071489035e29c80d69acf197c3e7877d1ace2f346ba85f1043135d6520837d144d359e32f87d10c6e1f9c6af40d7887a48dc3ad8cdf090a035a6afca2506fa28fa37cc6570df134562cb86571a29113622686090ff1355e153822c9aab16ac76585e487cb152c28e83e51e61335666a885c9a9f19e40ef82290d09352e8ac8bfe9a8f1a0c4684d41979a0e0c1be84d9161a13048814d398a0e2f32699c597084e0c7c9004d3196ee025c52f4c818bce179415580e523d9094e2f885ef145d08861108c810402094a144c2891c09347e15382fe8c27347c3094d2f82ea10aa695cea524ca13ea694c93513fa025c4d44d1f8626347a15ec30d05791fae2f887ea864f01441934a4f8be217bc527455ba342156c38e4d1f861a290a68dc5750bc109e613c8c33101d345e2cb8d1587a217823f5c30d0fd5344e2f885ef14ad267e2f885ef133d34362558ee09a1702fc5324cff854e336a027c345009e163a0adc03f02b502462f38091279200da67cc4910eb5156e32086430ab533ce266947e99df14245294435886a10f43ad455d8aba318a674c3c7006d31ce2f38eb50b7d0c8e088832297db1dac5f64323a7b60c8a584cc730b111bce379838306fa2c22671c4cf23bd0bd617a8c7c99bf0344069860487db0ee41f6875a99b7521c16c44f98aae13e266ad3650a0e0cfe9b68379067d2f165e285ea92a73a644a94cd38cfe19aa663c0330a6e11046ce4ca58b5a179a21cc4390a72463401b4ca183e6360a5fdcbfb0dad325621f909098fb10ec2f54c77a2ca2272615cc2b15b931ce24184b89727025c9df47e38fc62e4a638c3b31de122763db889d006d31be3b591f30bc9318e8f6875a98af07ec7bf4c53894a12744fd4c3d9852373c6648fad1b29254e5b584a116e11f8e3f1828112a52f665ec8e76986750ec618c5830bcd30ae2508ae2983330645f94c278a7a3bd22cdc59b0b3a167c734459b9c16166c70b4c1f8dde17aa60cce0b0806383a604c30105552ffe00985e697df3e341d248a5914a48945f782851bcd229670288a51bb52fd60768f3e856b375c64182b51bf92f9e5fc8e1b0806388a5f1c6eb17bf03cc10b4bd9a48230425e3cda906962f1a5e7c111210510262048bce892f125c60683ff1815125e203849697a30f5c25a42db85b63a5c72c860f1d192f3e6088e710806399a446c10f09751e860af888c8d1f1e8432d43af80c60ebc3474bc38be246825dfc3051c8d2ef656e850915d92ede048808d22dd2ec66738be5274d2eb625085ef0ff24f747e3861f284a0bac0f48f40975751d40734ba9a05a2fca5d2c24f22bd27362ed89cc9737195c2f04b8d81ee01ca5b2d02d211a0b82588c4a518552c064838adb85aa01a406f49658bb6259254ac26315292b4e2f98218844714d411143558c620d52115c36f04552b2e0758bb6949703ec52545ed81e617b2562c5db26212a4e2ed91b691971a0c4654a8d8abe4e4221cc5390871148e043852285ff0bfc2f34a7b80ba3d4a3cdc1ef0f3529de31b92e290a3176442847bf899a1efa52ac0f92a0901be0f4806e949711b482d4a098b9e505a4f4c2f32751269e9478c3685e74eb4179850914b5202e31a8fdf09c6503a2e3c5c70ba6269a16dc80b05b527368db9317262126ee0cd93e2864f0b4c19349338b8e174c499497d8d063e4a27bc4cd0aae13da4bdc683046a30524b5c235030d25961fa93e9263246da4adc187023a06124a9cc731f8231c46a749438c8629da4a0d2bb1561156e580850515ed088e111855a927f155c69848e391c60b62204d3b1181a102473049279cc6102460749259066440210dc21b03bd244e2e9891291e3174c47848e789a2239a48dc5f10bde2952450c13d1141162e1e7858a922b)) (q (ReplayFast.packedGroup 6 0x1fcc2138c631fb248021cdc7b907350c6e03380d70b2e30cc8c1864306e6481432d82810f9e1c9429d81270cae1a1466b8ed506360e7496382b2873b35340cc839b99ae14ec1b98c950f7e200415282d886370e741cd92008503019c1b992051a9a14ec32b8ef5001e355c66a89bb0ae9035e32b806701ae049c8c186430cb61f3c39292e105020e0c51742818c86196c1058d7d282d035e012828080d33c5c033400f86d2165c619828106e6035c5b285e11e064c3c19b9201045a4f6c034800f064a425c40591e50b521792140c3690b2e30cc699831f1e064c3c900804d29224f5c60f4127a306049ca0b420b8faa1a543e787690899049e2f78cee80d704dc8bf84db0cb1019e03381270b2e082c2ed84271866460c140806b0636111c491895f12b2141425085ef177e2292223c1372556111c2f78aec86372ba42f7855a80d70a0403381270b2e082c2ed806b23060c6c1d7836f1a8e126c09b896112b2190420a449b888e17bc575868b15850ebea0b83318be217bc511431b85ce2ba2140c1270501084e09b933d11b5049e0339183024e1d548c186430cb61f3c39285ef075e084a093c067024e460c321865b0f9e1df439b85970416176c21383d5186601ac31b831b06de336c3d6829b1a8217bc55189b3128e2aa453f850524562294131833106da003c0d78c8a8637460c161ca11282d049e8c186430cb6082c1ea806700d6049c161836f19b6351c14d831b082b17bc38e431b8f9e1cdc392831b075f236c1c1896886372dcc5909285130d0b0e09391830c86196c3e7872500ce1d5452785f10bde50b2105c2c300ce082c8c194170bde2ba456e850715d225641248ac28587082c140d18305ce29ba105c6570b2e17840338f0317fa4c3c035828104160dbc5b2833706de4c3c3288c770c6a014c26682e10a920e641ca8186851711e41d74281a306019c035812704160dbc6a386430cb61f3c140871d0e4a17bc10988db0a0e2602140c6430cb61f3c38e877d0e4a17bc10988db179a2622109c3831641082e8c1864300ce082c6bc871c8417460c321865b0f9e1df403384d90ea9049e8c186430cb61f3c31b87ad0bde2a62048c5ef0f5d019e1e884e32306019c04882e71779024603384e30122049a104d1130f9d049e10585090585024609385ef230d019e048806b06de0f6c66d943b09c612d410481272306197c3e787d50fae1c943b087ab00ce084c5768add12b21294561861105163e0a109c067012201ac1b783db19b650ec2718209024e084c14082c387062c52140d1830cbe1f3c39292b10faa1d8425a84a5082610541ef806d05022f9a145c577082a06c4145828119125214701421380ce138c105c38316490826093806b01220dbc271820b14de29d45368ea10a12126c3e78769230617bc1048e468417138c035809106de460c321865b0f9e1da410984e12306360c2f7820a84130c1410442139532019e8c1806684172254104c2e1012a1152093c09104260ab4271806b0716460c161850918a6197c09387d50fae27144148923104a1a543d585ef272a4b2c3fc861f0412082c23e92d2858727b42f7893e824f460c321865b0faa1a5404881270426138c03582c3060a0c6c38c872922c227b2394d1830c86196c3ea86950f5d1c668c186430cb61f5c3d587cf0e4a12d426b91910bde27b449584a5290615dc72490a7197d0b0e8c186430cb6049c048821300d60dbc16c829b25be1f5c3d587cf0e6e1c9419591910bde27b449584a50aee27540d5836c8427138c8c18637139627ec321865b0d261f3a093c4e301220ab4035838b23064f844dc881f104626c449089ab1366197c32187d70f564e54104820b0cbe1f5c3d5849b0bde391c38c802681670b0c394409189c624b40488305230618dc0598509024e2b746159368824f049c3aa40b389c612d468a892d012202cc1829183042635645148aed12be2b8c128849d012e31ea6acc6430cb61f3c39292e11afa364a109c4e11a8229d46c18212925b460c4968d5900ce288a6acd1830c8619643e787251ab2464409880910cae3f8c2cb93db223217848f685eb0bca16a42628d64925b356468a85f11b01024668a84e3230602446c491a1125a364e6c985090eaa28826c9c755145124b627184b523060c341288de5125a14243aa8c2a925b24b43aa8ae2925b12744964d89a30618dc6ac84e11b06448c1868a0f0a12285a6c1c49d25fe2a72048c4e3024e3454508859707b646f46199183114a197c3a5808102f605e43e780d1019e034c88c872523da17ac93e8253093e4ed40484d8184a230ba6bec5ef0be2294a6acd183234228462f785f1142135062f78aa69a2b138c4cf9183127f46843aa89cb0a12270a271c3d100d6232c3e984830972463c0888d1502da1a0c32b859709c6178449f8d550f91345611a839e99df29bc54cc38314fd291678e88da925b1d5457644e1954e142454c44d9949e17bc2f889390df62842093c5ef0be233bc52240918bde24e2035c6570122049c1eb83cd00d6335426c406b803243fc342806a89b3460c32f87cd1d4e1f3c3be812707ae0cfc04c8bcd0df635045394393887a48dc29c875b0922038c1c941278122165c8b2865709b200640938cd50fe610641ea8cdb067e0a9c282857526f6056427f85570ab9049e04880190b2e) (q (ReplayFast.packedGroup 6 0x161c687c17109fd33e67118e51050a308266bc963026e2be2267cc9d204a19342678cd582e213ea52bc9fd1556094452b4cd38a4e508a663c08920c132fe08c8ca58a261e6a650c1ad1959322e9088b80904b209450d4c898e3614aa63dc3c7001d2e7632b8b9c987318dc95f8f88973b3c5c8944b998c964bb25cbc5f126551fae33892bd0e3918be2e5830d04c63e1c970451f8be21fac28f932a86c318cc3178360839b07341ba427f972e2e7413f8b9896932d241bc8b1e986739dc7088e3f050e4eea615c97106f225fa60fd3f51515301e12d8259006d2ff610f938a8ebf09143af4be980b245549528259046d2f9e31a8ee50256209a5dfc0f300f12ef608092a4975b018c04584731ed908ee08e8fdf1069018611d806104fe51da5cdc4fd09fe133477c4b738cea0c7c7dd84c905bd2cce27485ae95db240c3658eb295d317ac2ad913895371754a2f4a999d4e4b5a53bc6831d5d20b631d882c94eb13ac2798ee489df13bc2748ee480a3014482b8ec88d0f1f3c3e6878f1d4e1a1a18dc0ef04ad09a68ac831b04d1293e363875308f2528c2bd4a3d81ca3f62514c287180d288e7ef844293db193c6694485890a18124dfce0b08f2384a4ddcbe91b92374c3078db4932b12242b2414d878e05344c44833879220ca44fc3c707b2227a4c4d3e9006e096c2cb498784e200724c0c3db079d207e2a68f1923011a46772881e8b1714e494444598792162a1c2d4a90f71099e11a826707090f962e483e4889b1a4422c844c92c314e421e8d9c8dbf04dc87286de92bf0f5c00749598be229da49fc059006d22ee25288ba91cf17c42e585f711cd24b62ef866c920717c4473d1632655238631c863b1535231e2fb900a8253193c0188269025122ee2e488ee8b23230c2c883db0b99225675a8ca490d70f1c1ec85cc889b02d40c34385889a0e144654867812a231a41bcb87026e2652414c1371405209652f81371279031e02880c6903f454c66d4819a1ea10f438d47b990ce060a3d0c1fb26651d8631986d68e530a9c06f471b99f2179221dc43b006d0fc605583730a8e2b6c06f82d5120e076c15282a720de047c19291e5234d08de29d936b046d0fb61f883ec8e331c646508d0e8e3307ac0f78d348df31f5c3d587d50d2a1f3c3b490b917591b7e0c7930a8d0f4ba430491c28c23240c308930a8cb32cac46d896c8c2306ac88d460380320dd2300c5111d9509de13b93888b5b042c25c439d82ba0e722c8c4c7198d15de01988e684471a0c111455d8bde4bca10dd2f5043508de11b80bc8ab703942c8455986560cb44df45498be6462a297c2310749147e31287bd0e4a4baa259c2a3282d0f962fb8818873b158c27f4281896601fc28f4237811e024c29740678d063e5a007c237073a019c2cb800f07ca35540af912509fe18cc1de82811ec90f968c186530cae057c00c87a11a321a141f28678873b0e7411b87f300ce460c6b391a104a60de426d423780ce152411b800f0df20f0c1ea91651aae227a2a4c6f907aa0f0c00791650b9a474463180e517fe138e75a8f6489c303c436f44db8be217bc51e44d98ab210fc61c4237801e0e6c11b426f826e25ca11bc4d922ca165c033800f1736126c20c83d5078617349c6815f0dae49a47b28623295205fc77c81fb04de08dc8ea44d9a2ca1be41ea800f078617342cb841923a21574934436184e20d8224dc4270b2d11a60a48186889b0d8c11a871a888f0894a544415913a00dc31983f70a01049e0af818080cf003c8b2806700d30f2447040678b2e003c0338127211a01a2093c0672832003a034c227088d019e03491650b2e003c03393db211a049c3f983d50786173420a8549073219546a58358882b019c0078597211a049c3f98414824f2ff41b18ffc80cf01a42cb800f024e019c1b782e1214e034c77c8c631aaa49a2033c1270cae003c2cb80670fe60f541e191650b9a318c0728bff1d6a1a1a223c3632855049e0078597082a176c5fe8363024d10568b286570bc20f541e18622875f173468f86d6863709bc5ff42818b5a1792093c597073e08c476a8ffc80d3003c1cd80250d0645942cb800f050201a41b7831b1a8e423468f81270bb62ff44b541278cae1c7c2f040698502195c00780250d06165c1d781270bb601a2093c68322ca195c2f083d50786049c2e68655261a44121d7c2810cae165c29a80670fe614d433b8c631fc621aa1cec00f07370f6c8b283c9106d0c6e1b782e117ca0ea2140c363001d01a60338f0327c6377c6ec40678bc24c3c64086010c0647b4874400f80ce3c5c8c18069001e0a047c2863f0f9e1df420a8ae915d62bb42828bcc8503003c03386570a760a0418d86851d710a06033806922ca460c1cd83ae801f01a40338657004a0a0418d800f26fd0a06033802500d24dfc140831ba3060ebc034d1830c86196c18d80690706276c10589d48637019c03480252741049e211858481af1294458406980d20c6c06b806706e6049c32b8d1f001e0e741c18643230a1f343978ea70faa1a548b2832b230634b49db820b0bde1fcc2ba8b331176318c59c811508d2098c90892e7069a154c1c384a31e750e768c186430cb20c6c32b806701ae003c1c187cf0efa0bfc1058b23179a2c8217fcb33179a2cb2007c37305fe0a942cb8c330a823bd41b4800f19aa) (ReplayFast.packedGroup 6 0x38341da83bd1a22334c2888d63035a078c10a8193023618d42798d20842b11b4031856f1ea21b4c80486e706160852103c1611c1e11b40838da51c22005c2058a4b0eea1dcc7b587650d5240f407f8c83020e369404f8ceb01d2033c04d8207035206b4288847b86a2358a0adcdff1bae056c7d48d068637358c14fcd5b1c19081e07480cf013e026c6258b8a802f05847078e13002e15a470841ef82c2383c061c6151c29005e70980c31c1611ec64182071b4a041c08680171022383200bc815021a37fc0838bf302c2383c237840b0bc637f400b8045927e1c2a00bc2b105ca018c14f90bf0472005c6eb8827008a0c6c0f781f31ac604946904207902a021403181611c1e11bc20580e903d211f40378f6d0d6a1dc456d8f6909522fcc22481091c1a37fc30a82071c2911f640a81611c1e11bc205879d17e604246ff82e51bfa11f43ba8f6b0d4511f620581611c1e03a4254844908f91e760f481611c1e11bc20580e901a62b6c3ba879d095211142248e0d13a247b256dc40b127f1a7c62248159c2e2b6c6ff8109021a018c2fe8bf31b4a02140b08e0f081601bc34d8c4488f7030c7058e1308f6384c70683ad020236940f481031bfe018c0b08e0f08de102c07488151bfa011412b48159c1a040c07f81611c1e20540ad82cd15d1056e5f9920102b6375a40ac3ad02c2383c237840b246111ee0808da503d2040c6ff806302c2383c23780e908f61a7c12b860f102911ee0808da503d2040c6ff806302c2383c23780e90c1e385c2f18dfd04ae24fc7b5847a927f04046d280ff17e6102c475c00928f911ee20581611c1e11bc1f140c3960a384c475847b1c1a030c5f981091bfe0bac1728815902a385a061c47b1c1a030c0b08e0f08de102c074893f0d361a943cc87791a4524fe2058c4488f70584707846f081634ac3ba87730d3e1aa449f8dff0206042423d8c82927f102c0b08e0f05d60b9470b8dfd1772320c2248d071bae090c44d805918862fcc0838c4d127e3692626c0d301960ecc20d80371de20892621cc4d18852ee620580ff17e633a45dc8e149a57102c0b08e0f01d212a42248c83020637fc1758d2a91d723ac582cc8302062c146ff4d3580ba1dd43b8869f00de000c0394b0582c2383c30786151c2e38542d58cde91d705847078e1308de102c074808511d6348402f81f3160923ae0b08e0f01a6034406588eb1b4a548c6ff860f1a57185470b889b1c2933a644d8e1690232fcc01d8dff02c2383c237840b01a211242709037055a0ac4408920091d7384c0f4808502c2383c237840b01d223ac582c75101921dc428884a9088a112458248eb840a102c0b0805d17e601fc2c388ea881705847078e11081a0ffc2058bf31c163854084889b1bfe300e3078e16971733ac5c3c7fb1c192e060848b3d8c2a37fa582cecb1c192b6e0b087218c1e383a1a7c60f1bfd081e2f18dfd0b2a42fc6eb4161822204140858dff19062fcc1038161069e2b6c6eb4207840e385c0858bf30e423844565c411080e385444d8e0a8e43043c6d281e70d3a1aa40858bf3021e36940828c83022237fc068872119d606c4601908b1596375c1568811a27237f23fdc1a9035a358c08f87fa8e4320443904aefa2ce0ac440ac5e31bf9204634e86a9040e385c0858bf3021e36940828c83022237fc06785e31bfa2b2c0d481ad1ac6256c0cf47219c1a51e470584171c1a51e470582071c2e1c84019812102462052390c6a10dda081c70b810b17e6043c6d28105190604446ff80cf15de1c842b38bcb213e358c0d4881095df226c62647218216043c7088da5030a27c4278856b1c251a8e72f847d8bc6383223dcc4517e50c5e1128834840f04446ff82eb02162fcc02e8105190600ec042810f1b4a03a423e8e0b08f63844203947d0d361a7435187530ea21aa439081e903c607947098d631a422bbc6eb90170572081c900831695df042c0878187024a032c27984eb07c60eac41a4adb8b2a313255ecc4d0b2a480249fc09f19d511f620b80d307663bc40888dff05d6042c5f98105190600ec042810f1b4a11f42788d21127e11dc70684571d7a155c25a493f83ca0ecc07480cb14f60554900811509de24fa23ec10b17e6043c6d28e11022237fc175805d020a320c04280e9019e384c2b5847d03d23d0c06481a9035a14446958d62923b1b9c07a856f0626085a438c43d15d120de0ee829b24fd1ca63278aee872b0364153910307b2164a16ac64f10d64c6a10ec373043a241c438811f0729087616a8395044a053410e854706e619e43268684872b0f1c1ec9165180e1ca401b42d5878e0dcc2a3821d0cf2053416a8684843b45942a383730cf205340558581045a4714152821c85ab0dcc2a380ab03ba459416a812d0256477a16ac14d180e2b6a0a6d165029a0f648b2837305aa241c438811f0b2a037c1538ce885ab151c1ca859505a90536113814c8e1b4f6c47141cf839e2cf2345c63b221d073e0e793988b6318e495041cf967a073c1c18b04816717c418692e104a202ca13bc54d2492182434c41cf839e50649ed836304ed073e2d88b810bde2cf455e832d1dce20dc1e881ce8b632cf455e891d07ae0f1c5c388370b621a2c5c5451b85361c3428d4d3384a20aea696c0f31e8534568b28860899f19fc8128d150cfe161c26794289a2b)))) (q (q (ReplayFast.packedGroup 6 0x39602d80e5295204843db8bec81cb016c02b83b307ba151c8b6813d00b6015c1d983dd05ca358c00b80370102087419785971136385c11c834f0b2e375c70880170642039417c906d1bfa2e641b589e922524edc12889dc869f375c2228dff24021bd464184630e410cbe70883b3002e165470a949117e61044197920b13de27c42828ef713e90cbe19080e505fa2e42172ce1100b6047ca54801700b6015c1d983dd011e047c0a281b3006e151c0e1821d291213b427a8b9922a620d415a89e8836752440c24145823e06f4a54405b8262135c02d8e0f1c220f441978d21070e0ef45f980f705ca05140c28a9d1306081428587850f121b1c3509031188a25148ce81b285cb0b9470583b309ca016c70783bd17e603dc70883d1065e34841c3856f0ad23694709834f1ac640c477686a1188a25146418dd7011a13bc49243bd87a2012600b8048870f005c206804917e50cbe0b58bf31c22016c707840d05ca382c1e884d709e2384c2b4850b02d2057c3c38da515c61bac0f4837d17bd0b96708805b1c1e0b9419784c51c22016c70783ff07be0f4469084fd0caa0eac5f981751b4a15bc692838715c50eae7f485ed1dda369481883491ac50cbe708805b1c1e11b41ef801722f20cbc69084ff0ac6158407382e31a4a36940ba8bf301ee2f046b1834f837a1142197ce1100b6383c172c2e50ade05a46d242e59c22016c70783ff09ae142c0b587891fd22fca155cd6302d20a868188d20842b005c140405b80b6005c10a828188fe12ea10ac215084a2fcc1fe805b002e2f547058e1109ae38341408e13090612ea140c3ad07ce07bc6d2823b868a320a10ac4b500b7005c02d8e0b0902466202dce1108c6115c6418e0d00b605ac10a405b88ae3834239846300b6320c11d8da500c6384422284d71a420a042028e151b4a005c0c29023211a375c6ff8d0714aa1a9a140c3ad07ce397c0ca8e130eb2144424185651dda07fc12bd0311ac508ee708846308ae320c7068175042b2fcc0f7c40702c30eb423992311889056e0ba8da482a71124767414f85fa122c3cf40c3855a138204ec47108de385c3d48e12808b1124254401782a6320c07f8bf300ba040c6ff80451c2602746d281e902c2383c2b680c308de005c20580e9019e056c6fe814f059a48045df869b0d421bb487382171ac60c2c197415b80ba07a42b6846f1a3a095c376869f042e0c4c5df414f802e03440a74153808a384c04e8da503d20584707856d08de102c074815309521ddc376821102b633ac04e8da50186033c0d481ad08f5056e0b08e0f008a384c04e8da50ada11bc20580e9008206c40a993410135054e06181611c1e034c222844923da383204ec01701a6033c06884a7021a320c6ff809d055a0ac46fe814f84960aaa04ec14f0d56033c06880d3094e320c0838bf30076030c0b08e0f01d21f0c04e8e0d088a47b20a7c0cf01a2034c2538c83020e2b6c5f940c58b2a482a061c511018603146b1814f190606bc6758057002e144406180c51ac6053c64181af19d604840228cb32075053e02280170a2203146598d63018606a40808da5035633ac09094aa818b030c0d48017019e526a061c0c51906030c6d2810d1bfe041c5f9840b03de1f82061c1611c1e0114709846f01d2030a062c1611c1e0114709846f01d204046d280c38ada07a42aa87450de20842022c1611c1e0114062847108da11ac70b8e0b1c1a226c2788e151c22348406181611702383a061ce1502c2383c06980d10196030c6d284af1679030e5f981611c1e15bc061869b0d421b1c376814f2062427c08a86b91ac5030e5f9840b188a2efc64181032415011600b86310c66102c0b08e0f01a6034406580451906030c6d28107095e2fcc6ff82e902a607b40f88d631a4213c47058c450d361d4c2a18e5f075638346698be7088a056a0a9cbf3007637fc042840b01d22af47e840c3840a030c5f98109073e38440618bf3021237fc1c682e903ce0114641840b02c2383c2b7808517ea236414088c88187079c0228c83010a102c0b08e0f01d2017401d8e110ade00fca3e869b0d421b1c3a886ed06f62f2c84f81531ac606a42c68d20808b102c0b08e0f01d203fc081810117e637fc6d2838d03ce384477e803f0006085201fc56f28a5005e20581611c1e03a470880c317e601146418103020237fc6d2856f002e51f4350838d28b5005e0228c83020236940618bf3002e058470780cb000a00f401f8ceb1bae0a8470b82e51c1617b469084f309d608ea172c045190604046d2810301862fcc00b840b01d213c444d8d2124164052150c045190605847078103069d085602e81e714aa2472022c0450196034c00b80d1042a36942578dff01862fcc205916703df0ae46eb859503dd0a7e2358e0c808b032c069801701a208546d284af1bfe05847078c03088a005c0b08e0f089238341da8cd31ac6032c06980d1042a36942578dff01862fcc20585e31bfa0b94158836b008a0a8210ac0c317e600ec708801708160584707856f28fa1a7435086a50d521bb43bc8bcb1ac608542228449053d085620581611c1e03a4067809f013612a4675846b170d081e2788d208187081c70581091bfe005c0b08e0f01a60ecc20d8b330185081e07f8c83010a041c6d281091bfe384400b81611c1e03a410384450892) (ReplayFast.packedGroup 6 0xfc0a28c8302ea36941a586b70c063b220adc0c50076056c70794a907ae105c24080170971056e0a28c83018a0ecc01d803f02b611142248e0d0126121c76581cb1c2e182c70a841909f1072e24980171136385430a8dff05fa039c1118fba82b738442068c450d4a1de435086ed01d600ec01f8567095211bc238846b1c26385c706907101262bbc6b18dff179602746d241459c2200ec00b80af186a117c2228e0f1c1a11ac0a28bf301ee103409187750ee61a7c3b282a100e5051602b801729e1031601d803f0ace005c08a811d023e34846b1805f010e07ac0628c83015e30d470780791eea1b443bc812329222fca091c03b186a383c00b80af1c2200fc2b380f7081a06f203cc45f1c1a11ac1fe841b08322fcc70a80f7037a1dd43b8869f0ea201e4171814523ed031608e8d21023e358c1d980c507fa106c11f8bf2818b0474690811f1ac607ac0918121022a384401f85671eea3d6c77686eb0d422f2c6d2817517e6311420684111c1e385424085ae807700ec64181cb1b4a070c6b181e3035200fc00b80c508c60a040ad829f8fda2fca0adce0b0ace03cc10886eb0dda1a7c0ad8dd7128a08562038e1082b7401c23194bb059a01446ff8dfd137e3472062c03b1906072c6d281c31ac6078c04381a9007e159c70780fb04221bac378869f0ef20314705806308da3d0c0ad8bf318322efc4a281bd0612375c1938dfe82b7383c0628e0b08da00ec64181cb1b4a00fc2b381a901f638441ff8214818b005c06294d917e5031601d8c83039636940e18d6303c600fc2b381a91c1e03ec10886f10ef21bac34f806d02b62efc4a28dd7037a0c9c06241bd888a117c14f84a882b70654707403b807e06a42b3815b17e606f46d2803b1c1e065411dc0eb188a0aac3508e130dda22b201dc23b1ac607140de8da502b62fcc01f8e1101d606a42b3801700760a047058407188a1a8437681e704210a0620b913e807700ec075844501363b243568e130dda382211dc1bd1b4a056c5f9803b01d6025401f85410352159c00b81891796076c37586e90cea1a7c3548c4501360ff42228b090a82163a0dec229007d06ce7078bf3032b1034708415b82b606f4707803f032a005c70881a90ace08142c381b31c160ffc2368215842a05ac690421583ca16dc00a86e68367106c27881b2837b005c212816b02ea06ca0cac0ed0452369202dcc4501d6419a024c6e7060e085a022c2e301cd00fe01f804907fa109420b8bf31c160114690805b1c1a058472f8c830eb230d477681c304ad016e5f98e0b1c220d3c10a4045807e005c022845705010116024803f082e382c2128bf307fa383402281950386016a022ce0d009200fc20b8e0b084a2fcc1fe8045032b30d402dc1611905011600b8049007e45940b48da51ac6078c20b8e0b1c1a11cc2128bf301e638441fe81a9008a384c241820101ce0b8c7414045865e382201fce0f1c2201142b78da502d234847078e11008a15bc6d2803f1c2601241fe805b1c1606f42138bf307563fa42888eed2062358c2938e0d032a0584222823a837b3484708805b0092383c022856f1a5e369202dce0f008a38442b78da509320c6a022ce0f009201140b48d2100b611b42358e0b1c1a10640498e15013a2cf202dc04500ae016c18d8e0b05ca07ac6b181bd229d0c962248c82863700fc70981fb1c1e012400b841b091a2fcc8b280f701ce0b8c5e090871ac50b967088e0f00920ff400080150d360b945c68bf285cb05d4022ce111c1e01241fe8da501f6011420d842702d6382c70a8d2108da34940f282e3002a1b9c9278615071601be5d98dfe802b1d4c36383e3002a3dd2022ce0f1b4a03ec01f8e1300920ff45f9806f05ca320c62282ab030a1a9410087790ff63834235804485cb03ec00b80af088a117c706846b09521dd43b9869f0eca51f4150c009086101be5f98e0f1b4a00fc7098e1100920ff40d482ab1906070c6b181e3209a1bac7ad806f05410aae07d803b188a1a7435086a90dda026c8938bcb088a0c6a037c1a917e600fc7098e111c1e070c6b181e3209a1bb42788fe91c1500fe7088e0f009200fc0d4806f1a4205ac5f982ab01ca3692155c06f077903962b483fd03d2382482986eb0dda1e1c7f4850f1c16174c192406f807e06a4707846f1c2215a402483fd03e601bc5f980e50d8e0b947ba8da5000a0ec2037c14b0a9601bc024403f9c1e11bc70885690a96012401f8da502d2348417280e500de2fca072c3fd01ca0aac705832588323852172c1f30d8e1e6481885551ac614441a442ab81ee15a434d878500f2174c28740e581ee07cc0008a4f1c0100fe024803f040a152c0c2806f883613fa01fc1e91c1e03ec2378e110ad201241fe801702d62fcc02e82ab095211148538c83010a00ec622803f0d360e2c072806e855707a407d87750eee34d434f86ed188a01e44a28bdf19060c1c6eb8f6f1bfd05167c794a081cb0b8c18583251bfd01260728e0b1c2201245f98345088a0b94776834f1c1e0dac6d2805b028a0aaa1dec1691a410dae236840714961dd47b5869f11d60f8a1a7c46308ae320c0f78e0c868b0394705840700b6005ca0783b51c1a07bc72f8c830eb20d1485381c30dda36940d48d631c12078c709904d2746383a197cf4f1cbd0b9635084071fd2311470784631905)) (q (ReplayFast.packedGroup 6 0x2fcc01e80711c1e1034039869b01861d4c70684870916382c70b85f729bd030e70880711c1e15a45f9840d08de00ec675803d00e61a943bc84a9088a47b4288809b97e63844707840d007633ac01e80730d361e642b4846f018501c600b847f00e2115c25d407188ae00ec6758bf3007a026c038869b0f32159c75e85110a96005c2de8417137e030e0fa85548137005c15b85bd2416528420b83271c16320c06481231ac5025601d8ceb007a11fc2408e0d225e382a02dd47900e501461568dd7057237fc04a82b505f2005c190400b80a201640618bf3001637fc02d920b189e0ab413e405b8b2a0142005c0c30366030c5f9805100b200ec675809b0232358c04781171a42002c08a8e0f01e2010400b805b188a1114224869f1c1a0ed43778cd30486384c6fe846f047636940a78e1703ea331a061c05100b200ec675809b022e348408c8d6303fa383c020801720463854040816f07fa3694708856f0c16185470b8dff18920bf470680c30641014604a80171bae014415682b5057245046ff40519c1e00ec675804100a2026c08b8d2102de3694708856f03ce423a028c05117e606cc3f0409b9c1e38440e882ab01362fcc3f082ad00a201640f68dff04fb0ac47d98dfc83db005ca044051855a025400b805122820ad204dc01729b2383c70881d1055600ec67580410136111413e813b0d7e1b14369878b03da384c2b4850a83db0ed401d8ceb19a634446b1851103da47aa13ece0f03a20ed404d8445009a135c1ee84271c2a182c30a8e171bfe4d541ce8c488137383c705846d1c22074415580f1007633ac020801701361aac3588f6b0d861de409d84a91496135c2b48da51c260fa413e8283084e385430a859b05fa37fa155c3ff04ae382a0e8ce111c1e00ec6758041002e383422481d117e60aac1fe9490855700ec67580411c1e3844706844903a22fcc00b90a529b2382a0e8c40d00b5061e278818081cb00ec6758041188a016c2228ecb19a6144411f8d6280a32fcc6eb8dff24024d3a017c0170076014470782ab1c22117c85381a9005e074429d948f1b4a4d5470980e50bce2fcc7da849a805f005c01d82ab08be0ed404990a722aa0acc0c38ecb26aa13fc2108159005d061e01d84cd26d614b460381bf0936061a159c01708be45541da90a7012600ec6698d1105661efc152822704590146155845f08fe3af42118597097601445f4423b807633ac0d8856d04750aae22f90a71b8e433a141d0cf190603c415583b51c1611b401d8ceb009a0f742228e11050605bc6d2809f1f32292a141ce0b0076005c69084ff030209f417181f105050aae70582a187fe384212bc3fd002e0a84a48825685430ff41da801705423b2c29082ab0b7a383a155c49307fa00ec0d99101009a0f72150c3fd002e115ca4881b28503021401d8ceb002e045c0f98f3b0f960b8c36487f70d52027c6d2425797e6095c1fe828108ae06ca140c76b076a005c76593e319662f541ee8e0f00b250f4007895284af0ff400b8e11081a383c75e84570a4e4f8c9d1423f807633ac0d781190d361b4c0f68192844706a40d881e1986a320a0e5c6e90daa046c0c94153807633ac0d58e1102a62fcc0adc3b5009a10946424153807633ac0f1904d1c1e05147048e1309e23af47058511080e349a0a2c20500760602077c0f91ffd032623f8567002e05146d281f70fee0b8c0fa8085012603240778dff04da052633d8e16819311e4031811b01910516042847900c600ec675801703d203b40d88f4304220b8c37588311eb607f43e58d20824700ec6758567035e00ec675811908f21e6c08dc5111d790316222844907ba014c641406fa2ca005c30a860b1bfe078470b403f807633ac10081fb03fe34846d28d63035616da01dc03b007e005c03784650a7e14d464180c51c1605140918e0d1d7a523c9aa8e0f1c26161c4df8e1701e20d240b48d630e32348435d811b0bf21cc20a2c0c51c1638441ff8407053e383a062c06f09ca00ec06294a8824700ec00b806f08ca320c01f856708e60eb40918bf302d634840ba8da507c60794076875912323bb437694ad06f6493a091c03b002e01bc2328c83015f07bc708406f80de383c0a28e0b1c221fb45f9840700de383c3f68bf3007630d46418057188a1a6c35086c70f1202bc26b8149023a047c12b8d20815f3844886803e80df05147058e110076005c23683ff00de1dd43b8869f02b638340578c83188a2fcc0b581751a4236940f28014815f117c057406f828a382c0a981cb1c220ffc2368493007e159c0378bf301ee048c2548c83088a3114a0786a108561e242ca800f0a1d01be0a28e0b1c220ffc2368493007e159c0b581751a4225f46d28d2503ca03ec17180150dce493c185806e839738441ff846d0076005c1da8e0d02b61dd40e58bf3292205d41df8da5214e0c9452541cb807e159c07b8123064a12a20adce1107fe46920a9ce0b1c220ffc236803b007e159c00b815b076a0f1470690a7190603c40a9415b89ae382c70883ff08da124c01f85670a161e143c387530eea397c70681cb0aae056a0e5d28b0b0d056e244942323de111464180f109510516708803b007e159c062815b17e6106c0ba94a902d6135c69081451c1e161c1c3850b0f0a2a342ab86c706a2095a0a2c15b17e605ac062803b2952) (q (ReplayFast.packedGroup 6 0x1d7435293c101ea41dc6ff405180a2002c6d2800102de3062028c00b1b4a383c000805101ee01c2028c02f1c1a382c72f875d0d4a002c6d28001007633ac9e08070808f0004705800b1b4a00bc706803b19d6011c707816f17e6306401e80f700b5011e0058da5000200bc7068e0b02de2fcc70881ef03c101160058da5005e383401d8ceb007a03dc03986a50ef212a4222844917ca320a000ce0b005e38341d6847300020114690803b28da33aa022c6c10d9100fe0058ed91b49000669080011c1e1114705800b1b4a005c01f8c83008a2fcc21284ff0afa4e8a022c02f015e383201fcd210002383c0178e0d1c1611cc0058da5007633ac61a81bf1ac607ac01f8dff0fda2fcc01e80f51c22101c03980150d3500fe83b8c348003111401d8ceb022e00bc7068e0b075a018c0058da50116005c2248c8300a62f948aa8bd30352358c0f5803f01fa37fc16482d31c2237f46eb8001047a412201fc1eb007633ac08b8e0b001636940178e0d007e1b247ad86d5175a064c17185131c2607ec25384911c2e0bac1788dff059237f201fc1eb00761f2c675400b808a002c6418047007e01745d4403f807e0114707856d01f600bc706847503d2022c01d8ceb00a23d0c0d481ab1ac6011470780fb005e383401f847503d2022c01d8ceb0b1a48346904051808a002c6418047011a00fc2a5801705c601446908079015a025417b8e16815b01147078e0b054200bc70683ad1ed601142a18e0e812b40d444d848f0ca2039c276863502ce058c2cb8245066d01e6022800b1906014c046803f1c1e15b407d81e90a9600bc01d8ceb002e1bac1088217035206ac18580ad08ca358c6ff82c905a6049493280bd23f214aa028c2e3008a00fc707856d01f607a400b80511bfe01e47ad86eb1e7101e601d887919d5014601d8ceb022e00fc0228e0f0ada03ec0f4830b042e1bac7ad857a808f025470583fd008a002c641803f1c1e15b40f4802f1c1a022c01d8ceb002e106c5f9805d00a201e4023409587fa01140058c83007e383c2b680fb03d200bc7068017075a38442a187591ed61bb43ba80e52099011e0d490a6808b00fc0f4803b19d6011c0228d2110f23d6c77686eb0d42025417180bb041e0e2c3f68bf301de0b3a04ac03f008a348401d8ceb022e03841fe802f1c1a11d40f4808b1e7605540798dff29262fca022c0470fda2fcc07c8d63011e07f470880f300ba00bc706803f08ea07a404580170ad602540228d2c81f32fcc079803b19d60174023802f1c1a00fc23a81e90116144c28b8c3f1ea21b4c80486e705c6083c1c580ef860e41bc6ff40e19c22011c01f81e9007633ac2b5829f00a300f4a3e8f77213d011e01d822319d500fe709802f1c1a00fc2398e0b09e2051201fce13040a00fc02380e11c1d011e0288e171c2200fc565829e807f014470b81e71c22384c0178e0d011600ec6758017008e2fcc01e80f328fa046c34e86a105d2095435486ed1bfe0cd408a803f190615bc16490071c1d011e0288e171c26081401d801701f204cc023825501de0cd2099ce1300c6382c02f820681f3384c102803b01f603b407c8e0f190637fc046826d01df08040c040479c26014470b849103ce38440178e0d011600ec67580170d6a1d4435486e7022a320c046804701de06ac6b181ff01ce0bf46ff838d042e15bc04084251c1d03be0f3802f1c1a022c3a886e71e8603bc82685671bfe383c2128132822b079c01d8ceb0362002c84580ef041e0ab46ff838b188d01460f3802f1c1a022c01d8ceb05ee0454641804101da002c028829f023701740a74051807633ac08a8c8301da0bdc0f38e111c2600bc706808b00a22fcc02e84071eda382c5ed820680a30454641800b007633ac07682f703ce38447098205005e3834045818109e2382c03184050d6a38543548f6100a2422a08ace13040a005c08a83fd01c2383c2419007186a118c08d411585ee079c0178e0d011600ec675811517e6017401e80f3029f3cb4a3e411585ee384470982050076005c0c38e0b00c604547078483200e30d4231842502370dcc76484b6822b079c0178e0d0116005c07d856f1baa3d0c3bc80e5835206f485340e19c2200ec1ff81871c15002e01d8ceb0362002a064d165002e18543058dff1156385a04ec0e11c1e2fcc07b805d002e07c4064809d0992540c6fe40c99c2a2cf470740c389e2060a038c16f17e500be038802f190501c601d8ceb00e236940d880c30016384c06486cd1ac503260388da5007633ac0d8800b0232078c0e5815280e3384401d8ceb01922fcc0728e0b080e31140388d63035e08fc08d800a80e3032421680711c26149c75e842d019201c4709852717e638440728e0b080e12240758e0f001606a47038eeb022a3482072c42d019201c47098bf3007603946b1814f001606a47038182829f15f461240e5877200ec67581af04ae0392064c0f10191048e1dc84871de2048c8388d190341048e3b580930062007c095889c81e3005ca6c40c99c2200ec705815b1c1e0ffc7058e11007633ac707800b01e206a40d78d6302de348408a81231c2615a406441238a4e12247754115807633ac2b380c91c26149c0d140c9822e11b40f98a4f0e621dc43c284a90776143a061c42d00e200ec67581b102b6002a038cbf301d63844706803b19d6) (ReplayFast.packedGroup 6 0x28f46f5849d164a08744b78a85026e3394a49906d092e0452097c5950237276c1898b3901fa03bc77b811986ca2a145648e9b256103f607e8b1a81df2c6c07780fd8baa276a077ca8501de093c07e8b3913b6094451a943d043a003c59d40fd950a03bc4ed8069008a18e458d8251146a0874592849d0bde23ba077c24f12de03f459d8069287a40a4077857706ca057c1c24115808a52a4112917d0c9e279a07ec069008a4edc8c1806b150901a607e8069167503f607b8a850c762c6c1eb8b250bde1eb43de89db01f70c4c54d40f7a0522c3a034c06915920f5c007824f16362a141bf915e80d322f403440f3a6f6195c0798b391592317c3e7877d0e4a4b8451a89650ed2174c07b80f9974a257a07bcb1b008a4edc46d896f044e053459285ef093a137c17f84550262219a079cb3b0b9e2b242cc8ba500fd03c681480efa93e2c3a075c68126f503962fb948081c33024640400b8bbe002a06fc4ff284216ac73f40c99a62025ca3840c5831a0d02061c0590b2d02f66c28ca11b7d02ee57b8a0115624b8452e40af99ae29e2056c53f01b502767618fb31cc9026e04d8cb7080e2e9a04dc40508222e8204aca3906f2290a046ce4b1c3e34fc6e18e1d183901fe32b82af001d01e61e6800e80eb0d8c133407389861a1a038c54706e602ac41b80de80df190434785a480b719fc7574045965a01141bc8b54808b40a402240539d3e3aa416c4045808a2bd41c18b2c808b01145aa837916590116596804514b60dbc5c282a3120a12cc2f78b7507b22abc7c287c50f9a093c7538c7b072a0eba022c0451659014631d8150808f17c431d825115d901162f88aaf231609444ff401782be0d5c8b280170b2e090438f89cc802f1c242cb40138b2e459400b8575002600fe12185e6802700fc1e683c3002e301c2ba83d1083601d4549824f00da002c793801302e613fc022854b0bea18fc0238331133e246c13182c0808f484c34c404589fe152c2fa9213039e344c3228698802700fc00b857500ea0f4400583c3242601fc1e68c0722aa106c2128a93008a344c0e782430bea004c32293db073e05bc27f854b0d31011612185f500264f6c1d0839f12fa05bc27f854b1e62233471785c6807f01d42fa807f079a0f0c00b8c0722aa15d4121823907a2106c2128a930096002c18f93ab26aa0e743118369008e011433a8677007e152c2ab8c3326ca2334798403f863e13fc2c2816b02de014c02881cf0c2600fa029ccfb226e32b47188e410fb61aba028c8f1119a4e02022c36908360c7c02284ff02d605bc163819f145633848d98933185501162ab948f203d00fe2cf8e38802f002c03a8a93079a0f4400b841b0066056427f941b0e36334ca478631091247b49f1835d11421a1406d86fe802f0f441e680751526005a015c02b0062059200bc41b0056056403f84ff002e04f437f80190e3612248f685631002039c15288e2802f106c0ac941b0c6213fc2688033025e334c38d400b8c9a002c00b803d82b2506a00bc017101e23ca00bc00b0c9a2a4c00b84ff09fa13341e68d110e35005e77b8173001650a43268017079a10ac24184bb01962e6c2ba84eb00773b942cb4017801610ac5499429079a2434242925b099a3af42f2400b9dc619cc326800b002e346486a84cd0a562f240928ee5104d00be5fc8a291851005e1fa83f3079a318a005c3ef07e61934a1484f109d2165c005856501aa0c5c0fd841b02fd002e771867309d250143268ef706ca165c27783d10d0250a41e685750c6a04ac298842d26f60cfc31c886d0de50006000806f1c2500060008017082e383c0178e0d007611246418053088a002c6d28bd31ac6011c5f980f70a26026a01dc04717e6005c1fe803b19d600f400084171c1e03dc03986a50ef200bc706846b08323854708800b1b4a12a42b48e1303f6032200bc05b007e005c707802f1c1a0004028889b1c2e11dc1d9804717e63844206806f1c2615a45b480451e2e0312037c047000200ec061405b808e2fcc00b8e0f01ee00bc706800100a2226c70b8477007633ac01e84451c22103403986a50ef212a42b480c31c2500fe01f8017005e3b8401d8567002e383c0178e0d0002014444d8e1708ee002c6d28ceb00b606a460b81bf0afe358c65f8e1280b7159c0238bf3032a011201fc03f00020ecc1fc8c6e807f0004028802f20da42246aa40178002005c24084b9002e00040378c83090200bc70680511136385c23b800b1b4a00ec675844508c200fc69084f109da384c29584bd0ace160402d8d630382499202dc119035e329201fc017000201bc6418481005e3834028889b1c2e11dc02d803f1c25016e0238bf301d600ec675803d03e60a043e58d630d9206bca374051808e2fcc00080171c2a0144707805b1a4201bc641807108223842038c03b19d6011c5f981d7188901be231913e80b700042409165007633ac0238bf3007a002c6d2802f1c1a022c00b81f909e21e7c70982e308ea07d402d826d1bfe482c07a8a7a80b7052470940519c2a00040058da500a234840fc806e80a3011c5f98e15081e00ec675803d01ee01cc34d86c70d3e124c8b280010016369400b87cb206207cc6b18e13091a02743fb404781e200060058da5000205bc7058bf3042a00ec6758051008e00bc7068e0b001636940b08e5f1906))))) (q (q (q (ReplayFast.packedGroup 6 0x1d743528cb9080e51f20a1c527010a022c04480a119260a9429d8c9506e6086a0a0c4cd033214ec0508373010605043df82c72395050629d8c95099a02840cd808301a22d84220853b06e6086c0a1823704460a9c2108ecd02820b7a163cd15191210fc2f18ecd05b9050632588348157229c7fa8868814302ac16380a10a760ac40a080ab014e02ac16484a1056d0b261b98087011602246c38d6d0592178c9028d771b2218346bf86651b1d050622d8742814f021c04488cf114e17bc86188688143050416781990142029c2f285eb054e0cd411b42cf81560b1e045808505620acc3b390db119e0ade1bc88ae85670acc46b82b586f222da159c78d010e022c87542b191ba0aae1bc80f28283050461280a701560aac11b843f048a1ec2155c0ab184a0a860d38ecb0c9a206c2808a2301c614a20a0c083014e02ac1168597054e0ed42ef814107b90716a2081c48507323466785a1196907160c681c48503113c04380850112316c2918eb50bc6316463685a10b3a318420e8c6a838b0a0c434884326be0a040e2887285074cd4141884b053f0de44244283810e0214044828303a7229c0e6c37d1115071661685410cfe44040e681d3038a163c75e852285073fd4782873b04a21c540b2882e850318e413ec085011205942f88eb084af05949a18fa0831b40a4441827d102e095c42d8087010a23147fa873b0e7a1db437190cd0319095e13e82570d060dbc613890b11a2205c043808b010a243c85887970dca4334441427d804a095a136c7391fe9095e814888304ae205c043808904da087447f9385118909b6441885b04cf2104043808904a23c14462425784ae220a0c6c18d1215095e136890b04ae099c3b3426d810e021486686db04cf1cd47fa88c484af245c045808521b6095a0c6c08b031a095e1eb88fe84ab16840304247a16e1ffa11fc0191e2e463c8d783d7079204fc11ed165180e33fc01b423b89fe31c427d423983f622d2111cfb705c1085e01a82a700f90856049843a80fb179c03e85ea84230cec08a40cb8ce23b9c396832d068227741288a38803f0f541e185cd07ea176c451889c80270fd42ed83cd003e0f0c1ea88a300263ba42ba9315019612ea103d35d150d07e626284fd089613ea0f9c76f02cd07be1868b9283db49148c241eba63a26920f1cf8301e107862f38bff19be1c320ebc4a52429074668f803683970a8c32d41c18c8606f2048c313012106f678687d12562340432d41b59e1a4a620d9c29d0dbd068e78687d111da0cea0d0c251231501462f8805081d7338c637402b8cfe03aa00fc01f005506562c1883c83270d94093418d8be6114a0c3c6510829060e2838ad282df109c5b241678be633720b2c5f121a1058e2f8863c82c30c143874149829240a40a8415ba20219cc7714155849e003a0a9c5ef029d05460a689f5001e093c4e9815105460e0c4e141518f8a26c20a7c6370fd505364fa8149136205341b7821d12520f5c4f792ab14ee27c20a6c9b113ea18dc4ce85f1029a171415189c3218a165a0a6c7e913e905264e9837913bd05162f885ef149a08745b5413d827a17140a28add02922b9c7c287d10d1505262f785c50c761764572814915c612844774149938605244ab85ef0c7615042ec8ae50c8a17dc2e288ef0d32124c2a58998829317bc2e28897112618ec8ca87ad0d1a2b9c3de87f11e1a176457285f711de484430c87f90926128c24a82e90a9607d41898ae32012299c3a08adf28220e220a2c145205205220a2c14512ae17145738f850f9e1c943be814d049e257c94b8ade829b255c1a0813707ae2b7a0a2c9c30b8a0874510830d008d04f64e1814507ae2b7c0a4813d043a28842f88251036a30e4573413d9132255c09b813d1442165c1278ac1068204e43918ae11d4e162c1ca8ae682934f0c567414595ba270c0a289570bde18ec8ca8ae70292172c572864b293219a4567414995ba17bc3d687bd02923bfc9a5836709264784567414995ba17bc57184b509421ebc738831306ce2b3a0a2cadd0bde18ec3d68749028a04c409b8adf0292465457341498cde15cc567880515c5051656e85ef0c761a347869291068104f631d87e704a2494a08cc2a31f09045609e85e91576009c08a8119157104561518df1004e16643208114827b40a46f84133870603c2013cdf1004e40a455d412f9d3a1b2c69e411b849e01e2013ca170c6e009c4a6811b154e003c127812e8237285c32b83cd07ae44a408d4027942e009c55383cd173a046e97b8bc2804f18fc22281330bce17d408d8a9d173a009a08dc445001e01642ca8a170be6046a099c429001d04be10182ef048d046e4dc825d048246dc5048ab8823312cc43d85ef154e0f641e385cd271a31dc6038986822b196c3e78737222603c443d85ef154e01fc0a683d9072609644a68ab517f6063c19485cd06da0a6c63e40fd8c7617c43f240f7878e2622079cb0f01de527a078c06901e2002c59d40f181de03cc54240ef81de2cec496806881df0a8c07782e7164903be1e6806980d2011458d80ef01e22cec9db85d1150a01ac4b78c2f0bde17c4592821d146903ce07989da81e303c451a85f113b60c3407e80ef00d2011431c8aec81e303dc2ec87b501e103de07b811b13b60c4c1c58b3901fa03bc0348045163604640978de10376) (ReplayFast.packedGroup 6 0x18fc001400d800618fc001800d0087021c04491850cb6208c8c1824f1e0a20aa008c78f0e6e021c045801100ae3fd402140578f1e1cdc4598ff50021010e85888b68023021c0458042801b004400680c1019a1f3c05087371fea1da436e8087010a17bc02b8809219a036e45783d71165033642f838310c503063e780ab8e6e02ac058c8431fea2122055c5f101430824001404390e642c443a400d80221f3c38880850112010c41180a1001a210a050c7cf0f9a3a9c3c787690006020c043808b010a028408a90db21d621bc1ca887481430dbc00182a30d063abc173886e80871f3c39b8ff50e2220ac05088490be2094402140a1814217dc22786530e6e3fd43c787690dba020c043808b010a015c40490cd1166309c2c880f121d622da050c7371fea20ac00187690dba021c04289111092015c40490cd073622ca02bc21d004a22bc85c80f08087021404482bc802300443e78737015500460018119002100362f8830d057d000e006818d105e00340c688690086223c001884b010a02ca021c0570162021c0428043037204c40db82050325010e0c6800d10d21b8c0c68003001a03f4425400d8006003440e80b100060034050804310ad028602b800d00064cd41be8846801b003405080b786fa217a050c0b10006015c042808902ca1c5c37190b7001a4cd40134043a16e0834371874d2459000e0508003031a0ac2001c0b100060634043808b010a010c46b80b721621e5c37290cd10d1010e058804306f2015c33f80190cf214f44594043819a021c045863921621e5c3c686e50032010c06040cd80060ad2060c057010e021402d80c1219a21ba060c0570cfe19e402d853d11e902de02b867f031a234c29e80da814302c4001818d014242dc15986da8143000c0c68087011621a446b90eb0f2e1cfc7fa88a68007015c00180a10a7210f432684cd0e863c4c4b040a18182063405b88cf217217bc3b680a0818302dc05890b706f21b843b680570106022c04290db115e0df416a888a816f000c0c68087010a02dc40688a710d23fd439e86e3219a234c9649118816f015c1bc818b01e102c6001818d10120de440640a19d0e21a202bc18d11ca0de44624003800623140c6800311ca220c31d805710b6021c0448ff504da3c1439b87350262093c3a48839008623fa02bc0031106000c133400d8c7609f2001c18d038a015c1bc80a10c9e0034001808b010a022442480b106ca329c71681bf1d6a36e41ac838d04964f6471d40b1810e022c04485231ad63ed4431882b04a23572050c0a10021003600680b10023004445340b1801a02861bc81d2801b000c02b800d053d015e001884b114e021c0448056801b000c0508eb5001a3094043830f06ca1ca46b9824b27b1029e044871102c902860018087011202844258057114d02860068c2506f20734043808906ca35a202bc8691e0a094441740118706223a006c011001a02840538057038606fc0c940a78142029c02b40a186fa3ee202bc88f06f2222a008c00d0006178c0088057056202c40df80cd014209ac4dd82db0ade3a4a050c1c7039219e42f18665014102c600185e30022015c0428ccf1982183c18f8ca280af00442f1800d08fe116c0428ccf00063ad405b83231946183466680b1096a015c25e40b1810a02c420e8283089d02de17d80b10bee113a058c64b243d004633d8010814306fc0e193cf030202c491b81a68023178c00682b1014206fc22d80110ada15ac74740a18562178c04280a1198a15a466540a1801a193404282b10bc6028463c87fd03ee24342949237034e13ea050c5e3010a15ac665405781a248dc93e40119b9615a46e8400d8022178c0018087010a00346348d9908b63634066860f1af500360088003001a015c17c831c80af015c22d8087010a31b4635860d18b9015e043808500ae116c62a8c670ad60ac202bc00308fe116c92f85dd050100360018087010a015c63282b10142354c080800c8143021c2b58d8a80af000c158856d0942028402b88cf0a9a48dc46b40a1909a48dc2a6885480af021404482568023021c0448c371ae2116c6b68d6f0ad20ac2001c08b00ae02140508003002232f2001c0e30006028402b8523034e050427f808b010a148c0d38c510112324c3ab80b70182022c04285990b721c1c643401182820042071c0030142015c29180e31e5204b487391de80af050400180570916065c21b82a080af050400180a10286015c1b98c3726ae06648e08fbb023d06661508c36823f3ca4019811f1f36241c22140578142050402b41438c9a000c2f18143032e439c2948634832f05040508087010a06620a1c1410bc6028404380850286065c0cccc690cf631b20cbc37318361084050808303ee065c602803700aa0fc20a1c14100063b2c15080a1134d050600180a10c9a050407181ff03f6080429188810595050600180a1132a193429190e70a4a18d2053c08501120d946484057810a022464c867b192d004633d8cba8007087429d80a106e6029c155800303b60adc2918087010a128421f888d18c9000e0458011014202140018c75210e050c0a04003840a066c0508003002330940a04003899a14ec1b981df011602142958ca702f22e8c045808518ea022464982a70022000c06080830116021402b80370e360ecc2cc8caf07d6)) (q (ReplayFast.packedGroup 6 0xf5c5a040698ace16641bc88b9162a48b41c9874715322c6202dc0b702a20de4034805b1629054605b8b4500b62cfa09ec0cd183e18ec09e85f70c8a217434c854b0a9a05441bc9121163105468908b42827b033409e80b7266a217209ec1490b9603342fb8b45062646ec08a405f8b3202dc09e86450bee0524473805f17da1eec753867d0a964b54470413d8dee03345458a3b0c76239c0a440cda05202de05b813d019a04640a887ce83a32e5c36582ba82a318dc8d140a184a20282066c0b7027a4594066824f001e047c03f886b0dae09c47b240cd816e054409e82a30199054609e8151016e073609181190f9a3a9c3e7872522ca00649c681b3049e09640f141b3824645940e64151816e04f408c87cd1d4e4594507812327ea2a2c1b78151271a06cc0e6c00f18f60e540e841b3a71a048c8b28259180e1b5c2ca83f7054627cc62085f526b20d520a8c13d016e046409187cd1d4e459403f8a9f0bc20964908854b17da0e6c48a83b7221104f6a4c8151016e04f42e98c5f036607345458a3b22be0d4c1278131001e257c580826f010907363e7877d0e4a02dc8b281cd22be0d4c1278131001e257c0f68a47126e0dc40128547044e0bcc0ef8bcd0146117c524855b0f2507b605b895f0f9e1df480d821d07064edc4b386fb162d07361c18a7c836717c48c340b7816e2d220a2c63b039902de5508145130a06cc52680b716da04dc2f8916b163d02de1eb8b1f036629340a2898515422dac0a493b51ee202da0d9cb1f03662dc45508145130a18ec6138b6d28223c34887901b16d507362f791b9010506ce0a28985154207b45b68137163e06cc8b58b6f039a17bc266856321ea2daa0f6c39b15ce2a8431d80bd07ae2daa0a2cb1f02922a8401281ed16e205148c5863b049e08740418b6a83db062c52641cd899a17bc5b5943129364a3421a41978cae0da400081cd032d078e19d83290dad074e2f78aa28283141c0a041cda6da23c48af895515b2270409b864103d904be127812e83971f9c50941c98fce289205ec5ef0179071e6298148838b25448b58970838701040f283e0837f178407b41b9a08637ca0dbc95b08d106d61e687dc834f078c08a41a1800a10220cdca111f06094a0cccec30b2d065e01789ae832714242818b82827b04f453641298c6e244c32f87cf0f9a3a9c43f83950d262aa2060c085169617bc9b6818d09662d62042c129043a25dc9b6808516ae06345ac82ad07b22a3c15188d516161f14060824f18f50636094808516ae4db446a818d0bde2d2c1ec85d927d224520c6ca8f010a2d5c585918b049e50f2094ca3f13c604a454740858bee0212094c18b161502162cc936d031a064c5ac8197025209a44f18a8f161623540cc8045010a2d2c10e83d90726057c79194a90b9a0604a108c571835066699a936c832f4db40c9836516b1063651f8b0b13c6172c5cb818d0f79064e585936d05462a3c3e2824f0b3201fa0c6c725276a2a3a0c5c5f103410596773862b0d9d00be54a8a6a8013002401741558792006c2cb414d8cae09440b1814c818304643e68ea706f228fc4108395098203045a9414386f22a0a0a0c5090089048e12d811f87b2003a07ec24f0be20a8c0a740a18546147c0d185f50e260282001c0031a5903a6001828a81c7000c79d40db8006402200bc5db002d028605085e6819b283c3e28a2c810b17bc31d84a10109030639a878d031e146c85e40539d02014a05ec68d036a020a05cc9811066139a058c63b0baa129405840b784a207ba058c30d17d502ae09b86d8814f196c3e787251f0625b400a8b2a81430a6c699407b944e24ec8af8353026e093c52c83cb001d017e2e58b9680934cb49908a40802b04dca45400980120a141488e2880130a2472c4005a05a32b4a4880cf01d2042c08481071ce2390400a807b009205ac05080031b7e34dc0f2805f1cee15bc6568005035202f41a881230a2239b4235844900121ba435a830b249d00263b286a9085e002420f400583ca423c2db80051f3d0126a48807b002a041c6df8109021640b46568cfb014e1f6c84586ab1eb6012443c8d36809332b467d908b0d5a1bb47388e77209a07a42788e7a802b399ca48810b1ce211b40838dbf02123904074902d00f639dc2b783ff029202ac0b58d371a4a079400a8048815736fc2b78e41195a33ec05387db21161ab437683130171029e7208cad01430ab415c91b31f6637ba04bcd1b0b2d022e4b189350c5e24f2044c11513ce0842043c829137902168c592c322e61ef4146861a810712842f785970b8a21b4304917280e3093c3c84043826201c2008caab12a2025c50d400d8a9e17fc7984003800600343e78042801b003404280b7010a020c12780110e6e000c7fa888b0c86460c32d40838022020c001408580220464001408381061cdc39280a08107072c39b8725010e0224312836d0676218a008c0ab0106004436e800d071608fc6f88f17048d020e0418011088a1cdc7fa84d701b5020e39b8ff500221c9404192b10736222a041c155000500463e68ea70116021439b80030106029c1ca8010814f21bc7fa88ae810b1cdc0588085014e0032045c4450182093c04540c1801e000a045c7370e4a022c050c0cd25623fd4445408b811600341bc88628117000c151815280af444408c40438086) (q (ReplayFast.packedGroup 6 0x4cd4001c09d000601ac4e4837d13c901ae0358003013a024456a8c5f0f9e1c9404e806b002a2a449708a41043a003c12780a081230524001c015000601ac08c87cf0e4a0874007824f0122028604e8a911f062c32048c06b02321f3c3928015043a003c1278091136e3e0c4ec4091802a08740a1806b001e093c08c87cf0e4a0cec7c1862526b62c8a001c06b02321f3c392809d0092459405089a3000602441278597055e21ac44a8f64812328547c18a32800701ac08c87d90e9e0274520922d03ce214c3ea86950e0a0a8c00a81a9001e29440ef824f0122187c30c8299092a0bdc00140a180d604643ea86950f9e1c4415180a1016e04bc00740b780d602dc050c09d00d62a4405089e4816f459408c87d50d2a0a8c69e85f50bce21ac271409d816e2a0c04e806b01c201e42f880fd00d618fc31b8f890d1a07044e4409d813a02dc51940e1816e0274519806b00b617443f440b7802a009404e806b016e038402d8b9d004e26dc5888a1481c301ac04e80b701c23e143ea86950f9e1c4403c824f136e074450a40e1a3064be41e683c300fa03841549138816f0054012809d00d602dc2e291830186093c7618fb30d7a01f41eb83cd0282016a05bc015004a459404e806b1f0a1f143e7824f0efa003c03c895f0b2e047c17a805b0bc205041c1814d144e29644848820813b01ac00a821d001e093c012809d1f0a02dc3e28b23041603c205bc015043a04541058aa4813b0054035821d001e093c2e989f9136e1e444ec406b956e2cdc04e8015016e2df40a28b8926a601aa074cf17002902de1e6805b002a087453183d7166e02dc074802500d503a65c186390be22e2425281930fca22ec427911d22e6448c7df876303d217f418880e9082502de2ea8a0680d70de45af405f8ca62084112812d03b9005602f801501ee01aa03dc49d00b5017e05b933500f619fc079863b00be04f44e487ad0f7a1f044608afc827b01ac05b93350fea01ee1be806b80f602dc00a806a80bf02dc02f813d266a01ec2f88d74827b00542f88a6280bf005405b807b00be19fc5af80f786f22cda02fc015016e01ec02f806b96be2c3499a838080bf017c00a80b70bde02b45be405f8bde02dc99a805f027a2baa02fc0ad016d00560a7801501ee01aa00ac06b00be0de459582a3002a03ca035c2a301e6017c03d89790182005603580150a0e093c03c805a829f03cc02f807b029225e49b68ad5026e4cbc1a9414986fa0de456340f380f6050c548405f87ae18fc02f80ab0cb61f4431b910f1549017e1eb80f3001e093c12c805f01f302ac0a9405f816e23dc02f40f387ae003c12780ab03be053a05bc0b701e601ec548897901f22d7c95580c113ca18fc03d935b07ae2d3207cc07b01e602dc586897915220cb4005805b028a2d341eb818d026e140c8be40f3828602dc07980f786f225b2079c0f30bde0de459183cd13b2016c18984a511f6140c1eb8b2a81e718ec1bc87ad0e9220144ec40b780f603cc1bc8b5a814f02ac07c407b80f640a405b80a702321f3c392839b01ee04544c7811b808a504407840f780ea01ea053c0f7205202dc31f807b014e016c2848f0902c6152c08d81492556073449d4149839a296208dd0ef00f5029e03d839b205202dc31f807b0546046c05340f7a05202dc03d81190fa22f5c43b910f0fce2a9450a938d06de0f6407b814900b601e41df8c0682934e3408c87cd1d4e18fc1fe8f09036617842a5825902be061a05bc0b7013a0dbc03d836310b102de5c48ab7166e0cb44c8807b06860e6c32a8b83026e504464787230bde3a9c5be938d07b2111c0d2836302be334466c8f4d0d921d9405b917f0a06054205bc3630bf610cc793821519e902765038a630be22f5c3468f0d156e4ed459b407ba05201ec57f8383166d01ee03d8a7307062a0a03dc63f20522f5c03d809d0ba627e44e481bd221d01ee05b807b203605242e88151879a016a0a4c63f0292093c05341499f0a1f3c392807900b605040a483830cb105264ae806b15e502de31f80ab07ae0272055c5d102910276007824f0e3a17bc552915f15d501ee03d85f1013a18fc8148bd70f5a1a343e387cf1e1a1db4055805b02a2460c1e683c3049e01f414d80b71d664ac430a894b02ce2a920a8c07b0be240a45eb91fc8157174493385070eaa2bca03dd02917ae027403d8a15144e24ec52c832b191e02ac0ef85d112f6016a03dc63f00f6016c2e8815102824304513893b148a296203dc63f00f6460c1e683c3049e01f414d80b703be1a3478692b1129628541018aa483bf17c42f78a5080f7077c03d85f10eaa2bcc6588afa83bf045450a8aad0a0a430204ec09d029218fc2e8815101f22bec51385092181054608a89591429027604e805b0ba205444a580f912b902761e5895f07a6232c256809c82a340a45eb81df144e0f5c2f885d1001e054457541df8ba240a45eb80f9142a17c41eb800f154a0546127849d05ae080a0a4c3d100b504f61bb8b22819b19ec2d340b792ba289c1018aea80d32ddc555898b04922ca202dc0b72052016c05b806901731764336405b80b62d1c02d8379163901a605b902910b9017e29e80b880b7017c09e85ef019a016c10e8b3f06f22c5202dc05f027a05240668c1f0bde01a400c805a80d316640348b3f160e25cc1c98b430272) (ReplayFast.packedGroup 6 0x12942b88cf30161001603c80d701b2165411a86830036030c002819927560f7422b8888800b006c012823501860014076868306de0e92076c39114ee432c47e93aa800b01c402d85d7003600140db40d980e201e402d85d7002a195c1b480d901d200149058c1105a2103473840e98b2a035a06cc65706d201c403c805b0bae035c2ca8e7681af1fcc06b407980f227341208a92816f0f2c00d40ab87a2029e1cd801a813b141486f87d70f561f3c3c7877d0c2101c603880a7013a14240a8409d814e0f34038805b0ba20272053c00f049e01c405580a7016e14144eb879113ed02de007824f014e02dc15180d90bde132c4e240d9985e029a05bc0a70cbe1f3c3928f8313aa17bc95c40ab87a20f5c007824f014e006c08c87cf0e4a3e0c07c89d4814f029c1eb80a7136618fc2f780ab0e39029e4da80710a0a08642f789b3079a016c97c809d894a490c458854b010b1c04001407180e20e6c04e807102321f3c39287d10c6e029c04280d9135a443c3f389b3132e406c05b40d980e204643e787250efa3bec94a89d6810b01c408c87cf013a021449092c30be2073448f4085813a01c408c87cf0e4a029c04289ad00ea02de1bc89ae810b01c408c87cf0e4a027405386370fa21f9c09b910f13ae26844fb837920360212053c115023624c204ec09d004a029c10e807102321f4431b910f13c20de44ea40a78c6e01c408c87d10d1a17c44cd409d80e2045408c87cf0e4a03c47c1824f00f2003c1eb805b043a05040a689a480e302740388025017101c6038809d016e03a42ac80d912f6003c4cf80a681b3016c06b85d1049e2e52038c09d00e202e41b7901b1a8e003c001824f184e0364074c9ab070626b206cc6370ab20cec786910f1256275409c89f6817304cc4e54071813a4d4c08a80f1043a003c03889fa814f093c05380b912460e3c07c89c6817318dc0e0868c814f26cc49589c5014e0e3c4fb40b78c6e04544d289cb0c8606f43f3409d813a0df47e2409d935e270404e805b01ae17445d2409d80f2093c8af809d11e102865938f831551027e27b800281370a9c06c40818a56000a03ecb3122d62aca021cf831df6093c02140418c1e304a00dc0d70036012c76b804104ba016c2e89165079e145403e8595000901f632b836902f20dbc05c84e68083035c12180350bce01041eb807c8083006c06b804b0102042c069902d00b6174412280350cae131c4618ef10136027c05b81a10716010204dd3830bc1006e1eb801a80733cac407943b04ea0974068836f11c5006e06b8039096a165402d801b17da0d1a00dc05b01ae00e425a91650b2a0f2400d808d068d006e1e4801b098a4464946875f02fe1e8427d408d9de216d4422403981ae16541e483db0cae016c01c916501d2116426384d91dca17441b48ef1014239da01cc53d01ae16541e483db1e2e016c1c58c270d0608d43e988cb231e4ad401c819122ca12e422c8111048a09042e8839f10162f1c0b68ef1187a023404d840706962f82074d16500fa090c22c40d781da000c007895f01d208748c1863700b603bc7c287d10392460c4af805b01da000c07780e901e6050406b804481e7257c012837d26d903be28386971a7103b6007859701b210f4074821d178a092c266923727062062074d18312be18dc07480ef0cbe1f3c3e8877d01e6000c5e681c90c86430407640f38b2e003c497839281df016c4af850701d2460c31b8f850fa207246af80ed870628c2074c05b12be003c074850701da0502074c05b12be003c8b28597023e0f1c07491830cbe1f3c3be8003179a003c058804501db406c19f40e98726036491b82a70b5200dc2c986b3025650c2070c5390005028602d809f0141037e0338a0c8163035c001409f80b6027c058814112be403406984c5000a05cc0bc91191df208ea05cc673074902c6058809f0cae02de1b480048163165c28a87ed201a034c061809f0d0625f44658005111214d40b983b720861f24631409f8ba2016a020c17302f205ec2e88d091b9e35246648041036203b40f2811702fa083c37586e90d861aa409d8183013d02865ec8927080a1044605409d802a2a4a024c6351dca0cdc3af88e8802b06542dd4003816e012400180a115aa027402d801501622d6c33f881326961f042a584930c8e2d74a2088c70be22902058c0b7009200542b3809d017212d410e8a4100b627940588a908173027402d8003016e0124074818d0a0612940508ad513ca175474685d916ba098c13c8e22816f40a400140a1800640a40248003266a2d6c1b280b716ba193c04e805b002a12940508f1702be063428181d70bee39bc2a580df1cf102de05c80028093050c1be80490c76000c00a80b7144e087457585ef0f5a1ef4005805b01f6272205bc003002a17c405b867f2696204c3e084930a96272457e85cb1e1502de0018afb0016016c05889c880d7172402d404980064cd40358049013a016c00a821d016e2de431d8a050626175499240b7813a016c00a821d096a2d9c0018365002a087400180a10bb202dc5bd8145166902de31d838b0bee22ec73985ef286627e41898e3c81433bdc001404987162984001801506ca3c5c77b8049063e02fc71f40918c76239a035c06b0121027600580028123024433680028123000c2ef805b06f203bc05889d880d7)))) (q (q (ReplayFast.packedGroup 6 0x2aa0bec0e902f70e0c05d4167823e0e0c06b4005800a51a203ec00500f901a6002806882c700140e24153800a342a008c0050021022e002808a815f00140574087800a021a065c0050195032600280c8812b001404a4151800a20920a7c005039d05360028c8a8293001452b4143800a34a20a0c00512a504f60028d12827700149b24135800a52da099c005276504be0028884825b00142864129800a2c4a093c00516c5048e0028b76823f0014578411b800a2aaa08cc00516a1045e0028b7e81fb001449a40fb800a262a07cc005132503de002893c81eb001454b40f3800a2a22077c00514f103b60028ab281d3001457c40e5800a282a071c00514bd037e0028a6481b7001452140d9800a2c0a06bc005165103360028a38818b001456640bb800a2cc205bc00512fd02ae0028970814f00144ee40a1800a27f204ec005143501fe00289a880e700144a84071800a26f2031c00513d5017600289ce80af00144b14043800a280a017c0051319009e2e6931280371a343ef8f0d0e6a010a007c363024d00369b58002800b006c007800d0156031408c87d50d2a0014558809d1502015c10e8aa303a617dc936837925ce1fe42a580c1092608bc08a400f8156003402b801b043a003c127800500e202743e28b2f005e03c40129223004e0302017c005013a3e143ea8695001a015c00d821d001e093c3e28b211cba2cba006c02f001a04643e7801b00ae0874012805d193e17bc889405d801a04643e7872500ae006c10e800f049e009411682cd0a820dcc32b8f7b1a9d00be00681190f9e006c3928057043a003c12781a705460964091916500e6000c11b854b1e6217d49e48622801b006c0178057004a0e2c31f821d001e093c0d480710ba6461403f82c100ba003408a85050df233ba006c02f0c7e01c48c2805700360874007824f00fe0b0405085d30faa1c14149830901ea1f3439786950f9e1c940128f8301e2018c1959279069a04d40f8800d01c502863e787250036015c10e800f049e0014050407f800a18fc03891850faa1a543e787250ba6006c0178057004a0874007824f00fe028605085ef2586006c02b802509ae00144a0811500e604a4001407f84c6018c7c180cd14dd018e0788e5d158500be00d800500ae087400780710cae08b41b482c5005e018c2f086fc80c70ff4017807100c6173c00d8057043a003c32b83691f0a1f54382822d059a0b1412782ad03520c4c14c87e1193500be00d800500ae087400787090cae0da4000807100c6098c2e7824f005e1f1455f4063800a3df2013c31301c9006e02b8063004a001406b81b51f0a1f3c3c7872500fe21c40018ae9085a093c00d80a71f06492401340a7a49203c200dc05700c6009400280d7036a3e143e68ea70f9e1c9403f88710006006c05b8045017617dc9744063803600140388a2b260e3df200dc01b07b2001400d82f504d245942e68f6480af018c053805680c70f4402bc06300ae01c406c863f001e093c31b918503461f3c3928f83068204dc8878b2081b30014031800f049e015c31b89331f0a1f3c3e887251f06443c4b4409d8ba601c2031c3cd000a195c2f0807100b6175c02b80630b2e0f5c1278f850f9e1c940e6806e80f31534042405780f204643e68ea70f9e1cdc03180050cae4594091809d06de01fc12c938d0ec22fec60383290112078414d80571552251c53f921106da152c0c4818f1076000a04ec063000a01fc32b916500f204643e88637271a301c044910f193d02268b283bf037d01e6002809d001e093c4a1807101b2000c06d820714fe2a1c53485cf110e01e43ea87050f461a5414a926d062a0c241f2808881b70274002894301b601c206cc09d000a250c03880d901b70e0c9ad8a6e81b3018c002809d001e3a040388657040e29fc54380010b9e221c1b487d506de1a546a380cd9cba045204ec09d000a0e4a04ec0b700c60014038865704f2027480d807f06d2093c000819706f2081a04ec003016e00140388115013a253c4a48073110d027608a80b700060274062ca7107062a02037d2b11f060312031c06301ae03341c580710ba600147c287d50d2a1f3c38887d10c6e01fc1c983d7049e000c0e581d100e62864013926d0a7e152c06f406381ae03341c580710ba600147c287d50d2a1e8c38287cf0e4a1c4403f8393049e000c3e281d122be0cec3148a370ba649b42fb85a303ea1544037806304c20e243a080db062a0a647f4861c81af18fc03885d31f0a1f5434a87cf0e22003c12780d70f8a07449ad8a2e81af01c42e982c2819b01c42e980051f0a1f3c38887d50d2a01fc12781d10fb21d3c06685ef01ae136c48d8939245a0c4c93685f7100a08142a5861d14a6124c2c340d780e2174c0028f850f9e1c443ea869500fe093c0e88393079a0f5c00180710ba6016c0778a3f06f228c2066d19500e102262a880cd0aa63a0a03cc5cf04c63e944434005a2ca001400f8079001e0224a4693e720b1022603c800522ca18cc04485cd01630fdc8924089801e093c08c87cf0e4a18dc091819b0f5901e61ec800522ca4e3403c8c7b104200dc0af836080f316548b28900803704643e78725001e093c0cd9112802b459444f400580f2006c00a80e9018606e403c800500e2016c2eb801b0282197c3eb87ab0f9e1c9406b824f0112) (q (ReplayFast.packedGroup 6 0x4a340a7806b012e2e9c66481df03ca330c83a8cb680530f5c03f812102aa3c5c04d84e502620f4402784b50282051ca10802907921234047404f80fe0ca40aa804f02620e6c11f813d1dce03bc1be80f480ff01fc04d948d098a0f441e49401011a13fca2b81b5097e1c6a03fc155009e3c5c27286850c0619e2027c155098a03540aa809302f205dc272813f07a20e2c78b809b0736131426b8631284202d42b3868312fa3bd40da855f009e124c41f8bcf00fe2ed48f488a505da04b41a5878704fe0f045f140b581360554a108029091a0f4427283c9027e051c78b8131096a0504047c08f006e092c05a91bd027a061c06587e502c6046c0f9809c812713940aa83c9027e051c1e88f17013604c408e815b284200a4246809302ea339c047803704960644a7981968127026c0aa815b284200a424683d109ca047409f8147030a087c11883c9011e024a0adc155098a035208ec23512fa0e9c2d68184816b006466d409b87ae05b478b809b07b6056c8b2811d079200dc26286511e4a05ac00c816902620f440aa858d016a0dd40cb88cb09262f3c900807e832f04f40f78141032e058c6bf81ad1b75056e0aa8d1681370554262809b01ab4a3468b409b898a0f5c1ed839b22ca04741e480370c623c5c348815502da05a406a809b027503560aa83d703de3c5c05a83d10282061c0b5816901aa044c182813d2306448a06ac15522ca0f6c1e4811d02ba024e01b824b0bce218468b408f811e024c06a41558c9a40a40cd87c10bb219d40ad81550b2e2edc8bb419b898a3c541eb83d10c9a06ac8809463079204fca00816d204a3bdc33a8595033640a40d5839b07921314880864d07a250040b68ef723fe16540b5831f24024eea0d5c4c51e2a0f5c1e8864d0ce619dc77183db079216540fc8159033631bc432948f25a9066e8ba8691006d035606a8f9c832f050425a8ca8832b07c408b414b815604dc05d4127a0e614640c7802e824b17bc06b40c9819217bc2a380d702330de408c40c98a82068c2a292130fbe065c261812501ea04a4093832d23164b04064862d049e075c322814a824b068c2a0854524261f7c09281971d4e04ec1bc916501e24b040ca81d6832f15140994151833604520a5c7f3029d04962a081a30a9a03c41bc81268207074c03d861e81931f943ca862104ed031e328875a816706cc0e081cc815f075c9604003825e000c0dc81bd1005025e09e81f4810f301c04b406d86de0b62033c02511f240a403380af00da05ea033c0670d0608d460a88f9205201b4012802f02620d8c8d5896b0b1a339c5f84075831a3bd2036c06700da1a0c11a8c1500ea021c81488f9004a0d8c0578137032d021e11a8025026246ac22680b280eb23e401280672052021c3418235182a01b40a8807301f602ac128854880db40a4009836f0d0608d40368305074901b60369029004a406c09b80fb0bde18e4346406d826e3c34033902911f200940438131018e093c19c87f3029e172c0368075015d01b6399870304c6192414b834d00da052c8eb40c79f0602aa033c8f9004a40a40988067018e0d8c05783830155031e11a868312d6031c33b9444818f1a0ca4983a880cf009411a813100ce46ac4b5902d01671634670406791f200948148087046a04c43418363015e019c06381ab01660dbc77a816f031a4c3c5f78f0306de06943f190a7020614ba059c8f9004a40a404381d32426054409e830d019202cc09241ab846a04c4341853f1112459411084570ab612aa063c59500cf009447c902906c602bc909929100ce406c009813725624dc40914067a522019c01288f92052021c0e9823502a242ac761830d20b21a0c29f88890b120e64063944b0e4d04960fb912280cf23e40129029010e074c11a81311b4206ac0d88d6118fe40b48eb81fd024a495c5da81b500cd021e04380fc83ef01ec08d41f5905a00420f8d1c901bd01fe050807f00e2525407e41ef87a22f420f6c1c901c22f140e680810062512a0f4c0150c36187c2fa85c518e5016e1ff805a83cf100c02d41e5880e016a0f1c40500b50786252805a83bf103402d41dd8822016a0ebc50300b5074e2ea805a83a314442b241cf8a223ca20d2c5110349000e2968002839b14c400141cb8a66000a0e4c43d0005071621f800283831104001419d833a000a0dfc51d000506f62b080028373158c00141b58aae000a0d9c4d30005069e26a8002834714ec00141998a6e000a0c6c535000504be2668002811b023463740c9855a032204dc6830745007e00f89648027063407980130a6a3bd40d040138136046c0d180ed242603cc00a812f022a004c0398db100b612840cc801f029e23bc2e580708027068c0c6809b023603cc0cc801501da484c08a87ad0fe2069c2a5855d242244a4009814e834f4e4c216887c834703cc1cd8198831b000c0c6811501e60e0c07780750341026e1ec821d034604540c680030a7210f404d839308721d0c0958c768347068c0794015802a03ca0d1d01b03430de407a40798a9601e20cdc4a1023506360cb80ef073606320cbc38301e5063690980ed098603cc288818d043a046c10b819703330e0c0774197a1fa016c097871e832b48440c9c01f029d0636079854d00e61fbc00ac38306f217bc07780f502363c9c00a41878c7600445c7418386f2) (ReplayFast.packedGroup 6 0x6e00f801b005e04d4006916b025100be00d8183003e18ec00686710e5a04cc09b929f0fc9007e00f80f4803700bc04a8039242600cc00d813b0192003475c91650d0a011405d87ad0fe2013c0a792110a9608a40af9269074e0154300875a809f42d434a8373019208b405383130206176c1e187f3051e030c166805e808b0de401940398066006c1bc80d6806700bc00680db025203d48b5813101923ae4342865d0312430c14d822c805f00bc07a807f025100be09d801f00360de406b863b001a0c3c1bc91650f5a1ef4053810311ce064a00fc37901e5006e00f81a1003e006c017818b06f2018a017c37901b5006e909801f001a006c009401f843a04a4066830f01e6029c1e681d3008d00561c180e88023072404285eb178a017438d400da2ca011401c801500220f64006801f005e00dc9c683cd0ace075c0bd9300805f00cc044401f87b2159c1e68c7703ae18cc05d8383260202c4410401d87b201d200ac00d007201148b285ef0246075c00f81250706047c9c6865502be005400e812f224a18d41f68333010d0076196829d0a9a03ec0a68119044e1fc41b1872524f60602006c039008a159c8b285ef005e048c006854d26462f340a0877b1d4e007c0a6400d8bde00bc0278039008a159c8b28069001a050400f83d5024a0e0c08f938d04d21734603801d006d01a609785ef07664424047400d809e00bc01c91650bde01b4603800d00d101b603685ef005e00e402780450ace45942cb81250142049409785ef0bca02040e5889b034616341c19107023d02862cb812f038a028483683832212047a050c019003e12d486782df0bc63a3a036c02f0072013c022856722ca17dc303814f003e12d433d8e8a809f00bc01c80450ace45942f78019037a06e402781bf0382334c33c8685100201b415280e7045601a2036c06d180e4e34047c1250706047a027c12f0a9617bc0178123007201142b391650bca17ac38d81250bea0a6c00f928d02820ca42b887a70f4a1cdc753836d0cfa00540c4917f039a068c027402f807245941ec8011005e01d607081c90bca023c1e38037034e04ac04086350922031a017c039002a087402280a1005e02ec0a5881e805f00e410e8045015600bc39e879500e900be01c801107b200bc10a80b3271a05f2059c045014202ac96e402f808a02840558039002a08742f5829b217a063c96e802e8157028401c8015043a011421685eb053602ac39e90bd031e144c991802e8157028402287ab04bd02860228097879a078203ac54d024d01ae7c1814b0681004600c8010807301142b385f1027a01ac01c801480d70f344f440398be20334196813d00720abc127833b0e463a9c0a78045027a2ba432285f700d648440e4856d063100e62f880e3027a01142b383cd13d200e413981c9178a17ac02ec24b00b901ae03c9214808b17c4022806b01be00942f8809480d717bc10e806b024a4d4c08c4045802a025c055836f22ca01d453b80a1008901d604b80ab0bde048c03580fb00ea04e406b40ab8be202aa04bc5f1012e02ae09e80e3002a03dc0668139013704bc0f64097802a459404d8133012e028607c80f10127024c09c80e0813717bc08c8124812f459404b81330a7e026c0558379016d004612c82a70021026e8b28093014231f42f5809b180e0f3486788be81430a9c8b2809307b20f1c01b809b8986084c9c680c4812f14fc1ec81c90ab617942f582a7011e025c2bc81b3006d025e29f81a7033a020468680a50669024e1ec941102721c8c0e487350bd60a6c15390bd0312023e05981cd034e00da045c0f7031603f203fc18b00c501ae2f7811680bb04bc9464055825e06d48e7404f824604dc07d403983c2037a014c1e10229004616f845f0bd5001e02a859700ba001c01483c907b644040cc8f1700aa05541e8918f07ae050425a839b00220ab412c803902ba05645da804f0dde363c74885131d1100e63dc8d4506d200e4712806b19ce2ef40bf406b8716330c03581c31b9101ae28a8397184639548518e948023017400380292202066478b805502aa0f448c783d7028212d41cd84c5237a330c85588df00224a340a781a5011606bc6c7405d80ba01541e8815500d6053c46f948c80bb459401483c9220206648c783d102aa1314603806b02b2053c32887c907f213ec0e880cf0471001e01481551e2e01541e8918f07ae050425a839b1a0a01fc68181e319fa1e0c676808f1dae33c41438007002602842e1805c800f339c0a18006811f01542cb407f975e340c0ee8d0480ab00a4880859500aa0f5c0aa839b02cd015604785c500aa01fc0aa83d10052463c1eb81410bde024c08a863b032a448c1828400812705541e880290a8a463c1eb8141096a024c00984010c760582049c1870105023e0aa80290a8a463c1eb807301f603e4046c63b010501fe33b85450ce60f5c1ed8be5290a0e9202ac155005215148c783d7073601fc5d8805480ff01cc07d805701f218ec05e405580520f442a2805500fe16343dc407f82aa0e6c1b4405580520e6c0aa918f07a20f5c0a084b506d232a46bf81af19ed013e53a8ee903a100a601480551e2e0f5c09f83c9009e006411e404f898a0f4401480550b2a237c7d9804f201a03449468bfe809f00a42ca84c502aa0f4478b83d70792237c95a824f0262))) (q (ReplayFast.packedGroup 6 0x2d2006c00d02be008a006c0b5000216cc13440018142004c05a807500020114a48804d01a6000c5cd81590dde02cc3ad4001816a004c012859524020044018802708c6055c00080151c7e37b4655800f00c201e40064015804a001c05a85952402004c0188011004e118c0ab89750b8a00542fa91730be202fc4d240158026009405a859524020044013803108ae1792008c0b5092600ac01681df002a004444d8040805b398c44d8302804b022c00980b7014202c4013802d01660092016c0b7005900c60e384b5004d00b60848ed7205a02ea015c05b03ce303a012c025181e079c8198e62804b077c02d903318150086041808b0b0e343c0108083008602f2010c0830b0e18cc3188cd500a9004601381df1801000e0088003004200c40448035005a1734012835b1e450096055807d0075000e018805f002200cc0b98031010200ac085800301a600d41fd8b9b111202340c684bf004900ce045802b80620214059801100620214003810901a209ec2ca809f00561d2a018c0b50022034c01a817300620fec023808300fe2e6a018c0b500220224018800702f203fc00180cf00e6021c03b819f00ee0264015849e802b077c02d8c0a8023004401980d10b2e090c5ff401180660044069803500fa00541fd803b82be2e6a00ac0150023034c01980110042000c003930f007602a40db80850cf211743ad403b843a028c02b8112802300f401980d1004200c413d80cf00060444082800700ea00443398675010a06dc0ed81cf025e012401d4011807a12d400880a908c219e2008c031019e034c01a803307f601d401e8b9b011605b425a81050006075475d81cf002100f60038083000600f4258930e807b2224987403b813e029c00d81d7114900ce02f8073007649bc03980070c6600cc0188003101e170412684ed1a7605fa019c00300e600cc09780cf0062073a019c633010e19d433981d903b6028c4054003800600d40698101021e3bc401e8c9d07f6011c0868107000e16e401785971dca13b433a822311be4ee4019803f00560022019c033005700ac0eb801a807b00f406980350006017c1fd403d806a034c0018ef107f616fc03285ba80070164087810101a603440238003007a0274302403d800e19cc2cb930f007a119a02cc23300be165403a8b9b02be041c087810d01a209ec0b89201004e00fe0f080b8807b016403a803d007e1bba001c66d0005003e00781ea817b03ac001402b8056000a05dc00f16e502de0078a3c816b3bdc00140b39732000a058c00f037502ae4f680028153003c30140a7801e4dea052c00f0de502861af8002813f003c9dd4099801e026204ec8510005026e0078f7c812f003c5154095801e45c2047d44100050236a1f800281174094001408986ca000a043c667000502163328002810719fc00140818cc6000a03fc661000501f6327800280eb193400140738c96000a038c00f12a901b60078ad080d7003c4544069801e2242033c00f0181018e0078b4e80bf1764001405d801e287a02bc00f063d0156335800280a3003c56b404f801e2afa023cee3000501160018ed501a6176483640438f82000a01cc00f0bde1bca005c00b000500ce7288e231842350c67c8bdc805f50a40014029801e35449b1402780063bdc00185df00062e645f68e6f1cc20794606902d1cde078c0f28c0d19525244738908d1c7a034466f8e73177609546a58000804b000c33f87c10bca156c38d8485099d007e2f78102800b074c2f78004802f005c00dc00f067d005e001800b06ca057c5cc85770709005699a8002802740e4001400fa052000a006c1e12429001603d91e08007001c0028003013a01c41869213001a239c3d6814f0f7a1944007801303d20f340144013801e00140019213001a1eb43de809d00e2239c0a7830d02360544081861b0bea2b12007c01b004a006c0338003000a0274909807111ce053c00686710dca1eb43de868d0efe03cc0768073001e046c9f6809a801f0c3408180dd013d001600980038006003c0a58038800718ec006832d000619c4396833d001e006c03380048007005400180e30316010a00ac003001e00bc0454003801e18ec00686710e5a01ac1278003011a003c07d832d001a323c0914003801e18ec00686710e5a01ac00d80030bce0a6c8618189002a201c070812f0392073200ac36f049e45d400f4003801e18ec00686710e5a01ac127801b06de1eb43de85f500060b6418280970c35000e00d836f001e18ec00686710e5a01ac12791750ace0a6c18090c3031200545fe801701a6000c403801f87b2007a001c0e10005007e1c18057078e009a00bc36f22ea20045d54015860217d4007863b001a19c4396806b049e12443ab82a7002a0c148c191ba802b006c1b79175001a0b8405280a901ce05740dc8c3b0d1202bc00a400f803e005c00d9353007204c4113890701ae03c400d800f0c7602f4062401f807204c400f801b002e4d4c10e8032803f006c113801e806700cc1c18145023d00e600685b100f9005e01c801b00ce18ec022804f019a0c3402888e7008e03140a781d306c6005a027c045001a062c8c580e301be093c0a285970292054c9608010808b18ec006804301ca029c8c5824f010605241e680af002100e631d800d019500ce1c180d8805f00345cf401f801e) (q (ReplayFast.packedGroup 4 0x15040d180af00a10046001821d00160dcc2cc834304c6014c0478011096a388c2ca816f17ee07945f68e188013003c00c8009000a001c03385f70006171413186490686026400b813711b61ecc8bd80148033001c00080090036001403380030b8a002c009800d0bee005c3de87f12422152c00e81d700a2008400c84930c2e3abc01c401d800e01a4033813702ca17bc0368093009d006e002800d00e1001600780130012006c006863b0132087400580050149006e004800f00160c4c00b87490f7a201400f80010026003405380ad0149005e00381a9002e04dc392877d252900562d2862709b9004e007800d0012004c0488a1c8027004c2fb80090c76000c2e2800d12060172009c0090c5e0d0c04b40018002000a007c00d013d000e003802f0b2e003404f80a70036003c02b8002801f00340178009013e029c007863b0b2e087405285ef0942004c04d85cb11dd003e003802f001218ec2cb824f001a01bc395872d0e4a1e0433887490bde17c404f80a70036025c04c80a5100a04dc9f4800f27da0072004c00d0051000e9989177215601d4005800303ae09940044013800e096c006809d0766002c1ee401183c201ec031400f812a01aa000c085000100360448000800740348bb8ec32156012c001803680030034000943b1862) (ReplayFast.packedGroup 1 0x34001805f01360034000801300123ae4003800f001600140098009043a004403680670bde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36656 : (runProg 6 (evenMask 217) (s36656,get4 s36656 0) p36656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h56 h63 h64 h76 h84 h90 h93 h98 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4060 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R Z5152 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,(R Z6829 u28 28),Z1824,Z1824⟩,⟨(R u117 Z2863 117),Z7581,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4306 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z973,(R (R Z5330 u90 90) u93 93),Z973,Z973⟩,⟨(R u71 Z2010 71),Z6960,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),Z7825,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4558,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5489,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2241 107),Z7155,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3505⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4991,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5745,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2495,(R (R Z7358 u28 28) u108 108),Z2495,Z2495⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4126 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z791 76),Z5210,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1854,(R Z6874 u108 108),Z1854,Z1854⟩,⟨(R u57 Z2939 57),(R Z7619 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R Z1047 u53 53),(R Z5361 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u56 Z2044 56),(R Z6988 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R (R Z4905 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5532 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2330,(R Z7217 u28 28),Z2330,Z2330⟩,Z3550⟩,⟨⟨Z647,(R Z5063 u84 84),Z647,Z647⟩,⟨(R Z1654 u95 95),Z6724,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2632,Z7409,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4183 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z6897 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4403 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1101 u30 30),(R Z5419 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z7028,Z2083,Z2083⟩,Z3413⟩,⟨⟨Z473,(R (R Z4938 u90 90) u93 93),Z473,Z473⟩,⟨(R (R Z1314 u28 28) u30 30),Z5588,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z7279 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨Z681,(R Z5089 u84 84),Z681,Z681⟩,⟨(R u98 Z1740 98),Z6764,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2663 u113 113),(R Z7470 u108 108),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4258 u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z5285,Z924,Z924⟩,⟨(R u98 Z1961 98),Z6925,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z3104,(R Z7749 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z330 71),Z4451,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),Z5446,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u98 Z2167 98),(R Z7072 u28 28),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3455⟩,⟨⟨Z531,Z4961,Z531,Z531⟩,⟨(R Z1393 u95 95),Z5633,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u107 Z2438 107),Z7318,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3656⟩,⟨⟨Z705,(R Z5116 u84 84),Z705,Z705⟩,⟨Z1771,Z6791,Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4067 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,(R Z5173 u84 84),Z762,Z762⟩,⟨Z1828,Z6838,Z1828,Z1828⟩,⟨(R u56 Z2882 56),Z7587,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4314 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,(R (R Z5338 u90 90) u93 93),Z980,Z980⟩,⟨(R u71 Z2018 71),Z6966,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7835,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),Z4582,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1189 56),(R Z5510 u93 93),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2259,(R Z7168 u108 108),Z2259,Z2259⟩,Z3519⟩,⟨⟨Z599,Z5004,Z599,Z599⟩,⟨(R u31 Z1574 31),Z5821,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2503 u108 108),(R Z7384 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4131 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z5215,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1863,(R Z6879 u108 108),Z1863,Z1863⟩,⟨(R u57 Z2946 57),(R Z7628 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R Z4372 u93 93),Z292,Z292⟩,⟨(R u117 Z1062 117),(R Z5368 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2052,(R Z6996 u28 28),Z2052,Z2052⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R Z4909 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5540 u93 93),Z1235,Z1235⟩,⟨Z2339,(R Z7234 u108 108),Z2339,Z2339⟩,Z3568⟩,⟨⟨Z652,(R Z5071 u84 84),Z652,Z652⟩,⟨Z1658,Z6732,Z1658,Z1658⟩,⟨Z2644,Z7421,Z2644,Z2644⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4199 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z5250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z6903,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7715,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4421,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5424 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z7032 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3424⟩,⟨⟨(R Z491 u90 90),(R Z4942 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u31 Z1358 31),Z5596,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2396,(R Z7288 u108 108),Z2396,Z2396⟩,Z3615⟩,⟨⟨Z687,(R Z5094 u84 84),Z687,Z687⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z6769 u28 28),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u56 Z2672 56),Z7481,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R (R Z5313 u90 90) u93 93),Z940,Z940⟩,⟨Z1977,Z6929,Z1977,Z1977⟩,⟨(R Z3119 u122 122),(R Z7753 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z334,Z4470,Z334,Z334⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5454,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u107 Z2226 107),(R Z7091 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3470⟩,⟨⟨(R u76 Z573 76),(R Z4968 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5656,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2459,(R Z7333 u28 28),Z2459,Z2459⟩,Z3672⟩,⟨⟨(R u7 Z714 7),(R Z5122 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),(R Z6796 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7524 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4082,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R Z5197 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1838,(R Z6846 u28 28),Z1838,Z1838⟩,⟨(R u56 Z2891 56),(R (R Z7593 u28 28) u108 108),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4320,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R Z5344 u90 90),Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z6972 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,Z7846,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1198 56),(R Z5516 u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2295,Z7181,Z2295,Z2295⟩,Z3528⟩,⟨⟨Z620,Z5034,Z620,Z620⟩,⟨Z1643,Z6713,Z1643,Z1643⟩,⟨(R u57 Z2521 57),Z7391,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),(R Z5225 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1894 u53 53),Z6887,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2957 121),(R Z7650 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,(R Z4382 u93 93),Z296,Z296⟩,⟨Z1079,(R Z5377 u90 90),Z1079,Z1079⟩,⟨Z2071,Z7017,Z2071,Z2071⟩,Z3380⟩,⟨⟨Z440,(R Z4914 u84 84),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5549 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u125 125),Z7247,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3574⟩,⟨⟨Z663,(R (R Z5076 u84 84) u90 90),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z6744 u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2648,Z7439,Z2648,Z2648⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z875,Z5260,Z875,Z875⟩,⟨(R Z1948 u46 46),Z6911,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7723 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4430,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1113,Z5432,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3430⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4950 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨(R u63 Z2415 63),(R Z7297 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3620⟩,⟨⟨Z693,(R (R Z5102 u84 84) u93 93),Z693,Z693⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6777,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u56 Z2683 56),(R Z7485 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3860⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4274 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R Z5317 u90 90),Z958,Z958⟩,⟨(R u7 Z1987 7),Z6933,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7761 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4495,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5462,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2233 107),Z7123,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3475⟩,⟨⟨(R u76 Z578 76),(R Z4977 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1542 126),Z5691,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7340,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5131 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1794,Z6807,Z1794,Z1794⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7547,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z784 u12 12),(R Z5203 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 Z1847 98),(R Z6865 u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7613,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z268,Z4324,Z268,Z268⟩,⟨(R Z996 u28 28),(R Z5352 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u56 Z2038 56),Z6981,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3341⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5524 u93 93),Z1210,Z1210⟩,⟨(R (R Z2319 u46 46) u61 61),Z7203,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z629,(R (R Z5059 u84 84) u93 93),Z629,Z629⟩,⟨Z1650,Z6718,Z1650,Z1650⟩,⟨Z2613,Z7396,Z2613,Z2613⟩,Z3750⟩⟩,⟨⟨⟨Z35,(R Z4170 u84 84),Z35,Z35⟩,⟨Z811,(R Z5233 u93 93),Z811,Z811⟩,⟨Z1902,(R Z6891 u28 28),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4394 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5398 u90 90),Z1088,Z1088⟩,⟨(R Z2079 u120 120),(R Z7023 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3386⟩,⟨⟨Z460,Z4926,Z460,Z460⟩,⟨Z1296,(R Z5567 u93 93),Z1296,Z1296⟩,⟨(R u126 Z2382 126),Z7273,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5081 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z7447 u28 28),Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4235,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u114 Z897 114),Z5269,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1952,Z6919,Z1952,Z1952⟩,⟨(R Z3092 u64 64),(R Z7728 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4441,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),Z5438,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z7058 u28 28),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,Z3446⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4955,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1389 u95 95),Z5615,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2429,(R Z7310 u28 28),Z2429,Z2429⟩,Z3647⟩,⟨⟨Z701,(R (R Z5107 u84 84) u93 93),Z701,Z701⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z6783 u28 28),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u114 Z2694 114),Z7494,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3864⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4286 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R Z5325 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6945,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z7765 u28 28) u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4526,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z7133 u28 28) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3498⟩,⟨⟨(R u76 Z586 76),Z4983,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5725,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2482,(R Z7349 u108 108),Z2482,Z2482⟩,Z3696⟩,⟨⟨(R u71 Z736 71),(R Z5140 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1808 107),(R Z6814 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2832 56),(R Z7557 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4062,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z754 u95 95),(R Z5155 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1825,Z6832,Z1825,Z1825⟩,⟨(R u117 Z2864 117),Z7583,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z194,(R Z4307 u90 90),Z194,Z194⟩,⟨Z974,(R (R Z5332 u90 90) u93 93),Z974,Z974⟩,⟨(R u71 Z2012 71),(R Z6961 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),(R Z7827 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,(R Z7163 u108 108),Z2253,Z2253⟩,Z3510⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4995,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5766,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2500,(R Z7359 u28 28),Z2500,Z2500⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4127 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z794,Z5211,Z794,Z794⟩,⟨(R u98 Z1856 98),Z6876,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u57 Z2940 57),(R Z7623 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,Z4362,Z288,Z288⟩,⟨(R Z1049 u53 53),(R Z5363 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2046 56),Z6989,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R Z4906 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R Z5534 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2332,Z7220,Z2332,Z2332⟩,Z3563⟩,⟨⟨(R Z649 u93 93),(R Z5065 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1655 u95 95),Z6725,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2634,Z7412,Z2634,Z2634⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4191 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,Z6898,Z1919,Z1919⟩,⟨(R u57 Z3022 57),(R Z7696 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4414 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1102 u30 30),(R Z5420 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),Z7029,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨(R u76 Z477 76),(R Z4939 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z5590,Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R Z7283 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3611⟩,⟨⟨Z683,(R Z5090 u84 84),Z683,Z683⟩,⟨(R u114 (R u98 Z1741 98) 114),Z6765,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R Z2665 u113 113),Z7472,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4259 u90 90) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z5290,Z926,Z926⟩,⟨(R u98 Z1963 98),Z6926,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3106,(R (R Z7750 u28 28) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z331 71),Z4462,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨(R u98 Z2171 98),(R Z7078 u108 108),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3456⟩,⟨⟨(R u107 Z532 107),Z4964,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u76 Z1426 76),Z5636,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2440 107),(R Z7322 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3658⟩,⟨⟨(R u7 Z707 7),(R Z5117 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),Z6793,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2761 117),Z7515,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4068 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,(R Z5176 u84 84),Z773,Z773⟩,⟨Z1835,(R Z6841 u28 28),Z1835,Z1835⟩,⟨(R u56 Z2884 56),(R Z7590 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R Z5340 u90 90),Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z6967 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z7843 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z367 71),Z4583,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1191 56),(R Z5511 u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7169 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3521⟩,⟨⟨Z603,Z5010,Z603,Z603⟩,⟨Z1606,Z5830,Z1606,Z1606⟩,⟨Z2504,(R Z7388 u108 108),Z2504,Z2504⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4135 u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,(R Z5222 u93 93),Z798,Z798⟩,⟨(R Z1869 u108 108),Z6884,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7639 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R Z4374 u93 93),Z293,Z293⟩,⟨(R Z1070 u93 93),(R Z5371 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2058,(R (R Z6997 u28 28) u108 108),Z2058,Z2058⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R Z4910 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5543 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u125 125),Z7241,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3569⟩,⟨⟨Z653,(R (R Z5073 u84 84) u90 90),Z653,Z653⟩,⟨Z1659,Z6733,Z1659,Z1659⟩,⟨Z2645,(R Z7424 u28 28),Z2645,Z2645⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4203,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5251,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1934,Z6905,Z1934,Z1934⟩,⟨(R u121 Z3046 121),Z7716,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4422,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1107,(R Z5426 u93 93),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z7033 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425⟩,⟨⟨Z493,(R Z4944 u90 90),Z493,Z493⟩,⟨(R u31 Z1360 31),Z5598,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2401,(R Z7289 u108 108),Z2401,Z2401⟩,Z3616⟩,⟨⟨Z689,(R Z5095 u84 84),Z689,Z689⟩,⟨(R u98 Z1749 98),Z6772,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u56 Z2673 56),Z7482,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R Z5314 u90 90),Z942,Z942⟩,⟨(R u7 Z1981 7),Z6930,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7755 u28 28) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4485,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2228 107),(R Z7097 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3471⟩,⟨⟨(R u76 Z574 76),(R Z4969 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1461 31),Z5661,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2461,Z7337,Z2461,Z2461⟩,Z3674⟩,⟨⟨(R u7 Z716 7),(R Z5125 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z6799,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7526 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z781 u12 12),(R Z5198 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1839 u34 34),(R Z6847 u28 28),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u56 Z2894 56),(R Z7594 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4321,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z992 u28 28),(R Z5345 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2030,Z6976,Z2030,Z2030⟩,⟨Z3331,Z7847,Z3331,Z3331⟩⟩,⟨⟨Z386,Z4655,Z386,Z386⟩,⟨(R u56 Z1200 56),(R Z5519 u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2310,(R Z7184 u108 108),Z2310,Z2310⟩,Z3530⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨Z1644,Z6715,Z1644,Z1644⟩,⟨(R u57 Z2522 57),(R Z7392 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),(R Z5227 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1895 u53 53),Z6888,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2963 121),(R Z7674 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R Z4383 u93 93),Z297,Z297⟩,⟨Z1080,(R Z5380 u90 90),Z1080,Z1080⟩,⟨Z2074,(R Z7018 u108 108),Z2074,Z2074⟩,Z3382⟩,⟨⟨Z446,(R Z4916 u84 84),Z446,Z446⟩,⟨(R u121 Z1276 121),(R Z5559 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),(R (R Z7253 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3575⟩,⟨⟨(R Z673 u30 30),(R (R Z5077 u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6745,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2649,(R Z7440 u108 108),Z2649,Z2649⟩,Z3786⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4221,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z885,Z5261,Z885,Z885⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z6913 u108 108),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u121 Z3059 121),Z7724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4431,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z7049 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4952 u93 93),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1376,Z5609,Z1376,Z1376⟩,⟨(R u63 Z2417 63),Z7302,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3642⟩,⟨⟨Z695,(R (R Z5103 u84 84) u93 93),Z695,Z695⟩,⟨(R u98 Z1753 98),Z6779,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u56 Z2684 56),Z7488,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3861⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4275 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z961,(R Z5319 u90 90),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z6936 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),(R Z7762 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5465,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u107 Z2234 107),(R Z7124 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3489⟩,⟨⟨(R u76 Z580 76),Z4979,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1546 126),Z5709,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7343 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R u7 Z723 7),(R Z5133 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1796 107),(R Z6808 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2792 62),(R Z7548 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4122 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5206 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u98 Z1848 98),Z6866,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7614 u108 108),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z269,Z4326,Z269,Z269⟩,⟨Z1023,(R Z5353 u90 90),Z1023,Z1023⟩,⟨Z2041,(R Z6982 u28 28),Z2041,Z2041⟩,Z3351⟩,⟨⟨(R u1 Z398 1),Z4703,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5525 u93 93),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z7204,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z632,(R Z5060 u84 84),Z632,Z632⟩,⟨Z1651,Z6719,Z1651,Z1651⟩,⟨Z2619,Z7398,Z2619,Z2619⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5235,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z6894,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4395 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u30 30),(R Z5401 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2080 u120 120),Z7024,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3388⟩,⟨⟨(R Z462 u12 12),Z4929,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5570 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),(R Z7274 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3594⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5083 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z7448 u28 28),Z2659,Z2659⟩,Z3826⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨(R u114 Z909 114),Z5270,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1954,Z6920,Z1954,Z1954⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7729 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4442,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),Z5441,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2159 u46 46),(R Z7064 u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3451⟩,⟨⟨(R u76 Z525 76),Z4956,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1390 u95 95),Z5625,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2431,Z7313,Z2431,Z2431⟩,Z3649⟩,⟨⟨Z702,(R (R Z5108 u84 84) u93 93),Z702,Z702⟩,⟨(R u114 (R u98 Z1758 98) 114),Z6786,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u114 Z2695 114),(R Z7497 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4288 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z968 u84 84),(R (R Z5327 u90 90) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6954,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7766 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4535,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5481,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7135 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3500⟩,⟨⟨(R u76 Z589 76),Z4984,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1558 31),Z5727,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2488,Z7350,Z2488,Z2488⟩,Z3707⟩,⟨⟨(R u71 Z740 71),(R Z5141 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z6818,Z1814,Z1814⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7561 u108 108),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4065 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z5165 u84 84),Z758,Z758⟩,⟨Z1826,Z6834,Z1826,Z1826⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7584 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5333 u90 90) u93 93),Z976,Z976⟩,⟨(R u71 Z2013 71),Z6964,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7828 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4564,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5501,Z1182,Z1182⟩,⟨Z2254,Z7165,Z2254,Z2254⟩,Z3512⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5000,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5772,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2501 u108 108),(R Z7360 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4129 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z5212,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1857 98),Z6877,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2941 57),Z7625,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R Z4370 u93 93),Z289,Z289⟩,⟨(R u117 Z1053 117),(R Z5365 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u56 Z2047 56),Z6990,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R (R Z4907 u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5535 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2334,(R Z7223 u108 108),Z2334,Z2334⟩,Z3564⟩,⟨⟨(R Z650 u93 93),(R Z5066 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1656 u95 95),(R Z6727 u108 108),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2635,(R Z7413 u28 28),Z2635,Z2635⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6899,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7713,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4415 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5421 u93 93),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7030,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3420⟩,⟨⟨(R u76 Z479 76),(R Z4940 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u31 Z1353 31),Z5591,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u126 Z2393 126),Z7285,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨Z684,(R Z5091 u84 84),Z684,Z684⟩,⟨(R u98 Z1743 98),Z6767,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2666,(R Z7475 u108 108),Z2666,Z2666⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z5296,Z935,Z935⟩,⟨(R u98 Z1968 98),Z6927,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3115,(R Z7751 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z332 71),Z4463,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5449,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2180 98),(R Z7085 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3458⟩,⟨⟨(R u107 Z535 107),(R Z4966 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u76 Z1430 76),Z5645,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2451 u127 127),Z7325,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3663⟩,⟨⟨(R u7 Z710 7),(R Z5119 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z6794,Z1788,Z1788⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7517,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4071,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R Z5195 u90 90),Z774,Z774⟩,⟨Z1836,(R Z6843 u28 28),Z1836,Z1836⟩,⟨(R u56 Z2885 56),(R Z7591 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4318,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R Z5341 u90 90),Z983,Z983⟩,⟨(R u71 Z2021 71),Z6968,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z7844 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1195 56),(R Z5513 u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2265 u12 12) u43 43),Z7173,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,Z3522⟩,⟨⟨Z606,Z5019,Z606,Z606⟩,⟨(R u31 Z1614 31),Z6029,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2505 u108 108),Z7389,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R Z5223 u93 93),Z799,Z799⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7646 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z294,(R Z4376 u93 93),Z294,Z294⟩,⟨Z1076,(R Z5374 u90 90),Z1076,Z1076⟩,⟨Z2061,(R Z6999 u28 28),Z2061,Z2061⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R Z4911 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5544 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u125 125),Z7243,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3570⟩,⟨⟨Z654,(R (R (R Z5074 u84 84) u90 90) u93 93),Z654,Z654⟩,⟨(R u1 Z1672 1),Z6741,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z7430 u108 108),Z2646,Z2646⟩,Z3763⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4211,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z859 u113 113),Z5256,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1945 u34 34) u46 46),Z6906,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7717,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4424,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5429 u93 93),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7034,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3427⟩,⟨⟨(R Z514 u12 12),(R Z4945 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),Z5600,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2404 63),Z7293,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3618⟩,⟨⟨Z690,(R Z5097 u84 84),Z690,Z690⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6774,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2674,(R Z7483 u108 108),Z2674,Z2674⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4266 u90 90),Z141,Z141⟩,⟨Z943,(R Z5315 u90 90),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7757 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4486,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5457,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2230 107),Z7102,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3472⟩,⟨⟨(R u76 Z575 76),(R Z4971 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5670,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z7338,Z2463,Z2463⟩,Z3675⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5127 u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1792,Z6801,Z1792,Z1792⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z7527 u28 28) u108 108),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,(R Z5200 u90 90),Z782,Z782⟩,⟨(R Z1844 u34 34),Z6863,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u56 Z2897 56),(R Z7595 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨(R Z994 u28 28),(R Z5347 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u56 Z2033 56),(R Z6978 u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3335,(R Z7849 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R u56 Z1201 56),(R Z5521 u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7185,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3531⟩,⟨⟨Z625,Z5049,Z625,Z625⟩,⟨Z1646,Z6716,Z1646,Z1646⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z7393 u108 108),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),(R Z5228 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7678 u108 108),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z298,(R Z4384 u93 93),Z298,Z298⟩,⟨Z1082,(R Z5390 u90 90),Z1082,Z1082⟩,⟨(R Z2077 u120 120),Z7019,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3384⟩,⟨⟨Z450,(R Z4919 u84 84),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5561 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),(R Z7254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3589⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5078 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6748,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2656,Z7442,Z2656,Z2656⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4223,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u50 50),Z5263,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1950 u34 34) u46 46),Z6917,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7725,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4432,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,Z5435,Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z7054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨(R Z519 u43 43),Z4953,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,Z5610,Z1381,Z1381⟩,⟨(R Z2423 u43 43),(R Z7303 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3644⟩,⟨⟨Z699,(R (R Z5104 u84 84) u93 93),Z699,Z699⟩,⟨(R u114 (R u98 Z1754 98) 114),Z6780,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u56 Z2685 56),Z7490,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3862⟩⟩,⟨⟨⟨Z164,(R Z4283 u90 90),Z164,Z164⟩,⟨(R Z964 u84 84),(R Z5320 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6940,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4515,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5466,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2235 107),(R Z7131 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3491⟩,⟨⟨(R u76 Z583 76),Z4980,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5710,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7346,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5136 u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u107 Z1799 107),Z6811,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2825,Z7550,Z2825,Z2825⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4123 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z788,(R Z5208 u93 93),Z788,Z788⟩,⟨Z1850,Z6867,Z1850,Z1850⟩,⟨(R (R u56 Z2903 56) u64 64),Z7615,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z270,Z4330,Z270,Z270⟩,⟨Z1044,(R Z5356 u90 90),Z1044,Z1044⟩,⟨(R u56 Z2042 56),Z6985,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3352⟩,⟨⟨(R u65 Z415 65),Z4704,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R Z5527 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2323,Z7208,Z2323,Z2323⟩,Z3547⟩,⟨⟨Z638,(R Z5061 u84 84),Z638,Z638⟩,⟨Z1652,Z6720,Z1652,Z1652⟩,⟨Z2620,Z7400,Z2620,Z2620⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z5236,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1905 117),Z6895,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3018,(R Z7692 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R Z4396 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1099,(R Z5410 u90 90),Z1099,Z1099⟩,⟨(R Z2081 u120 120),Z7026,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3390⟩,⟨⟨(R u76 Z467 76),Z4935,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5579 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),Z7275,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3595⟩,⟨⟨Z679,(R (R Z5086 u84 84) u90 90),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u113 113),(R (R Z7449 u28 28) u108 108),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5272,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1955 98),Z6921,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7730,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4443,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),Z5443,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u34 34) u46 46),Z7068,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,Z3452⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4958,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1391,Z5627,Z1391,Z1391⟩,⟨(R u107 Z2432 107),Z7314,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3651⟩,⟨⟨Z703,(R (R Z5113 u84 84) u93 93),Z703,Z703⟩,⟨(R u98 Z1760 98),Z6788,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2700,(R Z7502 u28 28),Z2700,Z2700⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4295 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z969,(R (R Z5328 u90 90) u93 93),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z6955 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7823 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4546,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5483,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7153,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3501⟩,⟨⟨(R u76 Z593 76),Z4986,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5730,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2489,Z7351,Z2489,Z2489⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R Z5146 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z6819 u28 28),Z1818,Z1818⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7568 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4066 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R Z5170 u84 84),Z761,Z761⟩,⟨Z1827,(R Z6835 u108 108),Z1827,Z1827⟩,⟨(R u56 Z2881 56),Z7586,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,(R (R Z5335 u90 90) u93 93),Z977,Z977⟩,⟨(R u71 Z2016 71),Z6965,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7833 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R Z5509 u93 93),Z1187,Z1187⟩,⟨Z2256,(R Z7167 u108 108),Z2256,Z2256⟩,Z3517⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5002,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5781,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2502 u108 108),Z7383,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4130 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),Z5214,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1860 98),(R Z6878 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2945 57),(R Z7627 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R Z4371 u93 93),Z290,Z290⟩,⟨(R u117 Z1056 117),(R Z5366 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2048,(R Z6995 u28 28),Z2048,Z2048⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R Z4908 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5537 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,Z7227,Z2336,Z2336⟩,Z3566⟩,⟨⟨(R Z651 u93 93),(R Z5068 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1657 u95 95),Z6729,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2638,(R Z7419 u108 108),Z2638,Z2638⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4195,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1927,Z6900,Z1927,Z1927⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7714 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4416 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1104,(R Z5423 u93 93),Z1104,Z1104⟩,⟨(R u121 Z2115 121),(R Z7031 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422⟩,⟨⟨(R u76 Z481 76),(R Z4941 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,⟨(R u126 Z2394 126),(R Z7287 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3614⟩,⟨⟨Z686,(R Z5092 u84 84),Z686,Z686⟩,⟨(R u114 (R u98 Z1744 98) 114),Z6768,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨(R u56 Z2671 56),(R Z7479 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5305,Z938,Z938⟩,⟨(R Z1974 u118 118),(R Z6928 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7752 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4464,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7090,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3469⟩,⟨⟨(R u107 Z538 107),(R Z4967 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u76 Z1439 76),Z5655,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z7328 u108 108),Z2454,Z2454⟩,Z3671⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5120 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1789 u43 43),Z6795,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7518 u108 108),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4074,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),(R Z5196 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1837,(R (R Z6844 u28 28) u108 108),Z1837,Z1837⟩,⟨(R u56 Z2888 56),(R Z7592 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,(R Z5342 u90 90),Z986,Z986⟩,⟨(R u71 Z2022 71),Z6969,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R Z7845 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z369 71),Z4643,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1197 56),(R Z5514 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7178 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3524⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6081,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),Z7390,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4139 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,(R Z5224 u93 93),Z800,Z800⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R Z4379 u93 93),Z295,Z295⟩,⟨Z1077,(R Z5375 u90 90),Z1077,Z1077⟩,⟨Z2067,Z7016,Z2067,Z2067⟩,Z3378⟩,⟨⟨Z436,(R Z4913 u84 84),Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5546 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u125 125),(R Z7244 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3572⟩,⟨⟨Z657,(R (R Z5075 u84 84) u90 90),Z657,Z657⟩,⟨(R u1 Z1674 1),Z6743,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,Z7437,Z2647,Z2647⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4214,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z5258,Z864,Z864⟩,⟨(R (R Z1946 u34 34) u46 46),Z6910,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u121 Z3048 121),(R Z7719 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4427,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,Z5431,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7035,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3428⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4947 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1369,Z5601,Z1369,Z1369⟩,⟨(R u63 Z2409 63),Z7294,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3619⟩,⟨⟨Z692,(R Z5100 u84 84),Z692,Z692⟩,⟨(R u98 Z1751 98),(R Z6775 u108 108),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2675,(R Z7484 u108 108),Z2675,Z2675⟩,Z3859⟩⟩,⟨⟨⟨Z160,(R Z4271 u90 90),Z160,Z160⟩,⟨Z954,(R Z5316 u90 90),Z954,Z954⟩,⟨(R u7 Z1986 7),Z6932,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7759 u28 28) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4487,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5459,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u107 Z2232 107),(R Z7114 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3473⟩,⟨⟨(R u76 Z577 76),(R Z4972 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1541 126),Z5685,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2472,(R Z7339 u108 108),Z2472,Z2472⟩,Z3677⟩,⟨⟨(R u7 Z720 7),(R Z5128 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1793 107),(R Z6802 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7529 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R Z5201 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 Z1845 98),Z6864,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7596 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z267,Z4323,Z267,Z267⟩,⟨(R Z995 u28 28),(R Z5350 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u56 Z2036 56),Z6979,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3337,(R Z7851 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5522 u93 93),Z1203,Z1203⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7198 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3533⟩,⟨⟨Z626,(R (R Z5057 u84 84) u90 90),Z626,Z626⟩,⟨Z1649,Z6717,Z1649,Z1649⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7394 u108 108),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,(R Z5230 u93 93),Z808,Z808⟩,⟨(R u117 Z1900 117),Z6890,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7682 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4391 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1083,(R Z5395 u90 90),Z1083,Z1083⟩,⟨Z2078,Z7020,Z2078,Z2078⟩,Z3385⟩,⟨⟨Z459,Z4925,Z459,Z459⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5564 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2380 126),(R Z7255 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6750,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2657,Z7443,Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4227,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z888 u50 50),Z5266,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u98 Z1951 98),Z6918,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3071,(R Z7727 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4439,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,Z5436,Z1119,Z1119⟩,⟨Z2136,Z7055,Z2136,Z2136⟩,Z3445⟩,⟨⟨(R u76 Z522 76),Z4954,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1388 u95 95),Z5612,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u107 Z2428 107),Z7309,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3645⟩,⟨⟨Z700,(R (R Z5105 u84 84) u93 93),Z700,Z700⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6782,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2686,(R Z7491 u28 28),Z2686,Z2686⟩,Z3863⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4284 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),(R Z5322 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z6942 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4524,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5468,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7132 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3495⟩,⟨⟨(R u76 Z584 76),Z4981,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u31 Z1554 31),Z5715,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7348,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3692⟩,⟨⟨(R u71 Z733 71),(R Z5138 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1805 107),Z6813,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7553 u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4125 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),Z5209,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1851,(R Z6870 u108 108),Z1851,Z1851⟩,⟨(R (R u56 Z2904 56) u64 64),Z7616,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z272,Z4342,Z272,Z272⟩,⟨(R Z1046 u53 53),(R Z5358 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2043,Z6987,Z2043,Z2043⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5530 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2325,(R Z7211 u108 108),Z2325,Z2325⟩,Z3548⟩,⟨⟨(R Z646 u93 93),(R Z5062 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1653 u95 95),(R Z6721 u28 28),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2623,(R Z7407 u108 108),Z2623,Z2623⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4182 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z5237,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1911 117),Z6896,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7693 u28 28) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4402 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1100 u30 30),(R Z5418 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2082 u120 120),(R Z7027 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3412⟩,⟨⟨(R u76 Z470 76),(R Z4937 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1312 u28 28),Z5587,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),Z7276,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3596⟩,⟨⟨Z680,(R (R Z5088 u84 84) u93 93),Z680,Z680⟩,⟨(R u98 Z1739 98),(R Z6760 u108 108),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2661 u113 113),(R Z7451 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,Z5275,Z922,Z922⟩,⟨(R u98 Z1957 98),(R Z6922 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7732,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4450,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),Z5444,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2162 u34 34) u46 46),Z7069,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,Z3454⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4959,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1392 u95 95),Z5630,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u107 Z2434 107),(R Z7316 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3653⟩,⟨⟨Z704,(R Z5115 u84 84),Z704,Z704⟩,⟨Z1765,(R Z6789 u108 108),Z1765,Z1765⟩,⟨(R u114 Z2706 114),(R Z7508 u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4296 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z971,(R (R Z5329 u90 90) u93 93),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6957,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),Z7824,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5486,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7154 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3503⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4989,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5736,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2490,(R Z7357 u28 28),Z2490,Z2490⟩,Z3710⟩,⟨⟨(R u71 Z746 71),(R Z5150 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,(R Z6825 u108 108),Z1823,Z1823⟩,⟨(R u63 Z2842 63),(R Z7578 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4059 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36656 ok36656)
