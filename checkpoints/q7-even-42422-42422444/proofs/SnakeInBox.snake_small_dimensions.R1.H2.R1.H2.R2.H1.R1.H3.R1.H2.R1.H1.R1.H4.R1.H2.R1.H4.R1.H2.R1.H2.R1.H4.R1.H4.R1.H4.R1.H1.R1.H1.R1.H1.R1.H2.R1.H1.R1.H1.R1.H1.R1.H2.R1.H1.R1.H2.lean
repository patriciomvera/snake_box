import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37611 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 82473304375316) (lf 155653)) (node (lf 15235063971) (lf 8486276976612030644248) (lf 8560172060188781084734) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 8043735273822407524396) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273252903) (lf 1032292) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 110511187370117) (lf 981868287690473479) (lf 10067050518) (lf 110511187370117)) (node (lf 26941055131685) (lf 1116978477548240924) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 1008926169741606966) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 1103489671851704356) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 116557561364534) (lf 127555160834096) (lf 5436219409)) (node (lf 483379) (lf 8265123215508996046876) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 8043681241621995257920) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529118) (lf 7231817306008113594376) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 828746454143238280) (lf 981901276328181844) (lf 7453376408669798318116) (lf 828746454143238280)) (node (lf 105565935583390) (lf 1008918473160097832) (lf 105565935583390) (lf 105565935583390)) (node (lf 120410617757850) (lf 954875277900152908) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522857) (lf 8560226073697495678984) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3514795) (lf 114359142055956) (lf 1335431)) (node (lf 94569074278532) (lf 8486340027006813945880) (lf 8560226106682844512324) (lf 94569074278532)) (node (lf 48933703852103) (lf 1116987273641754668) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 134699301928968) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 864776894657298443) (lf 104463939911706) (lf 1155085)) (node (lf 103915728511117) (lf 954848888547098652) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 126452293746742) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 134702523875376) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 9329164342) (lf 127556100358206) (lf 10403111059)) (node (lf 136902151184537) (lf 136349911810076) (lf 136902151184537) (lf 136902151184537)) (node (lf 12544200349672429731860) (lf 954868680830386240) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 891803991590617126) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 1035951066443415592) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825498701855) (lf 112158642569292) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 7305604284502109274124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 7010510426915794632724) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8043735262827291246616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1116994970222805046) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 1103473178103300116) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7527046280383705464964) (lf 85771236130844) (lf 7453250302382673575962) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 102265050841116) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 109963645616186) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 1103490773510832196) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 102263642112058) (lf 14898937944) (lf 86321931657363)) (node (lf 105015911276715) (lf 105557411676200) (lf 105015911276715) (lf 105015911276715)) (node (lf 122059885166742) (lf 126456722931776) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211535) (lf 828759097586614280) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 136348502524004) (lf 1044928579018358826) (lf 86322065875085)) (node (lf 15235375299) (lf 1008900880973873196) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348688) (lf 1035944469373681748) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522875) (lf 6272631652368769122316) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3441021) (lf 101165002588180) (lf 188423)) (node (lf 10920940892388331913224) (lf 1035911484024848408) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 50033081294923) (lf 13422362678) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857723248810) (lf 12751691838) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302667) (lf 1008900880973791243) (lf 114360215797796) (lf 1302667)) (node (lf 1450033) (lf 900805695837372444) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 9150566947541339553850) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410180968632) (lf 5682263782215928414216) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10256632915856673923078) (lf 105562445430848) (lf 828759099465662500) (lf 10256632915856673923078)) (node (lf 1564735) (lf 1116994970222805032) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987481624) (lf 981894676641169480) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3277083) (lf 7305793433487435923464) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 6862891440528599253016) (lf 107764488273988) (lf 12819095707)) (node (lf 117111747322053) (lf 8486367059599694495788) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 126458467762266) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 7010555458514021908492) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 675621313871790100) (lf 155659)) (node (lf 12013887651) (lf 864774695634255896) (lf 8191264200311683235902) (lf 12013887651)) (node (lf 127007083520195) (lf 116559775957036) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214755541699262988326) (lf 1103458883646619656) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 900799099506311300) (lf 10201653272) (lf 828752501456273430) (lf 900799099506311300)) (node (lf 59926403964941) (lf 7527046286976412385308) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 119855223881782) (lf 59928820162573) (lf 59928820162573)) (node (lf 974931) (lf 134701180977188) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 123154631229494) (lf 13557497930) (lf 11879456905)) (node (lf 12550824099) (lf 981870489130188828) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 9150485886046581620800) (lf 1728707) (lf 1728707)) (node (lf 115457101795695841518534718) (lf 91268592222216) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101165338624136) (lf 116557561495636) (lf 1044925280483475492) (lf 101165338624136)) (node (lf 1581121) (lf 1117004865827602472) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 954875279644983372) (lf 6241869901) (lf 6241869901)) (node (lf 3260715) (lf 81373255860236) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3457381) (lf 6125057704176870785044) (lf 1597579)) (node (lf 94569074278532) (lf 7822284261949826400280) (lf 936857580050448454) (lf 94569074278532)) (node (lf 48933166964745) (lf 136350985551916) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 1103472078054785036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 114359544709146) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1035913683047727132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1103496269726875696) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 13154058308) (lf 14161240211)) (node (lf 16644513944) (lf 837764092583575592) (lf 16644513944) (lf 16644513944)) (node (lf 117112149942421) (lf 8265123235300205346880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 7674584199774221926408) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 123154631262304) (lf 7010555475006696325162) (lf 120409073868947)) (node (lf 1153027620096901296) (lf 819240) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123710025195727) (lf 13691240524) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 8781343810401557757964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 747678907909849108) (lf 10000343173)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 954868679756480566) (lf 114912455614601) (lf 114912455614601)) (node (lf 16644907238) (lf 1103489670777962516) (lf 16644907238) (lf 16644907238))) (node (node (lf 385041) (lf 119852807553035) (lf 101165405241370) (lf 385041)) (node (lf 7449600047) (lf 7527136358968959959068) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 918836585276473402) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1103509465343000646) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 954868683179196480) (lf 130857453863016) (lf 117108525703317)) (node (lf 855787295844221098) (lf 119852807667752) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108007568218308758) (lf 1116998269160849472) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227925) (lf 855785093397463048) (lf 3227925) (lf 3227925))) (node (node (lf 103364630364308) (lf 1117019160485757030) (lf 101166881636400) (lf 103364630364308)) (node (lf 46734143692867) (lf 1116987273641377836) (lf 46734143692867) (lf 46734143692867)) (node (lf 140752589668560) (lf 126458065109076) (lf 140752589668560) (lf 140752589668560)) (node (lf 3350935) (lf 7453223273088327909388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3359103) (lf 7674728321559367811092) (lf 1237127)) (node (lf 10994520702000933650442) (lf 126454038577176) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813212455107) (lf 981896874993221686) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941613) (lf 13556998218) (lf 1941613) (lf 1941613))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 12349390886) (lf 1433735)) (node (lf 11215841098488869093392) (lf 918820092602056732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322191048) (lf 123157785346106) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007725) (lf 6272559592575707807752) (lf 1007725) (lf 1007725))) (node (node (lf 711652314142883974) (lf 13422911560) (lf 792723700276658212) (lf 711652314142883974)) (node (lf 35738356211743) (lf 954868679756480552) (lf 35738356211743) (lf 35738356211743)) (node (lf 50033349713947) (lf 9150593976835685220424) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 8191237149027105013768) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 9150287705672744402968) (lf 936857586492899398) (lf 14966841503)) (node (lf 954875284611965122) (lf 7822320301741961707564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 59930430971973) (lf 1035951066443448416) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244363) (lf 855785093665898508) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 2751766563) (lf 10200989720) (lf 8781695118660283990078) (lf 2751766563)) (node (lf 13893165251) (lf 981879283478380588) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643239) (lf 16442785800) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 106507) (lf 83571944439832) (lf 7453277321781414592534) (lf 106507)) (node (lf 11068532859376786243596) (lf 774704904525938716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 1117015860944044086) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 1103489671985922086) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 126452897726518) (lf 15570763880) (lf 1204243)) (node (lf 20669939748) (lf 9150593952646429409308) (lf 20669939748) (lf 20669939748)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 141303889002688) (lf 107761266884616) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 7453277330577507614758) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 1035944469373550632) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321693) (lf 9150566957436944203852) (lf 6510321693) (lf 6510321693)) (node (lf 3391789) (lf 6493929530858903093260) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7010501419716539875348) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 8265042148516679974936) (lf 999910174259609674) (lf 56627600613411)) (node (lf 44535120437257) (lf 900822184887795766) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 1103478675124649996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 85768618082315) (lf 6272631660065350516762) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 7084387479601361141788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 8265006138411358617658) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 134702926594110) (lf 2040053) (lf 2040053))) (node (node (lf 5704425491) (lf 981886982677020730) (lf 13288276038) (lf 5704425491)) (node (lf 34638576050203) (lf 981879282806915112) (lf 34638576050203) (lf 34638576050203)) (node (lf 134154714382484) (lf 981890280339488832) (lf 134154714382484) (lf 134154714382484)) (node (lf 3293449) (lf 828753600028393480) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 123154363039840) (lf 8560081977201117233194) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 126452293746728) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 119860995244116) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 12349177868) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 7674611227969055965204) (lf 11074117765)) (node (lf 57727649128487) (lf 981868288362102808) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 1035933474257109046) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960227) (lf 16442900502) (lf 16040960227) (lf 16040960227))) (node (node (lf 647199) (lf 1138728) (lf 909811793030365210) (lf 647199)) (node (lf 16040468655) (lf 864776897073512476) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 8043735281518988918842) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 134705744511064) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954848893111279762) (lf 105559827677191) (lf 7674593222366639472676) (lf 954848893111279762)) (node (lf 855786745484361882) (lf 442408) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 918844281857867848) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 936849886690279432) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 16643981323) (lf 1044931877553242160) (lf 1302559)) (node (lf 55531042054213) (lf 8043618180232095678508) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1117009264277127252) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 7453232280287582666764) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 1044916484390453268) (lf 22541666230281)) (node (lf 11611234467) (lf 85765531172892) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 112158642372662) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 16443572328) (lf 1941709) (lf 1941709))) (node (node (lf 1695919) (lf 102258474139659) (lf 127554489745446) (lf 1695919)) (node (lf 864788446912544912) (lf 918820094346887196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 1116994970223149114) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 7305577260705321746440) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346057) (lf 981896878281670732) (lf 891813892295540772) (lf 48929945346057)) (node (lf 69823216672799) (lf 12885426216) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584816600607743361050) (lf 1117002666804543560) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162407) (lf 8560181037701221892104) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 83569594925080) (lf 114361558040656) (lf 2885984291)) (node (lf 954875284410613892) (lf 9150485875051465343020) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134568226422340206660) (lf 126458870415456) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3490125) (lf 7453340366678639755276) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 104463537258516) (lf 1335429)) (node (lf 2751766533) (lf 7527109335172172431384) (lf 7674755369545411149892) (lf 2751766533)) (node (lf 44535120453701) (lf 9150593961442522431532) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 134702523547656) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155211) (lf 85770967105564) (lf 90170288537626) (lf 1155211)) (node (lf 95119232770189) (lf 837755296490635292) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 136347495727158) (lf 130306155323589) (lf 130306155323589)) (node (lf 13651140118577370775602) (lf 134701315194918) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10134659219) (lf 136348502523958) (lf 111063425695806) (lf 10134659219)) (node (lf 34638307581975) (lf 1116978477548732444) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 9150503900445091135552) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 9127526408) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 1008926172627337306) (lf 101166210547750) (lf 87421711769747)) (node (lf 141300197744817) (lf 119853479051304) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 123158993305676) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 6272586616372495335436) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7674584206371291693076) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 918817893578801176) (lf 8560289163674697580624) (lf 88859811120685952419553286)) (node (lf 57730333810761) (lf 1008908577555300406) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 134699570364428) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552835717) (lf 1116978478555529244) (lf 6272640667264605274138) (lf 112711552835717)) (node (lf 3288719399) (lf 8043618171436002656284) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 12349038680) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946329093) (lf 12482723847) (lf 127556905664586) (lf 1946329093)) (node (lf 11585104751532957843482) (lf 11543085096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577716423) (lf 1035933474257403968) (lf 16577716423) (lf 16577716423)) (node (lf 3244301) (lf 8560036922513145774088) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873654468628) (lf 819207) (lf 8781505956480817807402) (lf 1279072873654468628)) (node (lf 15235326147) (lf 864785690750533676) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051161) (lf 8486511196778003169364) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359035) (lf 111060070252556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 57727112224777) (lf 8486511163792654336024) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 954873077803057206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040878251) (lf 16443015204) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 837764092583575563) (lf 96768029491236) (lf 1187975)) (node (lf 12819226791) (lf 8265042150715703230492) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 9150539925943575281722) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303956185273) (lf 6272523563778688778248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 12886040640) (lf 7305676355290286866468) (lf 1237015)) (node (lf 12953559213) (lf 954865381221548072) (lf 12953559213) (lf 12953559213)) (node (lf 53332287234073) (lf 954873078876897352) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522841) (lf 7305766411889671651336) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 1138814) (lf 936853188446388286) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 9150422824656682041388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1008926171754922074) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 7453250294686092181516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 702645113813434392) (lf 12349259798) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 1008892084880736284) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1035944469373550646) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 1103478676735262756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 112159246352438) (lf 12349472816) (lf 3288473613)) (node (lf 105564995960976) (lf 8486457122796149047324) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933395) (lf 136351925076026) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 6124994647185017716744) (lf 2007229) (lf 2007229))) (node (node (lf 84122774184073) (lf 1035940073541779532) (lf 1044936279626416164) (lf 84122774184073)) (node (lf 106115691405487) (lf 109957874253864) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 13422805064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 8560199052099731406856) (lf 3309863) (lf 3309863))) (node (node (lf 87650737709102135901454371) (lf 7822194189957278826520) (lf 130854232637528) (lf 87650737709102135901454371)) (node (lf 56630151028807) (lf 8265060173910305767468) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134568226422339960868) (lf 1117015861346893920) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3375445) (lf 7674755338759085572108) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 6051207677487115059220) (lf 286725)) (node (lf 11476983971) (lf 94568200896536) (lf 7674737351848366751806) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 8265096202707324796972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 136354877866086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 110511187435657) (lf 981868290710913048) (lf 127553416003606) (lf 110511187435657)) (node (lf 26941055131661) (lf 85770363011100) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 119853479051318) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407076245678) (lf 1103490771363348516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 119852807667723) (lf 12752191550) (lf 9731940489)) (node (lf 417827) (lf 981870487385358364) (lf 417827) (lf 417827)) (node (lf 14295916739) (lf 8265042170506912530496) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 7674539163777948139528) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122707067016) (lf 1008922873824018516) (lf 936838888352776228) (lf 84122707067016)) (node (lf 864796144299262110) (lf 112156897542184) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999919527894007962) (lf 8486457149184428113996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 8781587002582412951560) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3375461) (lf 9932832788) (lf 1597575)) (node (lf 11544076450) (lf 102264782405656) (lf 999906875724726340) (lf 11544076450)) (node (lf 57729796874311) (lf 94566456524844) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 1103509461182251016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 864776899690758172) (lf 107762474844186) (lf 42334217805837)) (node (lf 130304007577741) (lf 981870486713974812) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 16643981366) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 1103489672657010736) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 864793387331960843) (lf 108864805060676) (lf 12013723795)) (node (lf 12886417560) (lf 10470015004) (lf 12886417560) (lf 12886417560)) (node (lf 12544182333624451366932) (lf 116561118134336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 828752500516749320) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 119855223881739) (lf 936839987864404006) (lf 120409073885339)) (node (lf 1153027620231151800) (lf 15033172008) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69825364451407) (lf 126457528238156) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 7231871355800711905300) (lf 4630683653)) (node (lf 126455045701766) (lf 8265096191712208519192) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147973) (lf 102263037575222) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 1103475377126588436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980775231620) (lf 102258474024971) (lf 7453277323980437848090) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 9150422815860589019164) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 900822188511789114) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 134703328460868) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 102263037575179) (lf 15570108504) (lf 117108257235091)) (node (lf 105015911276699) (lf 109955995058216) (lf 105015911276699) (lf 105015911276699)) (node (lf 135254830104726) (lf 1035933475868033088) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244303) (lf 7305703361494888349704) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 9060728932) (lf 855785096081817648) (lf 103914386186389)) (node (lf 8338874188302428700867) (lf 94564711317548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 14227898452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211583) (lf 828752500785184780) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3473789) (lf 1044936278552674324) (lf 319495)) (node (lf 1400875) (lf 10201366552) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 1117002666804314166) (lf 50032947060803) (lf 50032947060803)) (node (lf 130857723052202) (lf 16443277380) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433739) (lf 94564711235595) (lf 11006574628) (lf 1433739)) (node (lf 35737416622121) (lf 7822338307344378200092) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724066449) (lf 981886981804605498) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 81372987424776) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856606773254) (lf 954873077803057163) (lf 7010555471708161441828) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 102263037575208) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 119860189937736) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 702645111464624152) (lf 999906881764573252) (lf 14966579355)) (node (lf 112713432342661) (lf 105564659515436) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930430972003) (lf 136354072559706) (lf 59930430972003) (lf 59930430972003)) (node (lf 3293511) (lf 7305703363693911605260) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 84672327663636) (lf 286731)) (node (lf 15235113123) (lf 954846689523843096) (lf 936853182003937342) (lf 15235113123)) (node (lf 13893181639) (lf 9150539918246993887276) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118569510) (lf 1103463281693196296) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 900803497552822404) (lf 10200743947) (lf 7453223278585886048278) (lf 900803497552822404)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 123152013983798) (lf 59928551661581) (lf 59928551661581)) (node (lf 974899) (lf 1103509463061299236) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 9060515894) (lf 13960151120) (lf 14026940553)) (node (lf 12550824083) (lf 1008892085149630492) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 900825487046672448) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 96766150443016) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 1035944471588290644) (lf 765703202024013862) (lf 1269787)) (node (lf 175926223028272) (lf 112158642372648) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241869853) (lf 8265123241897275113548) (lf 6241869853) (lf 6241869853)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3506533) (lf 6272631656766815633428) (lf 1335443)) (node (lf 11544076420) (lf 864774698050256920) (lf 8560226107782356140102) (lf 11544076420)) (node (lf 57729259986953) (lf 11543756844) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 738667312957390860) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95117487743109) (lf 981870490002604060) (lf 10335485978) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 10469425180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 7527136375461634375738) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 134701986283568) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 954865384644313146) (lf 122058944790596) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 864785690750451752) (lf 136352328261784) (lf 136352328261784)) (node (lf 134154714497220) (lf 981890278594658368) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211529) (lf 738665111585325064) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 15033491552) (lf 7305703380186586021930) (lf 6862900449933387776138)) (node (lf 1597507) (lf 136347495727144) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 1117004866230616140) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 90169349013516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 6494019607249497178132) (lf 11074084997)) (node (lf 22542605918217) (lf 9150539907251877609496) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 981890277923356726) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 1103492969312894996) (lf 15638249672) (lf 15638249672))) (node (node (lf 647185) (lf 123151745089547) (lf 7674728324857902694426) (lf 647185)) (node (lf 11879702699) (lf 7822284264148849655836) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 112162668904506) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264484952) (lf 1103509465611436106) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108257235077) (lf 954868679756480523) (lf 6494001601647080685604) (lf 117108257235077)) (node (lf 855787295844221082) (lf 123151745204264) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287332425) (lf 7822338331533634011208) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 882806691161735176) (lf 3162391) (lf 3162391))) (node (node (lf 103364630364300) (lf 126452897923174) (lf 1044936280431722544) (lf 103364630364300)) (node (lf 55531042021443) (lf 94566456148012) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101313232) (lf 1035944470984310868) (lf 15101313232) (lf 15101313232)) (node (lf 3375425) (lf 738667310608580620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3383707) (lf 882786896731209748) (lf 1368199)) (node (lf 102816082665643) (lf 1035911485635477528) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 112156897542198) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 16443375696) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 94567060717612) (lf 108862791794726) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8486421093999130017820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 9150593969139103825978) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007709) (lf 6493920521460625080328) (lf 1007709) (lf 1007709))) (node (node (lf 1253401) (lf 1117002667811340360) (lf 8560081973902582349860) (lf 1253401)) (node (lf 69823350956087) (lf 1008911876090232872) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961290) (lf 1008916276150272072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 8560172030501967134728) (lf 3522845) (lf 3522845))) (node (node (lf 999903581552459926) (lf 702645113209454616) (lf 108863999901766) (lf 999903581552459926)) (node (lf 7822338331541218279556) (lf 8043681230626878980140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971941) (lf 15033204832) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293515) (lf 909828289194442764) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 91269397528596) (lf 1106053)) (node (lf 3020202019) (lf 83571339870232) (lf 7674737355146901635140) (lf 3020202019)) (node (lf 15503777987) (lf 119858310889516) (lf 15503777987) (lf 15503777987)) (node (lf 135805726957799) (lf 1103472077786349576) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 221195) (lf 83571339624459) (lf 909828289865531414) (lf 221195)) (node (lf 97318390292645) (lf 94568469331996) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 123153758814262) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 1103490771497566246) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1105974) (lf 15973417070) (lf 1543675923)) (node (lf 20669939732) (lf 1008892086894460956) (lf 20669939732) (lf 20669939732)) (node (lf 48933972369429) (lf 918839883811356736) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 108860778528776) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 116557293273172) (lf 792724799788285990) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 14227767336) (lf 106115691421873) (lf 106115691421873)) (node (lf 6241820749) (lf 981896877409255500) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 7453160222693544607756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3424615) (lf 7231862348601457147924) (lf 872488965)) (node (lf 56628540153895) (lf 900803495069286424) (lf 1044946171204403274) (lf 56628540153895)) (node (lf 57730333745221) (lf 918836583665713206) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 1103490769752735756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 85771235917852) (lf 6493992588950267789338) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 7379535384781250838556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 864793389747929146) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 134703329247300) (lf 2007253) (lf 2007253))) (node (node (lf 1946361877) (lf 102261292744715) (lf 114362765934666) (lf 1946361877)) (node (lf 32439015923739) (lf 1008900880973791272) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967005383) (lf 123158187999296) (lf 14967005383) (lf 14967005383)) (node (lf 3326217) (lf 7305658325498614562824) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 123153758814219) (lf 855785095679164458) (lf 1286173)) (node (lf 13356277955) (lf 16643981352) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 9150566961834990714964) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 104463000387596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 765693306419363860) (lf 13221601413)) (node (lf 57727112241161) (lf 8486484142194890063896) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 12885426230) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960203) (lf 738672810515529750) (lf 16040960203) (lf 16040960203))) (node (node (lf 647215) (lf 136348502523944) (lf 8560226083593100328986) (lf 647215)) (node (lf 11745452199) (lf 105563585773596) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 8265096210403906191418) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956300009) (lf 134706147213400) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954846693886673028) (lf 12885426183) (lf 747687704002871332) (lf 954846693886673028)) (node (lf 12953559227) (lf 136347495350312) (lf 12953559227) (lf 12953559227)) (node (lf 48933972287513) (lf 112163608428616) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293463) (lf 101164197281800) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 16644137080) (lf 882809992917844030) (lf 2080595991)) (node (lf 55531042086981) (lf 8264979109117012951084) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1008926170010091610) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 828755799320117260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 84672461881366) (lf 40134926082057)) (node (lf 12550774955) (lf 864776894657396764) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 981901273039798326) (lf 14698520779) (lf 14698520779)) (node (lf 1941677) (lf 15570264168) (lf 1941677) (lf 1941677))) (node (node (lf 7600842271574581133446) (lf 105557411676171) (lf 108863060230186) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 8043735265026314502172) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 102263037919290) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 7674512142180183867400) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 1008918473160097803) (lf 909828290805055524) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 105561572507688) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 109959619313736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 7674755336560062316552) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 10200875032) (lf 1044949475108126800) (lf 2886000675)) (node (lf 954875284611965060) (lf 900814491930394668) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13134568226422340206628) (lf 1035951068054077536) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178833) (lf 8560145011103226118156) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 107762072190996) (lf 1597573)) (node (lf 6778331173) (lf 7822257240352062128152) (lf 8560199085085080240196) (lf 6778331173)) (node (lf 48933166964805) (lf 1008900882987483180) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 1103489669972656136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 85765531074571) (lf 91269800181786) (lf 1269899)) (node (lf 130303739125925) (lf 864776894657511452) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 8456536118) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 1103509463195516966) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 136348770959414) (lf 114361960628286) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 85770363502620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133264076821) (lf 918839885556187200) (lf 51133264076821) (lf 51133264076821)) (node (lf 3252619) (lf 127552476479496) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 119853479051275) (lf 1044936279760633894) (lf 102815008792731)) (node (lf 106115557171377) (lf 14630469672) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034767) (lf 9150593979034708475980) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 6493947545257412608012) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 738671708655091732) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 112160387203096) (lf 8781695128555888640080) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 102261292744758) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273269289) (lf 1103509461450686476) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552966797) (lf 1116978478823964700) (lf 828753601236353050) (lf 112711552966797)) (node (lf 4228259887) (lf 8264979100320919928860) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 864793391492759610) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 134705745166440) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491029) (lf 12482723851) (lf 130855440597066) (lf 5704491029)) (node (lf 11585104749883086422042) (lf 1116987273641295912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14966907031) (lf 12885721152) (lf 14966907031) (lf 14966907031)) (node (lf 3293453) (lf 6494019600652427411464) (lf 3293453) (lf 3293453))) (node (node (lf 1279072873654468620) (lf 1106020) (lf 7453367404769078444074) (lf 1279072873654468620)) (node (lf 13624729795) (lf 918828887084285996) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 123159530176596) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 114358605185036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7674638249566820237332) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 123155503644696) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044945627757707400) (lf 981894675969933366) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040681643) (lf 16443113520) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 864785690750451723) (lf 12349374500) (lf 1302673)) (node (lf 16040452263) (lf 900805694092541980) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 954865384040333370) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410315284712) (lf 6493884492663606050824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30238650343447) (lf 1116998269764829248) (lf 7453250307880231714852) (lf 30238650343447)) (node (lf 12953559197) (lf 1008908577555300392) (lf 12953559197) (lf 12953559197)) (node (lf 66526963769369) (lf 116561655005256) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 7453340364479616499720) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 136348502573176) (lf 104465953390654) (lf 6375596055)) (node (lf 112713432342723) (lf 837764097147093036) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 14630551642) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 765688908372852748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869319544422404) (lf 83571943850008) (lf 104463671476246) (lf 79791760605869319544422404)) (node (lf 12550758563) (lf 85768618180636) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 14227767350) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493358686254) (lf 792723702625468452) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957261) (lf 112155286749195) (lf 108863462883376) (lf 5435957261)) (node (lf 105564995944592) (lf 116558702215196) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107586627) (lf 12483280954) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 7453160220494521352200) (lf 1941693) (lf 1941693))) (node (node (lf 101715094462613) (lf 13690830859) (lf 7453340379872779288612) (lf 101715094462613)) (node (lf 106115691405471) (lf 13422362664) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060489244874) (lf 1117002667207360584) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326247) (lf 8781559980984648679432) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 8043555118842196099096) (lf 7305793463174249873470) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 918828888695078956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 15435874404) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8781559983183671934988) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 6124994653782087483412) (lf 548869)) (node (lf 12013854883) (lf 9150359763266782461976) (lf 891817185730150462) (lf 12013854883)) (node (lf 113812943986883) (lf 954857685714108460) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798918) (lf 15436071014) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 684626317392527492) (lf 1008889888475185176) (lf 6272631657866327261206) (lf 684626317392527492)) (node (lf 59926672416811) (lf 774704901438930972) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 14630469686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 1103492970386636836) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 119856096297014) (lf 13154844740) (lf 11879456909)) (node (lf 417811) (lf 119857237147676) (lf 417811) (lf 417811)) (node (lf 14295916691) (lf 900825485301841984) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 8559982879317617229832) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338640532) (lf 1008922874092453972) (lf 8560226089090658467876) (lf 101165338640532)) (node (lf 105565935485086) (lf 1035940071326973992) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321755) (lf 116561923440716) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 1044909887320686600) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3391845) (lf 127553281785876) (lf 1204363)) (node (lf 94569074278532) (lf 837753102030815256) (lf 1044942872669519940) (lf 94569074278532)) (node (lf 44535120453641) (lf 126455380754476) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 1103512759717183496) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 918820090991050763) (lf 108861986488346) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1008892084880850972) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1032246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 1103490772168654896) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 900822189384204346) (lf 111063828348996) (lf 14161207443)) (node (lf 16644571321) (lf 1116978477951549468) (lf 16644571321) (lf 16644571321)) (node (lf 12544200348022960848916) (lf 9150539929242110165056) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3547567) (lf 7231862342004387381256) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 119856096591962) (lf 999890383050309670) (lf 120407194820755)) (node (lf 1153027620231151792) (lf 123153758814248) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12913153249393756454942) (lf 1035940072937799756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 8191048000041778364428) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 7305658332095684329492) (lf 4630814725)) (node (lf 126455515504774) (lf 954846690597830680) (lf 126455515504774) (lf 126455515504774)) (node (lf 110514274869385) (lf 900825483422728246) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1103478675661520916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139275) (lf 109960223064104) (lf 855785094605422618) (lf 139275)) (node (lf 4228243495) (lf 837755301054070812) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7822338323837052616762) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 1103509465208782916) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670547) (lf 918839882200645643) (lf 15972810840) (lf 117108525670547)) (node (lf 105015911211163) (lf 112155286749224) (lf 105015911211163) (lf 105015911211163)) (node (lf 135254024700054) (lf 136352327729216) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293455) (lf 792708307113869320) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 15436144742) (lf 882806693846089776) (lf 103914386137229)) (node (lf 1613893) (lf 1035922479140749356) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 1117009263874310228) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277119) (lf 7010501415318493364236) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3506557) (lf 855765298966937620) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1116976278525476888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 109959619084342) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 129757540335786) (lf 16443293766) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695883) (lf 11543085067) (lf 127554355527716) (lf 1695883)) (node (lf 35737416605737) (lf 8043699236229295472668) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 1008908577824047162) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 6051198663690790535176) (lf 1007707) (lf 1007707))) (node (node (lf 10268893331) (lf 1035937874518523976) (lf 7305703376888051138596) (lf 10268893331)) (node (lf 69823350956091) (lf 900825483422728232) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 1008916274405441608) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 7674728314962298044424) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 8486204919017992585240) (lf 1044942878038360132) (lf 12819095703)) (node (lf 117111478853765) (lf 9150449846254446313516) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520133) (lf 14630764634) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342663) (lf 792710506137124876) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 6051225691885624573972) (lf 286739)) (node (lf 8338730055520019054755) (lf 1008889885857595416) (lf 8560226103384309628990) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 954857687458938924) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777123) (lf 1103464381204840456) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 900803498022609030) (lf 10201686040) (lf 8560036930209727168534) (lf 900803498022609030)) (node (lf 11068262641749675245580) (lf 8043555121041219354652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939107644646129676) (lf 1035951066443415606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 1044925281758674980) (lf 1007715) (lf 1007715))) (node (node (lf 14027202705) (lf 6711328779) (lf 1507416) (lf 14027202705)) (node (lf 102266595197074) (lf 8486511165991677591580) (lf 102266595197074) (lf 102266595197074)) (node (lf 14698569923) (lf 7822338327135587500096) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 12349145096) (lf 17249018049) (lf 17249018049))) (node (node (lf 32437673631771) (lf 14228185172) (lf 828759099599880230) (lf 32437673631771)) (node (lf 21475369022) (lf 1008922871206674472) (lf 21475369022) (lf 21475369022)) (node (lf 6510321749) (lf 981896875664425036) (lf 6510321749) (lf 6510321749)) (node (lf 3326251) (lf 6051207673089068548108) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3539301) (lf 6493992585651732906004) (lf 1597587)) (node (lf 1368103) (lf 864774699795087384) (lf 1044943972181147718) (lf 1368103)) (node (lf 48933703852101) (lf 1116987274044571692) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 1103473177566429196) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112709673787525) (lf 1008892084880637963) (lf 127553684439066) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 1116978477548355612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 7822284280641524072506) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1103509463866605616) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 954865381221548043) (lf 111063962566726) (lf 1220629)) (node (lf 136352328261784) (lf 918828887084204072) (lf 136352328261784) (lf 136352328261784)) (node (lf 134154714497172) (lf 119859653066816) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227913) (lf 8560027915313891016712) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 15033171979) (lf 7453277332776530870314) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 8456536104) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 8265123246295321624660) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 91268860657676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 7231889370199221420052) (lf 13221568645)) (node (lf 57727112241189) (lf 954846692342661144) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 1008911876090232886) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 134700107235348) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385035) (lf 6711214091) (lf 8560172040397571784730) (lf 385035)) (node (lf 11879702695) (lf 8043645193033766928412) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 9150503897146556252218) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 134704133767248) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670533) (lf 981890277923356683) (lf 828753601907441700) (lf 117108525670533)) (node (lf 855787295844155546) (lf 6711328808) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769429) (lf 8043699260418551283784) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 891813890416492552) (lf 3211543) (lf 3211543))) (node (node (lf 846763051944411276) (lf 16643981319) (lf 8560145030894435418160) (lf 846763051944411276)) (node (lf 46734412161093) (lf 7084387488397454164012) (lf 46734412161093) (lf 46734412161093)) (node (lf 17181712606) (lf 136353669906516) (lf 17181712606) (lf 17181712606)) (node (lf 3408193) (lf 8560027917512914272268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3408255) (lf 7674737328758622568468) (lf 1630343)) (node (lf 11745468587) (lf 136349643374616) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 1035940071326974006) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 2007128) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433759) (lf 94566456066059) (lf 111061815083046) (lf 1433759)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 1008908579568877626) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 893021) (lf 7010429355525432049672) (lf 893021) (lf 893021))) (node (node (lf 13745439023113) (lf 954875280517398604) (lf 855785095276511268) (lf 13745439023113)) (node (lf 69823216705591) (lf 105559827677224) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961242) (lf 1035937872303915080) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359011) (lf 7674737322161552801800) (lf 3359011) (lf 3359011))) (node (node (lf 1335331) (lf 774702701744554008) (lf 999907981276201030) (lf 1335331)) (node (lf 918844288368394372) (lf 8265042159511796252716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 1117015860944076896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391821) (lf 101164465717260) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 93468420816916) (lf 1138821)) (node (lf 3020234789) (lf 7084387477402337886232) (lf 891820484265033796) (lf 3020234789)) (node (lf 8486430125394151096454) (lf 1008900881242652716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 1103473177297993736) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 85771235426332) (lf 7453340372176197894166) (lf 352267)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 126450683117622) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1103492970520854566) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 442379) (lf 107764890763326) (lf 1812111379)) (node (lf 169328146415636) (lf 1035913683048103964) (lf 169328146415636) (lf 169328146415636)) (node (lf 51132995625029) (lf 8486421113790339317824) (lf 51132995625029) (lf 51132995625029)) (node (lf 3187075) (lf 111059801817096) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 116556688949259) (lf 8560081975002093977638) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 1117009263874179112) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820701) (lf 1008918473428697164) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 6051225687487578062860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 109961363914776) (lf 999913472794493008) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 954865381221548086) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 1103492968776024076) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293049477) (lf 10469212171) (lf 7453223280784909303834) (lf 95118293049477)) (node (lf 1433647) (lf 7527109337371195686940) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 8486367067296275890234) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 134703463465030) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 102263910334522) (lf 13556711498) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 94564711235624) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967005335) (lf 9150593972437638709312) (lf 14967005335) (lf 14967005335)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 126452897726564) (lf 101166478983210) (lf 15944730714125)) (node (lf 13624713411) (lf 1032232) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 981901275455766612) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473719) (lf 107761535320076) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 8560054943508725055508) (lf 11074183301)) (node (lf 26940786647049) (lf 119856968712216) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747652) (lf 1116998268757737526) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906463915) (lf 16442933274) (lf 15906463915) (lf 15906463915))) (node (node (lf 81605370723245044590002182) (lf 8456044555) (lf 1044919782925336602) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 9150449837458353291292) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395921) (lf 954865382295502906) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303956299961) (lf 76974940848136) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 954848892909928580) (lf 12886007872) (lf 8560036937906308562980) (lf 954848892909928580)) (node (lf 12685107373) (lf 8456159272) (lf 12685107373) (lf 12685107373)) (node (lf 66526426865689) (lf 8043735289215570313288) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326231) (lf 1044936277747367944) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1106046) (lf 891817192172601406) (lf 4228112411)) (node (lf 55531042021381) (lf 837764095402262572) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024067) (lf 123159932829786) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 7010528436916257636364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 83571943604235) (lf 828747003898052630) (lf 79790579942186610048679940)) (node (lf 102816082649251) (lf 918820090991149084) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 1008922871206674486) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 1103473179177041956) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 105562444922934) (lf 111062083518506) (lf 1187857)) (node (lf 97318457409680) (lf 8265096193911231774748) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 126456320278586) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 666607517547266056) (lf 2105533) (lf 2105533))) (node (node (lf 1261056275853262868) (lf 112159246549068) (lf 936849888569327652) (lf 1261056275853262868)) (node (lf 96114251527134608856825886) (lf 918844280247222312) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066907) (lf 126457259802696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 909801897425715208) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 7084324427007554584600) (lf 122058139484248) (lf 3422871587)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 136354475212896) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 7453367388276404027404) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 108861583835156) (lf 1138823)) (node (lf 6778363941) (lf 8043618169236979400728) (lf 936856480538820676) (lf 6778363941)) (node (lf 57729259987013) (lf 1035922479141126188) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1103490769484300296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 85771235541020) (lf 93468823470106) (lf 1400971)) (node (lf 103915460059277) (lf 900805692213346332) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 15435874358) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1103478677137915946) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 9060728886) (lf 12751405118) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 126454307012636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 8043735284817523802176) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 6125057697579801018376) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 14630469643) (lf 8560145025396877279270) (lf 120407194837147)) (node (lf 141300197695665) (lf 119855223881768) (lf 141300197695665) (lf 141300197695665)) (node (lf 69825498701915) (lf 1008918475173527628) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 828747003226963980) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 8560027921910960783380) (lf 2483134469)) (node (lf 127005338427555) (lf 9150503878454858579992) (lf 1071984262045827160) (lf 127005338427555)) (node (lf 57729796874249) (lf 1035930175722176566) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 1103472078591655956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6346382602072256233604) (lf 85770967695388) (lf 6494019610548032061466) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 837755299309240348) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7822320309438543102010) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 127555697860712) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704425477) (lf 12483387450) (lf 13959364688) (lf 5704425477)) (node (lf 103916399648923) (lf 94566456066088) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577716375) (lf 1116998268758032448) (lf 16577716375) (lf 16577716375)) (node (lf 3326221) (lf 7453250292487068925960) (lf 3326221) (lf 3326221))) (node (node (lf 10478164980977407000588) (lf 819211) (lf 8560172049193664806954) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 954857684640120876) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517712) (lf 9150593983432754987092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 9395961868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3391869) (lf 792714904183635988) (lf 1105927)) (node (lf 10920940892388331929636) (lf 9150593950447406153752) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044949476249747592) (lf 1008916274136809526) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15235375275) (lf 2007224) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 954857684640038923) (lf 108862657576996) (lf 1433745)) (node (lf 16040583343) (lf 109961632350236) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 8265123232001670463546) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284664) (lf 7453115184498247565320) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84022336846697872777953286) (lf 1116998270033264704) (lf 765702102512386084) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 102261292744744) (lf 12684992669) (lf 12684992669)) (node (lf 66526426767385) (lf 9150539933640156676168) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 7674701293364533772296) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 136348771008632) (lf 1044939579503476798) (lf 6375858207)) (node (lf 117111478853827) (lf 7527136367765052981292) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 1117012562409193562) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 8560054939110678544396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014209030) (lf 864774700399067160) (lf 108861718052886) (lf 79791760605869320014209030)) (node (lf 6862972516324592599178) (lf 1035913683047612444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1117009263874179126) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 134702523777060) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 3288473609) (lf 116557292929078) (lf 111062486171696) (lf 3288473609)) (node (lf 1466419) (lf 9150539909450900865052) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1116994970625966138) (lf 6107586579) (lf 6107586579)) (node (lf 140753864851644) (lf 675614716802023432) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 101715094462601) (lf 1117004866834595916) (lf 8560145024297365651492) (lf 101715094462601)) (node (lf 864796144299262110) (lf 954875276826345512) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122060489244826) (lf 8043735291414593568844) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408169) (lf 936823495189987336) (lf 3408169) (lf 3408169))) (node (node (lf 11476967587) (lf 8264916047727113371672) (lf 7674728344649111994430) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 112161729380396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616163) (lf 126452293746788) (lf 61029942616163) (lf 61029942616163)) (node (lf 3424597) (lf 999876089399148556) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286727) (lf 3227993) (lf 7453160227091591118868) (lf 286727)) (node (lf 15235080355) (lf 837753097467379736) (lf 7674755366246876266558) (lf 15235080355)) (node (lf 13490512067) (lf 8486457131592242069548) (lf 13490512067) (lf 13490512067)) (node (lf 108203214782563847118798886) (lf 16644030584) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379382255801213173892) (lf 1035911486239457304) (lf 6493992586751244533782) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1117012562409111606) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 909817292937314340) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 123151745204235) (lf 13289062470) (lf 14026940557)) (node (lf 3959873587) (lf 9150566931048665137180) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 109964048269376) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 90169080578056) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101165338640520) (lf 116554944118795) (lf 999889283538681892) (lf 101165338640520)) (node (lf 105015844126878) (lf 13690830888) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241869909) (lf 9150539935839179931724) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 8560289124092278980616) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3424613) (lf 130851816718356) (lf 1335435)) (node (lf 11074289796) (lf 7527136356769936703512) (lf 8560289157077627813956) (lf 11074289796)) (node (lf 57730333745223) (lf 1035922480751755308) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394310) (lf 16442818572) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 918820095219302428) (lf 111061009776666) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 85768618295324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 136347898544182) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 1103492971191943216) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 114362363281476) (lf 12013756563)) (node (lf 136352328261784) (lf 94561624227880) (lf 136352328261784) (lf 136352328261784)) (node (lf 12544200349672429617172) (lf 954868682575216704) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 123152013983755) (lf 1044926379995103270) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 126450683117608) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321435) (lf 136353133035596) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 8559982881516640485388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 7674593213570546450452) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8486457120597125791768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 918839882200645686) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 134702523645972) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 116557292929064) (lf 909828290133966874) (lf 253969)) (node (lf 7449468967) (lf 7379562406379015110684) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 8265060181606887161914) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 1103512763743715396) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657349) (lf 954868679756480519) (lf 127558247841886) (lf 86321931657349)) (node (lf 102816351084699) (lf 116553870131240) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830006422) (lf 12885934144) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195157) (lf 8560081958509419560968) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 15435874315) (lf 936849889374634032) (lf 86321998758028)) (node (lf 42336097181763) (lf 11543167020) (lf 42336097181763) (lf 42336097181763)) (node (lf 141302345490641) (lf 116556689080404) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 7305649320498383061004) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3539325) (lf 7305793440084505690132) (lf 1122439)) (node (lf 10994466657705893576714) (lf 83571340247064) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 954875276826345526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857051963562) (lf 16443326538) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 11543863340) (lf 96768163708966) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 8265060165114212745244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 8486511182484352008250) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 6124985639985762959368) (lf 1007675) (lf 1007675))) (node (node (lf 10671562903) (lf 13422878792) (lf 7674638258362913259556) (lf 10671562903)) (node (lf 35738356211759) (lf 918839882200645672) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 123158724870216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 882780299661443080) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 85772107743256) (lf 1071964475802632260) (lf 14966579351)) (node (lf 117111747289221) (lf 864785694911365164) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162520101) (lf 1117012562812010586) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195211) (lf 8560081960708442816524) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 693635712381304852) (lf 548899)) (node (lf 1351717) (lf 83569595039768) (lf 1044939574134636606) (lf 1351717)) (node (lf 15503794375) (lf 8265123224305089069100) (lf 15503794375) (lf 15503794375)) (node (lf 128108608643271) (lf 1103466580228128776) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1138699) (lf 1116976279532273688) (lf 6494019608349008805910) (lf 1138699)) (node (lf 11068532857727317475340) (lf 8264916049926136627228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 15033172022) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007699) (lf 1103478676869480486) (lf 1007699) (lf 1007699))) (node (node (lf 936845489248239752) (lf 9328951350) (lf 14899675230) (lf 936845489248239752)) (node (lf 3422855189) (lf 123155772080156) (lf 3422855189) (lf 3422855189)) (node (lf 14698569875) (lf 8043699256020504772672) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 104462731952136) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 14227767307) (lf 7305703377987562766374) (lf 50031738724379)) (node (lf 21475369008) (lf 116554944118824) (lf 21475369008) (lf 21475369008)) (node (lf 6510321741) (lf 119860458373196) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 6272568601973985820684) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3359079) (lf 828752501322055700) (lf 1597603)) (node (lf 30239321546787) (lf 7822320290746845429784) (lf 8560226109981379395658) (lf 30239321546787)) (node (lf 57729796874309) (lf 864793387331960886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 765688910721662988) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 1008892087766876188) (lf 6125057707475405668378) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 85770363125788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 8043645209526441345082) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 1103512762401538096) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1946329107) (lf 981886979388424203) (lf 114362497499206) (lf 1946329107)) (node (lf 1531963) (lf 954857684640038952) (lf 1531963) (lf 1531963)) (node (lf 1098995421161226388) (lf 9150566950839874437184) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 6494001586253917896712) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539944263818) (lf 1117015861950873696) (lf 792726998811541546) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 15435874344) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 981901273710936148) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 93467883945996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7453250299084138692628) (lf 10000375941)) (node (lf 26940786663433) (lf 8265123213309972791320) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 105559827677238) (lf 114912455598217) (lf 114912455598217)) (node (lf 16644907208) (lf 1103509461987557396) (lf 16644907208) (lf 16644907208))) (node (node (lf 647175) (lf 1105960) (lf 7674755346455666966554) (lf 647175)) (node (lf 12819243183) (lf 8265006121918684200988) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 918836587021303866) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 1103509466014089296) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 702645114753925252) (lf 1008911876090232843) (lf 7305658340891777351716) (lf 702645114753925252)) (node (lf 846779546229620890) (lf 126450682740776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287332377) (lf 8265060189303468556360) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 909828288926007304) (lf 3227927) (lf 3227927))) (node (node (lf 103364630315148) (lf 16644104312) (lf 999895880608448560) (lf 103364630315148)) (node (lf 55530505183301) (lf 7822257251347178405932) (lf 55530505183301) (lf 55530505183301)) (node (lf 17181712592) (lf 14228111444) (lf 17181712592) (lf 17181712592)) (node (lf 3440961) (lf 6272640659568023879692) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3441023) (lf 8560226080294565445652) (lf 1122313)) (node (lf 102815948431523) (lf 774704900767809564) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 13690830902) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 16443490398) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 102263641554998) (lf 11140792358) (lf 1695903)) (node (lf 106114751766673) (lf 9150503880653881835548) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 12483067962) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208915397443676) (lf 7231790284410349322248) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 48929945346069) (lf 981896874993221643) (lf 882806693040783396) (lf 48929945346069)) (node (lf 69823216705583) (lf 1035933474257109032) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357895706) (lf 13422592072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227941) (lf 891787498916200456) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 837753097467265048) (lf 1044943977549987910) (lf 2617548835)) (node (lf 954873085387358340) (lf 109962706092076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930162274341) (lf 123153758847072) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457357) (lf 1044936278015803404) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 12349243412) (lf 1204357)) (node (lf 55528357437477) (lf 7379535382582227583000) (lf 8560181070686570725444) (lf 55528357437477)) (node (lf 1646665) (lf 123156845821996) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1103478674856214536) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 614411) (lf 774704907143184412) (lf 1044917583902081046) (lf 614411)) (node (lf 130304007577771) (lf 774704906270769180) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 819254) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1103496269055787046) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1138742) (lf 108864402407486) (lf 1812127763)) (node (lf 20669825044) (lf 10469802012) (lf 20669825044) (lf 20669825044)) (node (lf 51132995624981) (lf 112163071557696) (lf 51132995624981) (lf 51132995624981)) (node (lf 3195139) (lf 114358336749576) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 116557561708628) (lf 936849888703545382) (lf 85232590957989897410068490)) (node (lf 141300197744825) (lf 116556688949288) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241755165) (lf 8486511192379956658252) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 6125012663782550487052) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3539303) (lf 7453223277486374420500) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 9150485864056349065240) (lf 1044949469739286608) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 981886979388424246) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 909804098797781004) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479093893) (lf 10470121500) (lf 8560027925209495666714) (lf 112710479093893)) (node (lf 3288719403) (lf 7822257242551085383708) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 105565599039546) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 16443179096) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704458261) (lf 1035930177937129530) (lf 122059347443786) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 1035922479140667432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14161600663) (lf 1008911878103760960) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 747672310840082440) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069845) (lf 126453166162020) (lf 1044936280029069354) (lf 51129237069845)) (node (lf 14161584323) (lf 837764092583657516) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1008922871475208276) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 108861046964236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 828759098391920660) (lf 13221666949)) (node (lf 57727649128485) (lf 1008889886126374936) (lf 57727649128485) (lf 57727649128485)) (node (lf 936859236700815496) (lf 105561572507702) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040878283) (lf 738675009538785306) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 94561624227851) (lf 91270471270436) (lf 1187979)) (node (lf 16040452267) (lf 864776898818342940) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 116560715481146) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775456441) (lf 6051162634893771505672) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954848893111279748) (lf 12885426187) (lf 7010528450110397169700) (lf 954848893111279748)) (node (lf 12685107357) (lf 864793387331960872) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769417) (lf 8265096218100487585864) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408153) (lf 7231979435594699227144) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 1032203) (lf 909831590682116158) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 102266124582956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 9150593986731289870426) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 7305676342096147333132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352395) (lf 90170020102166) (lf 79791760533807327459983364)) (node (lf 11745452195) (lf 954848888546983964) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 116554944118838) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1103475378200330276) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 109960223064118) (lf 11409227818) (lf 1140957193)) (node (lf 864788446912544912) (lf 954848889621086236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933443) (lf 1035930177333149754) (lf 5704933443) (lf 5704933443)) (node (lf 2007277) (lf 82472499068936) (lf 2007277) (lf 2007277))) (node (node (lf 1261056275853246472) (lf 112159514984524) (lf 101166076330020) (lf 1261056275853246472)) (node (lf 96114251522628260181950494) (lf 954873077803057192) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 136352864600136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 8191264170624869285896) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 7379472332187444281368) (lf 127555697705048) (lf 6644097059)) (node (lf 56629748359235) (lf 8043699245025388494892) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134568224772871192612) (lf 15033417824) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342673) (lf 7453376395475658784780) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 111060607123476) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 837753100285984792) (lf 8191291225207982391364) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 11543543852) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 1103496267042521096) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 837755296490422283) (lf 12349292570) (lf 1663115)) (node (lf 97318390243469) (lf 918820090991263772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 1117019159478976566) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007251) (lf 1103509463463952426) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 8456159243) (lf 122058542137406) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 9150620974244193681436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544200349672429731908) (lf 8265096213702441074752) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3318163) (lf 6272631650169745866760) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 14630871130) (lf 7674737338654227218470) (lf 102814874558611)) (node (lf 869299194305118384) (lf 123152013983784) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825498701903) (lf 13691027532) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 7010456379322219577356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 6494001592850987663380) (lf 4630618117)) (node (lf 95668720124038) (lf 918817895323631640) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745161) (lf 12482723894) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 738671711003901972) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7526974222789667537028) (lf 85770362912779) (lf 828755800259641370) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 8486340029205837201436) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 8265042167208377647162) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 134706147819630) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980732527781374738436) (lf 1116994971229945914) (lf 127557308317776) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 102258474139688) (lf 103916399583387) (lf 103916399583387)) (node (lf 135254830104774) (lf 105561572802624) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162383) (lf 765686709349597192) (lf 3162383) (lf 3162383))) (node (node (lf 1279072873654419468) (lf 1138788) (lf 909820589123387434) (lf 1279072873654419468)) (node (lf 14161633475) (lf 981879282806997036) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348696) (lf 1008922873220038740) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 127552744914956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3416479) (lf 909828289731313684) (lf 73735)) (node (lf 10920940888539839889416) (lf 1008889887871205400) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663051) (lf 109957874253878) (lf 1663051) (lf 1663051)) (node (lf 130857723248842) (lf 1507451) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 981879282806915083) (lf 111061680865316) (lf 1695889)) (node (lf 8781505959783715651750) (lf 9150485866255372320796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 119859250413626) (lf 123709085573321) (lf 123709085573321)) (node (lf 1121531563521933496) (lf 630578720528236552) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256524826167014998022) (lf 105561572507659) (lf 8560054952304818077732) (lf 10256524826167014998022)) (node (lf 864795044787617948) (lf 12482723880) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12691792317210304249880) (lf 954873080621727816) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244315) (lf 855758701897170952) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 702645108377616408) (lf 891820490707484740) (lf 10671579287)) (node (lf 117111747289283) (lf 864785693166534700) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 119855223963738) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 8781415867995595816972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 84122371432581) (lf 954846692946640920) (lf 111060741341206) (lf 84122371432581)) (node (lf 1417261) (lf 10469310492) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 116556688949302) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 101166076616740) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 116553870131211) (lf 11811881008) (lf 5435957257)) (node (lf 450611) (lf 954848891365916700) (lf 450611) (lf 450611)) (node (lf 1745107) (lf 7822320312737077985344) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 84671522357256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094446217) (lf 112158642372619) (lf 7453367401470543560740) (lf 101715094446217)) (node (lf 105565935583406) (lf 981896874993221672) (lf 105565935583406) (lf 105565935583406)) (node (lf 122060489179290) (lf 8265096220299510841420) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457321) (lf 8191291192222633558024) (lf 3457321) (lf 3457321))) (node (node (lf 12013838499) (lf 774702705502683160) (lf 882809986475393086) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 918828890439909420) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616103) (lf 16643981412) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 1044912086343942156) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p37611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8da421c85f10861a629a9c365167d4cc602f824b006e01d241cc33106e51de602f8839102e1de411a800d00064cc241cc05f0e621d4c9a947c590721f129e0c0db01da0be29dfc27f05e14ef614f82faa777045c0e9809506620c640c893a727734d343af53b7875a12b499bc01101aa4cdc38b53b5902e1e2a3ecc8470fb14ece0fe82aea76304649b847e58f921f923b8c77101a90a66028829903fa08829d7c74101a94eb69cb838ea757017c07b80a500ee4ea69b38738a74f045c0ae426586620992990c06b26414e9604a8264a7470d941c553a190da1eee42f87baa73f20e43c4539d8f16205c39d539b81ea0be29ccc105053e0bc29acc099020a0a7c9ac5397909a1f3a9cac5b5099615129c9c29f05e908fe166823ea7231b349c7c6ef1096217c42e477f907e1dfa9c6c40f0a914c3e27a85550b0e4c3a391c72310014c861669320a71713c42df53898d6e1b32999d3330f0d4e1e436880b90be202a9c2c6bb0d9a0c6c128838aa70716642a152f7a69a1e1a3dcd2f70f712136427884c8e8b1d1406a47fb90be1fea95bc30106251e0e3c192b705cd4e061c592fda5fa1ee29bfc30106214df6318925ea6f70c1c1b6833690d321ac43493068e8f1d1c42c872aa6f30c0419b87b910d621243665377898603ca9bac4cf0b694dce0f083868e3f040c38f537180d207940b4536586024d929b7c0d5266e1e129b6c8570f054dae0818084a6d3211c3ba5367908e1cb298dc063049e4c6a0afc06102bd4d2e030934aa6cb0c449748336a6c721ac3dc536181de0e1a9afc31126bb4c14366479d8f0a1e74174531b806a01d239bc8590e6d1e6e3cd82e8a4c71a64377926310811c1698d8704a6b74c6c98347278e4e21a4976535980a202f23b9c09500c607cc9aa82670ee64d5e42c87848fc7018c9aa47718e7e215c39a471f8132011c05e4715808e01240e640058ee21de438a871f0e521f8c00247438e860352002c00500f11f7e42387dea6ab07cc11b535380ea00040ae535180964a3a3cec8590f394d3e04f84bd01e54d36423874ea69703543a1871b8e361d3c0b142eb81aa1d1417587a18e3e1e82002c00507f91d2e42b874aa69305ac042534785b24d16035823ea68720e43b0534188820fb299fc44b267b05f42a2533b90ae1dc299cc06701091d7642c875c8fb7215c3ed533790b21d020d7c09b035d4cd61ca838301b60bc2999c71b0e9e057a3a8c75110721dda998c15d00ea1d2c42b8728a65f21643a3532d889214fa995c71f0ef14ca6023808484571de406a871f0e89088e1118019045506c604d81b0a64f07cc11a41b1824206c23cdc0d50f36215c39f532581b603741c3532380d60b64990c1fb047d022e033808aa63f1adc381924b0d9549e60269278a63b1c0c98dc8690e4e216e42d86eea633042417a5317813606c2926c3f50a890e0635b924c86ff0e04076837e8f6f1acc1f0852a8e4b1c943db52e9a5d21ee298ac6b30db94c4e10282070d5d4b4e1ad92d2a6231ac432286daa61f148440086cf0e471c8c429530d8b2216fa985c0b1094d4c260c781b8a60f1adc976530590961e9642f87a48e43213439087cf07154c0e170838aa603207c39187d107194bfe94e8030a5fb1c9c3e552fb80a2089297cc6bf0e094bde39387cb07194bd61c6831d25e71f2c3d7c86b0f5d4bc63fd885f10354bbe35984ff029214b2976c6e30e091e9e3d3838d0e421f3a975c86925d321ac3d152e786264a7e377929f0f4d4b9620983c2a5c70bfc119831a908b211434c47fd909e1ff2404c80910d61d8a970c05504494b7e40788210f7d4b763fc92db90d6202296cc7210f660c7296bc76725ab213c3d352d38162072a968c69d24d14b3e3388473093d4b362de84f1909a213c40e44e989d2037c27852cb8d7e0dac18d52c9802e00b41f552c783fe07f41a752c580ce042404252c3823a053a941c3bb25054b0608c814ea57f367c6d386311b454af695e8f7d08463dba370c70b0dc14af69568f81084e3db295dc14f0056089a95cc2e90ee24ade42b879aa56b0d541a752b381b6037c2da52b18d8a1b7a957c3590df94ab621c84211ee14aae3f092a990721d42953c4150c33183c30c86aea54b03940758030a54717e4950c6ef104e4a7e4278860a53b07fc10086ae8a831b1c2a0806d098a105294dc6c50db54a66614929786aa33e294ac4cf01e54a4e35186a90a854a4636186de97cb2f941aa8cb8a51f019c2298088a51b1ac4370528b898213ba944c06702120222943c06708a20222942c2d10d054a0e04f84c508f5151e2a386a50a814a062e386fca4ff1c3c37e527d8a861504363927aa4e7027c1da9272a4f712fc036844107661052938c4bf24e149e6033810b089e022293bc067097e112420a527580ce042c2278086a4e7124425e847aa4e31124277526f8dde0e2c42e885f0f9949b635d855b0d9d49ae1ae86fca4d30d6c37e52678ad64996377880924c721ac42d5261840609f292fc6cd0be64976425882590be209292dc6ef0f2a20fc43152598d3e495e33a86fca4ab16142b65253823e04a40e4525189be139c079524f8d6e1b8c315862d0c5e19dc926c6cd0e06492e424924990d621a2923c1290359491632185570da1490e35d86cea483140c2828030a47f1b9c18383630669091e10182d3048d) (ReplayFast.packedGroup 6 0x504e08c8168855b3ee484882ad203d50460e9940f822e057aa06c5d324bd0ab601d80a485530ab437d82a8a81743b40f9879d04fe0a0411190dea80708841008664a7d344b422493eca7c70ecc22183eea79719c437e479d856e1e729e3d2a10bed4eae083849b01814e761d983eea6f707c401b8267278e01d29bcc673055d4dae01e81f126cb02949ce8266a6674ccc133535ba69a057a3cec79d04cd4d5637793518fa60e32994c3b9076e1aba993c2dd07094c7e03a931b8e521d2c0af52f986364af63d787a2a577012499c52a7836a4a9a958c44b27d94ab69b4931aa54f04543e14377822e058a0eec1dd06ed1dd615b87748ee302443b8422b80c608aa382c6e30e094a6e35d9378a4ab01b4953400580ca00122a0c5410a851f0e16087c284cb0254132486b8dc64d6a433c09127550e06371838090cb1ac495848638c5e4af2430c0552575217e03693e290b30424994485781224f2a3b9c2bf0ee5213e3739364908f1b9c9bd48458dc64c7a420c6e325f120fe21d92ac80f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e456f8dca15ba2b5c6e50ad506460498190846b018c11a40a9812202a2133c09504cd064e0498192832f024c0cb43ff80ca0ffa1fec06507f9029604880a488cb025c23243fb80ca0fea201c065080510060328400832b024c0ca423b80c608ea11bc063046d08e6031823882c701840b1416180c205820aec06102b9029e04880a684d302541344467812e119a380c6e30e010cd637383348ae31b942b8456d8dca15b241ec6e524a90cee373833a86731b9c19c43378dce0cda381c6e30e051c2637187088e0f1b8c383483b8d624a6a042c069010920ce4278844904f213c41947b3909e1eca410c84f104d201e42f88408fdb217c3f6479190be1e423b2c85f0ec91c6642387188fab211c403476f908e1dba3a4c8470e911cfe42b873e8e27215c38947d38faa1f4a3e0c7d50f811eb63ea87ac8f331f543cc47818faa1e023b5c7d50ed51d663ea8758903f208440f480f9042203a400c82110011fc641087f08ed320843b44835907e20d23f7c83f0fdd20a641f88288d3321ac34c41f990d607e2417c86b105d1f263e4883c90331f2440c47f78f921fda40bc81710751c5e42c87168faf21643eb46ef90ce1bba42ec8650ddd210642e86ee8edb218c377471d90c21bba34cc8410d3107e63b681f880231c7400847198e32004238bc71700211c4e3898010a637018c99353158206011c99c423f80d608fa948c6c326214a2636293148dc31ac437052878d624a42938c0552585498602c9286a48f042c938447b813e11ea061c0990185030604c80c0848701ac121424180d60902122c06b048909f604e827ca35b027493046db8d621b6a296c6b30a591056036841482d301a40b4408780ce021a046c067011902fe04c80be817b026405e45318d6614c2295c6b30a5514be359852e8113019c04446df8d621b7a36ec6b10db91e5604d9246835b026c0d641ab813606aa3c5c17b27611e1602592888f07042c9a8424780d6091a06ac0d522311dd63c1826681ab43f406a90f48e83177c018472d893613aa38dc7a9107e1e5206ac78b0e36035487690a700d246b480f817b2211035687690a703e6018c04a82bb00d2075419882690f0e1e1442388590e5a1dd43a091ad203e04640b481e71e2a03f412780d526aa17ec89b93e9096e44cc896927b226a449401c843500f146b615d809503e60cc4134878510b21d043c388470eea1cb438c81d500c6045478a80fd049e00d406a9355002201e425485fb07560fdc20b84152259464607e931a8f1743f438d90ed0f1643d241cc67505551e2e41c90a70f164422861c11102321f0c848cfb9036a407a3c5c1f30f160a0c7dc478b82fa0aec7dc80f90f1606d48488049203d1e2e04a833104d21e2c40b873b0f860004052509183663ee40da92c1203d20e63a791088f8702540ea8331280606423a7c04700d24daa38dd1190e9e430c8c891ad2122024c0ea8331022e018c16281f306321c6a3a7d0ed21ea41fc853831903b207cc04a82bb066209a43c38785108e21643a787c3274e20e40b5940987120c8c8845349808e040c0339348a74f07540318319274d501608b933380c24cca9a5c09328090dde9a581630b461d4c1d38376a80f013c0a7471b84d21c6c3c35405832e500e3b08268a73f16d43e3c5070b011d869cf8760874f205c3e3439f874e1bd41cf52c580964b12042c04901091d6e42b875aa803024407c828b007a02929ffc2b127fb041417c53fb805a0fc29fcc09b03c64f829fbc1e30a854fd616682f4a7e707ec11253f182ce15129f7c40f0a894dbe9b78268a4eb013493a53ed80ce012c04453eb899618b29f4c101095e03529b5c17d26d54f9e222853ea777018c9dd53e58212008400c93e3889602229f0c10d098203ca3b8c77101514f7e54c836b156102160bc8084a7bb0b4417c53db820e073a9ecc0f3020a073a9ebc7db0e514c9e15f93268fcf1f7442c87e6a7ab027416580f2a7a70b3c1c353d1820a4f3e03582cd01e54f3606f80f105e91de618c8778a79700cc05453c981be0be29e3d3670f0d12ae255805f076210941fe47f38fe613629e2c27f05e94f0e06d80ed05e91cfe39f80d485d309fc174422b8456)) (q (ReplayFast.packedGroup 6 0xe549cc90b5059e0afc9df937a80fb442403e81d301a2092c80382cf057e07cc1ca8fb907f243f2803d0952211034603e81d1059e0afc0f980d11f7200cc03a872926da09a4197838681a301f4082809903ae03440e882cf057e401c89b8069219e4a54a1584cb227644cc8968603084a00143f15095872a0b3c9cc90de80fb0afc0f9806300fa094c84a9108a273110c20a5095a12a0e5416780950e8a4ed4868d0d104cd425684a9430a1fb5024868c27f05e5425608680df059e44e489984b1095a44ec87e912c80fb425488481f3057e01f4133827f04d20cbc1679334a12b425488450cf80d207940795095a12a1ca415f81f326da099c13f8105059e0e541785095820a0b3c99893fd072a4e4c8b940018002429a81bd0cf087643420cac39b0df9000676e90ed00860004082911928860afc0f9809500c60cc413487870f124d5c03e934d26861f149d7824b03290fe6848918120fd0006a219119008643b476e800104960fe415f81f3012a018c19882690f0e1e249ab934d26861f149d78195a74e40dc83f81192302065484a8389221205ec19151818366437c884805522ff04640bd814ea06f4244a198115203d3f267e492a7206d0fe61fc8f7b22f50fe615f81f3012a018c19882690f0e1e249ab934d26861f149d793a720fe0fe4a1981950222045480f909507124ef486f509586620dd488485a302f644dc7fac1e702d10fe60d9935921bd0006a2190ed1dba0afc0f9800100fa09a4198911880fb0afc04a80630f0e4d5c9b39369275e01d403e87e3095200e4019841707f217ec7fa940b1fed000602190ed1dba000488c4ff98ce21992000c2bf03e602540318331000209a40d9878726ae4d649b39369275e4cc403a807d0fc612a401c841707f217ec8bf940b23013b760218ff91db9422e08480ca9ff33fe484542ad85e209fc13393b50e760ab27c9cf932211032e02480caa11750c4884505fa78a099a803c1d320fd3b760218edd1ff3042478a4edd9dba429a7bdc29f04453b7687680431dba3ddc78a9119057e4dac0f992a727763dec042905f206e05f49624f7ba00e422c962817f21253dde05082bf03e6424478a9119066209a43c3934d274e021483f4edd9dba3c5487681f31eee43b40218f7b1ff23e4c8eb4ff99ef651247bd9095057e07cc8eb9443280a099c13f871f03920e6c17d4f7b83e61f0c9dd81151ef63e4c042905e9f27019c0be88589ef7401ca2390929eef3fc43e193bb022a3e4c0428f8a9dbb010c87682bf03e602540318ff9288651047ad8edd06620264a1d826905461e1c9ab934d275e4e9c2548efb00d203cc0f38f770976509c7bd5441857e07cca2294411fe15116a2181b3057e07cc04a80630e3e09fc1339357288a4ebaa24d1d7288f019c0bf8858a88b06cc38f82a3095250e6a1386629ff343b402182d11ff23b74a22943a9ff3510c16882bf03e602540318ff9288e3fc47fd909106620124134878726ae4d349d793a709723e4c7fb81790892021a7fcc2d1057e07cc031944728723fe2a23c2d103661c7ca22c2a30cc5510e0ea9118a8834244198808504d23e4ca1fc787287b4d349d3543b83661c7c78a5439812a3fc47fd833103aa12c49b754378ba617da006c2c30e850006006872900ea000400187c2801b0cc4160875b26da50cc0068268a86b0e6437e5433866207540c85431872a50be16782f8a85b0dec079542b859e07a49f0542983d24a52a13c683284b1764332542389fe1edaa10c3ad07f5507e33982b0a83b133c199529585ba4a52a0dc5d90c55505e0429092a6d70a1c9b55409806603dc9b253e986020cd2947c10b251d4ede0178226a6670c443d287cd07154c960af9261a5520042153c2a7054a1bf2892c3970df943f630a86828fe700bc1f6479da57208da021d0fd008643d239fc73f0fe5010e02190a686670b7434140cb82fe4ce2021d0ed03e60adc0658249049e09440218fb91e2a437c8849139050603e40258267276a1cec156817f10c2022c0d98451014a00fc892404384a2093c12481f300c60adc04a8f1521be442489c8103008e4c54044817f02fa1e0c930844b203e41fc8999125225a04540e9810100864eda06ac0210441032e87681f3019603f406a8fb905061e7206ad10901aa032c199931b203e1e2c98fd07f02e244d298dc17322690cce06590ed01aa0ccc884940921be014407e82b70f1641fc0e98117226a4c9413f931f020e4c6c899531f8f1641fc060811703a64c6c899849b224a00e498f531b822e074c21d931b00f94c960f993329cd306443b082688667032ca0490df00a239a487681f300c60adc04a80d5203e04548c880350e521cac99d936d0e264cbc11a87e304ce09a42ea86c104fe0ccc9f4832f03664c9405e540f899a502e1d98414a7d34fa409f540981fa0adc140937aa7d34dfc27b877b8d321e8a065d0ed03e60254065816b0ef63ee414180f928121dd2956c04b26711dee06593491e291dde95687868197502c07c80cb1f7118061d683fc8197502c08080cb018e03d487682b701aa026478a913300ce505c86f86010fc61ddc3bd92a90f9219ec89d82dd098603cc0f2940f20fd18063c191390c024fa2a0bc1f3056e0a04133878722124d3498a817f02fa407ca0b907ea83312740605417822a057aa0ac6730555) (q (ReplayFast.packedGroup 6 0x51f60f08345035551ee8f0843123e151e616582f49aeb18f46ba54778c6e18c46b7486990d22122a3ad25d0d990ef62848539077a1abaa34c06928d151cea2f80f301360d3aa38c6bb0d9551be9c79242a8db199c338847aa8d71c2c36283230db951a60368546a8cf01540a954658c460902a31c1d3022e0642a30c81f10b9517e04e82d501e55176941945b8ce219822afc51d0abd1d1e21a851d00ee1d1c09f5459824e4c5aa2bc3af0e2e1caaa2ac51d1811514e3e6838ca8a30a0c0f993a4a89f0164113544d822606d43afc1d326b61d7c0c8544b80b200c2a24c2ef06b219d405982ae856f0adc0f8828104cd511e07880df0482006404453dd898a4f7217dc1e1068a45ea179c2fb01ba0bcaa22d2d50f9d510e1b6924324964bb2a20c0bb039d50aea1583a8a87b133c942542ba856173aa1dc5d30be550ce2df881f10e150c638686fc82af046c0d5415182ae005c0a854198a021edaa0bc2d507095026280852aa80f041c276540586421b729eec3bb08294f162e785cd075250ac1d143f3862a1a542fb43e987d2006c1f953bd820e03029ddc2ff0f5a0c429d3c80110b94e6e2ce85850b7d4e66280852ca7271a542f8537b8ff620942f886930a3d4dce2c983d309194dbe280852ea6d70d9419c53658cee1c029a5c2ff06d60c729a4c4ff0a594d0e23983aaa66b1ef498fd2d5256d4c6e13992b4a5ef16642be52bb86c20d2a904c4730af5481e2ce856ea3af20343fe852086771a5c19d51818d6e1b3a8bdc2d5070545ce42586cea277206c40e87fb226f213429086890d9d44ce34385f0a1fb43f41895119878a17c2884c14d0a5d401e2c89006a1fb1a2c36750f589a216f2876c5010af5437e0d190d18a0e15f2867c3550df93fde2c38ff6a18f4e5c1c650c3829214b285ac13b037942569b18762a12709cc330509190b60c049b1833aa0ff4e3c365505f84e60d2281bc3010675407e9c786cea00f024c04881ba9ff7203442686ce9fef13d42b84feb85aa0d149b94fc9a5a60d6c079809903953e2e02980be9eb701541134f4f84b60ec421583fd87fa4f5c03c4f158bb2197a77dc039083e0ff49eb80769cd33fec3018ff693df011c05f48598b621f16283857a8f17077c09081aa8f1319d425247778aea1e523a2c0df0bb20cca310c2cf05e9168e0ef84a982f605a20aec1d9063205721d5c5070b4e15ea0eec2bf03e64d92068c0fb007e121c054407b835606bc094857a8003000487a404381e213aa000c001008643b403d80f501a201c407f80f722663ee48848e67214e05ac7c5804f1eee077483f8119280e071437e8169073a3f220eec1dd018e44620eec2bf03e60cc418c877681a3429c03d90ed0002010c0ee8f5b1e9e01ec07a80d1000107760f98f15221205ac03380f510b24244a188efa80f701ec85340c981b60bd203dc07b21da000402187450756010c00090ed00f61d147c584a903ba03b406481ea86eb043417a40c9a8860afc0f98063223244dc19880c9096e09a4884912d0f121f1429b8583226e4464086837505f1167e01b807886eb0e241ce839b06ea0d342cf85a30b9a33720eec16b2826510c88c8331057e07cc031809520fe077489b44a9a886010c00090ed00f61d1425481e70c411d062f08740895305ac98f853b2886043415f81f300c6446489680c9095212e49ee913a8e8b1d147c5931f0f1644223a2cf8b057e07cc031809528863fac07680db13de079c7349207241212bc3a293b520bd39a60f980631cd203224f7d4430c4327bc88c461d8c3a188435749ef83e60afc19882690f0e4d344f7907e9fd705aca09931e9f9303b41fc4f8ba636407a734d133095e44da254c069019212a40b48025002e044486187c3020a06cc07982ed017927be08b831902c50fde167838480f701ec78a42ad81da05a203dc043000201ec87640d182d64aea03dc0d102d601ea068d0a702d64b1415f81f301a24d2484889ee81a305ac962810900ce216484880d107ee0b3c1ca82ac83bb045c18c81dd269527be7f5936b22e50fde7f8936b22f503463e18fc9022a4dac7c540c9812a0b04198936e80f7042495d4001a1ea429c00080d101ee3ee400080d101fe43b402180c907ee01ea064c24b200d01ee03d800121da07cc0649119066209a43c3934d274e41fc08c910902f6501c0e2834d13dd01ee00080d1008639a403d50079ef6437a734c0ff07ef44cc1d5d109018f0b3c1ca83f880f7000406880ff21da07cc06280c70192018c0219119203e44cc1988115006a09a4734878703664d9c9b4871926b20eac86f824b00f61f8c20b83f70bf644b476ec4bf08290346853800100863b740684f9389fe14aa7bbc2a328313b768848395059e4e6a068c00121da010c76e80d122323c5484580f52776505a068c04321da000476e8f5b1e9e032407a8f77036602140684f5ba1163c5276ed0ed03e6000406480431dba3bee80f81150f86446276ec1f32122446419882690f0e4d349d3907f1f263c52068c1f301a207cc7ad8efb06624e9c97b82688eef1ddc13440d19fd61c7c13f82670f0e475ca1e909280fb07941c24001a1ea43b402181f3057e3b7400082cf00fa03447d18033218e0e541fc903700ee1ca49b690d087f3043417c40d180fa0b3c068824b216a431c1ca939881a301f48638105059e) (ReplayFast.packedGroup 6 0x884a464289a8c216fa000c917112a08844738f95000222dc45380e301320274013809b0b16063c18386e7217e3e7483a82890dde1f0419b8319268a42ea000c8e712023e5445b86e7000226142ca89a90cda160e37787ad1209000647382211f2a22dc04f8099013600042b4898912da19b405185971f3a063c2c1898092bb13842e7400191ce08847ca88b70b2a15a400086fb0e1e088407180e1070e0e8a000c09f013a026c33286a90b0200022b4c09f013200a400a8671283d000618386e70d76038c04f8099013a009c04d86650ba21764120800112ba19bc05192631f3a15a44cf495d92ee25b493184f512e1243e400851e9203026404d94a3120222da482c21d26fd2406110890f132e24044d0895d1209265e48785910b6e239c37389bf0cda1bbc40387c11096529492194ab1332063c4238996a957027c04d85838a0e265ca558582a94b26842db889501ca038c070809f013a13fc2da854325261b1ca4ac6830ccd243e2c888e70dce08842a6890f0d761b3c42588070cda26fa864c6770e05243e2a680990136243c86490b2912f212c3d292b684432254110893d112e239aa0fc4a5094613841f74909862622a63d688550d9d225e9f780e3004e4d1448b8395112e0d6404c809d004e3d6ca0f48978132026c0e388b7121222a41988896a7df026404e90190551458e2f9913790521ea285ec2ff02660c4a80ac2ff06250886110893c9fc31b1c9f74fc586da0e02468c8d10c7e26fa44bc09b112e22a27cdc28705023f82451d29f26fd08867ca88a30441229e4d0899e914709fc07180d711460bd4a53809f013a03940719137114e19c4a1c48a7914e063c4b848c190961e949bf422184fe00540138fc5292a3e6c11088c09f8b038c13f80d70132027404d8f99114642c414582f521793e6e04c809b050e0a047cd4faf9f8a0a0c8b14909813a24247d781b520293ebe04c809d1f5d44de4cf88b70132027404d818f014623047cd82811f3142ce2c6854d10ba1c74400913692ef19b44bb4f9586b6526a4eec4f50a41268604f809b1175246e29088f5862623a63d688029183026404e809b1f2a42c414190b2917714042c048a3802a009c1104897a94a0c64839489581c6038447488a311ea22541c38896913b00cc03a4897804a03840b491030642246c45d489591ea228c474893d004a03840b4815901c6035c04c809d06fa227418389a112362254460831d0f621e94188820f042a225c17c82a891831afc460460d8c1a1aba4d0d4b311760c1c04f809b13ba1f0419b818f0f8e26824eec09b10e627744d0818f2189277604f809b0a0e160c4ee8599108152ce07280e3013e0274a4c86f328712276a53889d1209246e0bd88a891eb24f448d88f4a94b026c84d491b914624f4a52870d123552be11382b0a94b03840128169213a228c4e9491b92360db44ee509d86425262490c76d105217c2484c09d0136427247ac90912420d9447a52d9855e038c06b82f8a033005401382269f6752dc36649618dce201a455c8af2141227604d889d031e4282451c0e1294e23a449e80e3294a228c455838712c1269635d94b892c3529c48289a51153026445488afa03206d47d948a381c252949a488e9127a038c04d88af06fa228c44e88f5031e24841b290a09147228c484c36312c1228e0ac88a3031e22a604d90a091471aec18386e7013e027445488a309ea161c1b1831d0f62210c40385d10cd21992457c0e1294a4d24474893d02b2038c457870f0b9a16641c3891712121aec18388c106da4c1c805d2d910dd242604d818f1212265c1b690a09213063c2c584f50ada20443e0884713b122cea5b831c915f52949a488e9127a22bc44e8909031e22ca457d349013622bc0c794af130a04ec80554af831e4d240ac94b306da52bc4cb48b3813642aa457c6bb060e1b9c45788a90b0a13d42a6924310961e94421880726fe179c459495d831e2572a5cc31d0d9e52de3928854a96b1e141d454b38d760c1c0c7833725b21ef2a57c09b0a9a42aaa52c12d294e24f40ac94af294a2412a57d4af127a23a4a59889c921f19b448754af91d224f40ac94af2967063ca59496186da2582a59c0e1004a05a40bd895ca96313bc25154af825a52841b688c0a95b0c0497354ab8b320db443554a98b3a15b2a53c09f01361f1aa52d4a1134b0db44d2495d8136427a4acc03300ee4ea442b48e9927a0094070816902b2026404d895d11d252944ac86f50395529607080e30132026c1be94a386b6072aa50c6bb060e0c4c95e831c933326042a6899892b32564a4fc35b0745527637d81ca921324042a6890892b3245c4ac86bb060e026404d8363063a1ec40e387a5280704b418951b38d760c1c1b192f491d30094070816912ba24f4071949b0df61bd41ae835b06fa23a24aec099013605ec0e348e9813e026400a809d2932246c4ae88e906c646cc7f48287280645b2a4dc0990136072aa4cc6c50db9525e419886ea92b09fca49c0e301ae0bd2a48d3a70a3d523e41288070d1a17caa46c6c50e1a1b72a45c1b51f79432686481b51fd952261669480a90f014c0604b77971e2df41e78b76a90b1bc4a41c20904161abaa40c1fb04811f9e9de835d017d119e25983b108061f9c233547f821a13b2389c06303de1c4a89cc3b3227144ae89485bb2255)))) (q (q (ReplayFast.packedGroup 6 0x463ca7785cf082e107c2149257228203a406c806900ce007c009839b239e1bf4a9881872a6a3e0c17b5535803e004c1ae814eaa6303a4aa1439ba4ae03ac07480d923c20fe41cd84eaa9df3d148c7842921fe3d148c7842900d653bc877552b8cda087418b94ffa26e17e2a77d4ff1e89495ea9b8ec2a31f170c7a29141231e173a3f1c2bf0fc5463e036913111a63d1420b806d00d2019c8c7952b030e54c4a7751cf81d60364a9a518f9e8a10d4036918f22450e6e1cd925705e9463e06c841701d613ac2e188d31e8a450401095371eb612648e788cf05c2093c8c751cf8dfa01b48e7839b21f5473e03694e121f5467e8e79234a283467c2128429228247b62e3913ca33f01b48cf91eb23da10ec2e391e8a33f1c2c38783249e8b170c469806d00ce00847a2953d233e3d6c79385cf0e1e5384a9f8f42aa7b54f4aa0c0671e3154f603384211e2d53ce43493889e8b53cc20b80eb01b23d14275479b85161e6aa91cf7108363daa7a2c5c328d2548c7a2806d00ce388470e841b1c353d16a6d85c72a7a4f2c0338f2b00d63cdc07495432a7e3d12a9ed4db01d201b4033953d1e4e19c494095411e86550e1cd83f8aa8301ac03680671e6654fe12488ceaa7b019c20d8f10aa730d741145523aa72019ca918f1900ce109c78d4f0984923c22a9dd35d202954e620b950f2a6354c48028646aa6f008c00986b307dd54d624c84eaaa6703a406c82f4aa5b161c4ee48a991524adaa8fd123084a449a2e1c5c3135554763458312aa17212c8d0c7a52029467e036806b2342542c8cf51a3a34610ec21e922ca34748a421f922a91a7234c036901c91a7105c469841f08524d24a87906a91a7019c469841b1dde105c9a4950e91a7019c77a41f783ee07d434c45c38b6e170ca8e841701d60364036806711a613bc7b64f8386b6053a7a3c7a90efe097a79cc41d1ec9234e2e1841701d6036427788d29e6b1aa4351854493933d1c79c48d3aa3a53d407580e900d6019c79a8f7d0aae54cc4e486030d063e0a2e1d51f0c5e5474a96842911a61b44429881f0b8541be2e985f091a754b4214906f2a3a105ca7a80eb01b201ac01084ef23463d6c8c1824b11a554b6a7a952d0aae273aa96d51d082e54b2a99c5570a962644a98c6c729f954b607580d900da54c2a8fd51d082e03ac06c806d2a3e54b421f953189de48a2a96c41701d6036403684ef2455547e214842b2a3a105c07580d909de48da837d51d082e03ac06c951f2a5a10ac277906eaa5f1e9418b552daa3a105c07580d900da13bc836552baa5610fc8f7c42923dd54ae8f5842b23ed429685281b51f6d54a6036806920fa05b480e55278d6e1c02a92c4730cbd5476a928431087a10eca8e841729ea01b40118013245a48541f794fd0d8e1932a92d51d2a4701b40338f12aa4319d405d84a6aa3b5474a8fd4f5082e193aa8ec423084210940338f84aa370d94983551981ce007c0d694c5262d545e42595158f4a0c42a89c21b26fd225e44b86d09dff3b8c76aced5036a3bfaa73c21d0cda17e21fec7a7256d003e007800307f923de1ab94e691cf19b447348c591ee08cc4625067884a10c48334ef19de2106477755118b0a1c12a7cd4f9118d543e011801307dd543609b8526a6670bfc9994efb875a3bea8c7c06d00d6019c799914fa29e09548c7550b80da01ac033842108763ccaa84c06d00d21512a83c77b062154161198912aa0709241258f44aa0344dc18854ff849e233aa7bc0eb01ce01b403494f6a00b1b14a7e4ef980d601a403394ff1df205cc80254ff80d6019c0b8816f1dcd53f6036806929f713fc2a254f9931608cc47e54f78a8a141c2da51cf87f2473aa7ad46901d6039c03680690b6a1b142838544a9e7019c78654f1a02e05b483c54ef803e004c0a954ed86d62104a75c38b29d31f4c4394f4784923d1aa20c35d2881539e0d181c8a9cb1e9418954e3a5aa2072a70c0e901b20be2a6fc8e9256d5376127824b22c1536e0098021044d52be37c94aea9b34ce4a6bc019268908ae15c822a800b001411b52f583a6075497a54d5824e04740e454d386aa0d2aa68c3ad08360feaa67c52b02a51fa60238103010d1f663ec87e8a99b133420a54cb8bb2199aa64c67f0bb2189aa63c497102f0ed423d45758aea4c5a3f5d313268919ee232867b102e1faaa62c3570df90dde0e98376878314241e086aea987036406b83b500ae00c2a60c577250508ee15f823a82c707640b154bf88d62162a5ec103011152ee133878d0f9219eaa5cd0c70da152ce2e4946924a152ae1ae81cb039e046c98b54a5a94a278c09b8af6a94b04cc09d8a44a8c301a40338182a83f212c41285f0901320240dd53fb86a61bf285fc66b217d4abe38792aea727012404545238a060fb21f9c3d107e6148c34986970bee44dc18943f38ffe200c41487ad07e5498e34a831492371a24345891aa17f0f3c31e85f0a1771adc36550758df63e760e581c9009e03024d4c4730949123e3b687ef091d266696a882127260c4a4cbc5850b3a15aa4c4c35d0cea02ec1574985802e4fea4c0c36b071925de04f809d28491e06416878104b925c6119919a92db1c3441d493d881e18aa482c0f700661dc2480c71d25aa0c42110c5990b81000649e80010442274a473c2170bf122de04f809b0afd229e01393448443) (q (ReplayFast.packedGroup 6 0x219e0198866a3470814121472b83c61caa02ec1e300b9467e08493f4a30f0b6ca32515b86d62102860c1e9264d1f9e08387e68b4704842d14f77820e3dda42fc10910bd215e07b88568253078c0944ed58e165262743c047297938de190948c8eef078c3bb4e2f85a646b23c7c669012e024404a867311ca26f410e828f0f3238bc3c78e370ddd1e3e71789bd1daa024404b8669012a19cc472821d051e1e3c9b1912d12764b6c23e80931d0e43048ad918700a21664061856f03462672743ce2f137a024404b8669012a19cc472821d051e1e3c9b1912d12761e6413d92fb1d0e1bba717c9bd012219a404a867311ca087414787990caa467c71786eea33f19544de8091012e19a404a867311ca0874147878f26c644b449d92db0df6024c8c385990ade26742bb90b1258e4bea8c3c0910cd20254472828f0f2e1e3c9b1912d12761da43cc919f230e267437286eea33f024c04881bb116900163018004a323068c2bf51878df6453e0d1857d0d5a0d3a896c093012a40da88bc4cf21e70b5c0794ffda5ae0c4a7dbc1a30ef13c460fd93449dab19c44bd4d6d8c6a085c336943a96eb0b341224adb8056005c1134a898232005c01689efa6920fba4d7c1fb04852636a368660801f0eb41ff4005801e00124c1c4cf111f07a42da423b83e608ea442c05502a9220ea4590aa90c71094063439b8736218a43fc10905f120fe1cd8f81107e3e1243ccd5902762b6a1cdc39b234521de1e983d116e915d66b894771ad904a6094857490eb019c081929482c31d440b047d7820627ba3d0ca8915220f4c54547798a0215f20abc1e302ad1dbe2c593088eab1abc994874b8bba00c23a4c387070a0d4c1a7473b8c2a5332398c1290af24c5a396d14f049e552a395c4c70aee16d2389c6710bbe11c432f45c78b8e085410d8a908b8f29bc10e8a7a8953046425444d78d8e189a201c27305550f5e02980bc878f10b4243803f01f612b41d694d10fba1f7c3eb87f507ae153c26b43b1875a12b406887390fbe0fea1b9c66b0be10bde35c85d3283e1b32178c66b24bd029e2e986310d9a212c41288430dd217c2011c0690046029c178842921010bc603480671ded087e39c876f043d0ba62c384f50a3d07de380924b0d9d05760969348827f073c0d6405d8aee06b2011c2e9014e057421284290046495c91a85cf014e109421491ec80470ba417b815d02da029c20f80350852044c096806b00d2019c02e818310ea495c01193490b4e21fc448888309ea1b8c2c3851f0ff24b6c2b5856d09660ec40e9815f0e9a1d5438b87e508061af40fb90ee8047105c0538429083e0bdc0969223004604fc8a080a7084a0bdc01a842901d201ac8d28ffd2462467c04883b123221ca438994db230d0ba620b80eb01b213bc17b815d014e109420f8429025a105c90e950f00d201b42a380eb01ce0bc20aec2f7025a55040ae82e885e34e642da415daa82057417b816f05e20dcc1d3c70b0b9d0dce033812d00d2060c44742f1aa82019c17b816f025a01a42a89349030621fa0aec2f72a82057405342e9a69253d44c1854b0aa226ba0aec16f083604b420b806d00d2019c0c1854705d2171c2d38f112a6e04fc8e7951902b90ba644294f50aae223a0aec12d00ce3b540e38878827f03ac06c872c81ab044c0af40238046004c248927327320faa063c0c7086210dc91540c7a42610f490b40a7931a0bdc036910705d243ec0539533054601b473294e0814f01b4034907d022601ac875812d2a5200d420b805d0046004c7db809101ee0bc40638739014a029c13f847d01aa437499881ef0e561c5c99783c7027e448c28883ea818f0bc4036806920fa044c03590eb025a54a401a84170e924d3409f815d0a22445ca8780c7224610c489742f180da3edc07b806920fa044c03590eb025a54a401a80e901ce036400f81b3214a06ac197873b222e0764162831902ba1de43a9824b074e43741b9838905e209fc149873121e51cee00f80e703560cbc07480d900da0e54a3e90f3277e1cc6035806d21d607cc15f80f70122105c02e802300264e943c393b50e321cec42b847d078e0fb489142e985ee01b4034907d022601ac875812d131a54a4073801f23220ae4394936d0e96057488b887703660ba47db90a528fa06ac879832f28a10ba617b898d00da21dc0d9812d2a5201ac87591910e621e8415c824f01fa036400982e9017921de036806920fa044c096952900d643ac8c887290e564cbc39b80fd006a105c02e813f0a22547c897954d22460f341e480a72a923edc879829921ba1c4c04b8877092a44b2aa6c06d0046004c1f5847d0936029c7db551f80da105c011801309a210c41f7951eaa97092c8b2535b82264d6a06ac01301a92636036806705ee26347b75549812a07cc38b498d931a144403680670a3a3d8420b950e931b04b44c65547a69221fa4c6d3491319260e4c1855713215516036806b0d8e18aa79cc4231e71550e14580a8aa7f214436848198b4a20643aa54e1a9c206561ce8194aa7b1c8c36855318f5a0c5aa77c6ad0d4e152217bc2f724af1664a3451f18d9a47a69828312a31f109c2198f60a2831c3c2e64f83884a47c27a2c43b23d1234e4699215087e485a469c435086e48b22e1c41f085610a4912439b88521094215923685ef234c2e18f452282) (ReplayFast.packedGroup 6 0x154462e4a5d8b1a161c6944a3794ba28dc2a58a4aa963026404f80d701ca52c200ec09b003a59cab3dd66f069109d6010820d04ea03cab3cc5851b6559de35b96758d761ae4650567386960d3404e966eace3026c04e834ca23f447c2dd911aacdf0c241858030acdb073c08181828457436486b8f07049e08aab35c4a5020e13bab34c3490cb21abab33c6b71211488e911856cabf3098cafc540389e61a5ca0154eba9d61c0ab32c2150621598e16d862aa807500c2975661831615c2aa1d5430f25597e09d9646acbb0854aee565b900e59663e6838eacaf592c0df475580620c243aa565589fe552ab10d6210d0a1a444845653a712594692f884b0d2a5452a80c68b2a01593ea9b86d0ac9b0524298564b8ece1dac96a86ef0d220c4ab24d1372875591e2c881b8ac8b19b4b1e5643843a086c5995641826656fab1fd2d524c558f610e93baac77087410d8b3aac73041405e5637ac6e375c2c58b10ac6f16142c88b06ac6b01cc0bb5633816e0f9c2535631a8de326ab17c4d30b79465e8cb824f1ea12d9631e8b6496630874598562d959a16145674427887210cc2139212ac571aac1a4538ba7161b3a7fec2ff02663ff40de56298a0214ac9cc9627876a589602b83ecac4704b480a5621a03e4efe38e868b277d587e10a8b9eac3b458c18b5615ac2a163c2c88ae8ac3704b49cc56198b1e164456456178b2e29e2b0acd950b2e2c2ab09c12d0a595846b088d9d0b2e2c4ab08c58f0b222bc2b07c05900aa14ba95dd30703164aeab06c2e524dd36266da85891b11582e60085851805582610e95f0ac0f581c2c2858b15e9581e6d6859115e51c8639086cca6670dac9995573aae614fa487c66d100d20ae487882a9657087410d8b2aac0b0efc29f4b018b2a2c02859c13b2165580e09b8520ac0319ac1e99490abff152c1e8851e9603161c2c68b009b27161c2c98d92a2e70bfc4219172abfb0f4c9bd4d8b8b0e164c2c68d8a9bb3161c2c68dd8abf704dcaaa55f983160d32afbc54d1915576e2ca95daabeb1a6c34e8626abe706b41c2834cabe308545c74f3982123ce247ac8f50a4d57be17f85c70621576638e92d52bb156eeadd882aabdb086c59e55eb803208faaf4c58d15494df62e986b926f9579e17f86c10d314c0e1b09302abcb44dc18b55178af21aba401c21d0eb3545c921417590061d640ba55e38d8e103c29f55b18d7256c2af0c54d203d577e10e95dd85fe0c428a7c357229d54c6a9886eeabb757546f755d9843a0c5a9ddd3bb0ddd575e3d683148fe3028c42e87f1091957562a695d382765552ae8cae72b9e2b8c2c78af4ab9f16442cb8d7e95cf164c2c6859515cd573602880beab972bf42cb8d86ab930dac9aa55c7905620b43d688012b7a0c52ae2c2e10555570e2a68aa4ab831534aaac91b2aa956fe1b59550ab7b1a5c29255bb9002149a982d3050d9556e635c86392a7556de1078310ab6b062c86855b3843650eaad8c6310d9956be3d587ad10021bbc3478524ab5b19ac17b55aba4461492ad4c455009a1172ad3c34903c206b2ad2c7650f99568e95085f2aa2f0bfca8b55a181720abaacfc6c70d5d567625e84eeab374adc18982ff18752e9e3218637174d5666a9b86ceab2f027c920852b0a5a0ed40a28030ab2b56546b2855d14ad56562ab855b1465564e0778384ab231a24976558f93321c72884c3e7221156361ac9430ab17046c0a7496b804625aaac4c36b28a1561e0f08382ab0b042c0445583825a4adaac0c18b206d55fe016801b02a555f60c581caaaf70bfc18a557989c603caabbc137062555d6358870b0df955ce3548626aae3142401853ada75a1b3a987c137261d55be35f836b0e0555b6096818b039955ae34386caaad31b1c29f55678d8e18b291ad23527d1559637394acaac71494ab0c8011055557e95b9305271149969328ff69ff71adc2a68ffb2a65510ea21886eaabb15342a88d668ef70bfc3bd9014aab74054aacd2eb0e05555e0ef812103595556367923190961e943fd9230aaa7545c36855518f4e40529d2c6e32749553e42586ccaa9b212c368551d900e1c7442592d52a3a1b3296ed2dd0a494e9e9d38524aa971b1429f55498d86189aaa1d2d5062d55063d1831093d704ec09b89eaaa6f54bc425553389ea265aa87c13b2a1d54a6018830b107f142c357439b873620faa8fc36129e554669bd884aaa1f4054a22838eaa1718f4a79473f82021cfaa3dd47b1ea5538600d8226a9b30bbc15954318d6250c2278c4f10da1534681b92e926fd52f643486cea95f0164253548b89c651f61f184a6a8db542c921546585fe04ec8f49242a8a3431c9215443909a4e229facb21027637329dfd2d506254ed696a9014a74b201c4259388a6db0d9442753318dc6201c42590ba95bf152c2a68adea65f152c2a68d70a613212c36552fb8a4e23a418b529b8a9604ec8115295888e18b43245235a7421c0a737ce6d0b7639ba918c52124471a5c18950918dce4242903c6e30d6e407a8f6d38f0da119ee25a867aa39f1afca214f4f89663d3a3bac0950ee946b6373929a85ef18c417b4faf8dee52ba7cdcf9b1f5d25c631c897090c713444314875813221d2201c6730805469601e95429e730b34a6c48d388563ce22e1c5c311a535d63188d748ebf045c3af42c18b0a481a132c2c104c9))) (q (ReplayFast.packedGroup 6 0x281e1b28a06ad0f15ec2c0885903c603ca62ccc592d0d5e568bd81e103955e4e1b1976aaf23073c0e5811b28cd5d2eba58d48af1f00c40cf9672af1b0594095578b833e04aabc4d1891f0a092c8d35787829217340e381290a595a9eb539532aab30d94aac937eaf0b169c86854f1a9e23c32bc1c3012ef95e060a49398a6a708649bf51e7842a4d4a8f1c5a70b99338e37286e719c5474e34592eca21313fc884483f8d8e20fa8d7c09b013a0d3a8d4c6f5039d45761b296809b37366c6de858f1b0d366e2c685931b35455e8e991e30dfe479a7cdcf9b23523f5414591569fcb4c5c0e54cbf813e32fa7edc1e906953f2e7e591af1fca0a1c8b44fcb9f960a041458fda9f973f2c141915caeff0dac1b28bb6aefb0d9419b573583425cd2bbdd39f0afd5de616582d10cc15dde165827caeeb45dc7f6828b2391470e8e18fe9051645b2bb9c1df024205a2bb8c1e1262d32fe1da8030997b32f465f855119a532f62a68cbcaedf408cbb6d0812cfb05b478c43bf877e11ea62cd67d0aae3162bb5c7a70621327e9768841193d5da67a991c9049e46622b2c7bb1086159419b5767a9ee51a2bb2c2d904815d8e2658414aebf06640e4534b8d7e4d2aba5ccfd06c6329aa6ec36507194d4eb40944526fd47e620e8f6ea3eb476c8fa86ff23f1318eaee92bd269531760ce857c98b3316462e854d18c522ce35b88b323013156ba58c5498630d946184b73806a01da5b1cb5516c60d8c5b94b41842a5342518ca3126a62d025abcb571e4653748a656cf842a097265ec55719794eae10a937e9bb35b3c6ec524b83d2151a8dad1c922ee0a048da4be997da15345f44f41acee407a6b4c05327552fc65f88c190a96302a5abd75f1e8128c61b5836d16ad28be5188a2f0ab6355a518c5550a9a28c26aec6b7249532e68e0920f066243520fbc6b703ed315665c836d18a928de6b48a371aba36f2bb0c36525da4e8419c575f84aa0924798575d833a0722badc32523ed26c64c989db0a9a26c2babd241006205142964d7b8b32510a6afcd7b2eae357a0f5c16703d5554e1809552aeb302ec2515687ad0e31f2b3fc54d18693426b3f8d091a4a152c69a567facfe15442a68d029af735ec6e8854b1bf15d5e2a8854d1ad5327e35e8c9eaeab0d9419a575386c628927a0d18d29ba3d02ba8c30d26515d3e02b8152ae9b32b41b68c48ae970dac1b28c40ae9306742c057478f6621baba2c11d023e1ababa1c50907855d0618082ff18715b164609388ad3b5b14ab75699ad3a1634b4c573f86ca30fab9ecca506c633eab9dc11b03955ce635781230a895cce2699732ae6f02bc0e554ab81e602bca5557358a1e15f2b99c3cd0a964872a21d4432a4d5cc62d785caa85b0de4a16572f8ce64aba6c9c35d015e0bbc1574d899b263622b96d2dd0ad95cae10e961cae5318f463057278c7e2ce24fbd7270aa215544fb572797d215744fc449389261bf2b92c7052e4716642e6430f861e1492b90c6c70c5153fea7f8310ae3f12647c9571d8a8a3fd429f571b8d6e1aec65257198c9e47dab29c21d2ca55c5e0d18580ae2b037406d83848c6718cc70157138c7a18fc5bd57118b0e164c634570f8b32456ab86c40f08b55c2e1f88454ae131adc6f257079b6216246c2570586d60e2ab81c63f16e15c062d390deadff1c3c2e756fd8b0e304a8ebd1d70ad95beea748702a6231b0c3859310adf31c2c4ae56f7adee161c2c48d86adef36cc2c98d90adeb139426e80f2ade713fcb7756f18a9a370ab77c2ff2ddd4b961ef92e4addf14b4b76c12d25cd5406a8085f2add71b1c357874b8bb61d2ab74c1a306955b9e1ef852ea57713d442588491016492495d856ca97b1adca5e553faa7e17cab72c3570346437c2d99416adc718fc5da483385fe1afc41956e18a12176cacf56df82021362b6ec6ab09ad54fe414953eadb718fc5a356d98ab629225d0c6310c7e2e828b9c6bb22e55b5e4748524ad535aa43d156d587a60f446a956d387a60f446a7550785fe541a6eccdd91b7d5b4605b81ceaaef0bfcabb55ed843a57b2598c21b16615b3e2c685851b695b360c581c8a86750cc97656cb8d1220f2b64c58d2c155b1e8ad96c5a5d65772b61c6bf0e094efe9df8704aa870874aa1828e8f330874a73828f0f3220b2b50c58d2d415b062c685851b5d5afe1c696bda88a0c4ab5dc2330c0d5ae60bd81c8ad6f0f84b2655798816151a26dc4db2af1240610e8900ad67068cb5956b5878a3e4a45dc1a311755ace28096290b015ac609b9694a72b4e542a156af85b61faa925c6cf24961c0a6aec5591ab95ab6284840707855aae92490c8ad534b6c2b656a7901a1ff4174509d8e1a152c2a7909d14695a962698d5aad47014c0e65417869e505c1a556a18b0a36c2b4ed69d1b755a7e17294ecad3b164c6cc569b900e21b438356998b1e361249ec6c712795a5e207845cad2b0bfc97355fb8aaa57ea6d6c40f09ad362e6c58dacad270f3417452cda59a1b3ab48c4f5107936b66d6858f0b0a35f26d6cd7f0b1236b2b47c689292152a627a94a89ad335a451b568d8a9a15442aa8a309ad3153c2a98d689abf36fc2ab8d5ead1736fc2ad8a4cad131b1c2da8533099e18b2b43cc910a96318ab42c2ff0d760c6ab41c58d0b0e375ab3fd67f1a3d5a06172838aacff155c67f567d98ea) (q (ReplayFast.packedGroup 6 0x18e449594b72711455626784c71e293f6e0f18fda9e5b141c1df492b846624aa4e4d15513923cb28aad155049e092c8b55155a2aa09548ca430386060c4ac0bc02f004e008400c83572cf560560fd8f5aaca71adc3369652b0271404be747d98d661bf2232c59d2a4d0f661d784650fb20f62bcdc0472f352ca65ea821b1651604627f93490a56015c8bf580fa692603602b852ab0170db41838334aa2f545c1a7509f8ce609cc1a683490d56049c02e86649f63427c7d852b9851603e495c4d438236047c2be4cb58df2072211cc2c5047131466a18cb506da3142002c4b900096006143848517f95b2e07b8078a8371b0411997c8a70348fc1b19380a31b46348bc91cb0492466a8c6d41b04ae09348c6541ba2c209448a652a78b3a492496d96cb0e01428e1e783729cab16544034e279caa06d47134fb5a14606d47da517da8361a0a84fc1b5213d42dec039800a15b06d4856503da16e40f48aa8fcd22be45f40f992a6b00360045d95807b006601c5d45809843608545e158078c622ebac02c36d1155600e31c863f1bf560066ff86351c055ffe3208dfe843f00f4145821f2349229e45380f280eb00dc03a57fd8056053abfdc63f14fd5fe6ba2814eafef4a747ad42778d0209dc33057f582f63fd2bf9d48304f901ee0f0834500f55fc62b181acafdf1b2432757ed8bb21aba03ac25500e95fae0198076afd3036c07784eaafcf088c77257df802e5f7abf2c307066d5f8e0f181aaa77f1b8c9df57e1812a024c7cc57df805a0fb2ba8c02f005a5d42beed2790b9d5f6e0258226afb30d74bebc6732ae95f56085845309de3a1c27484bd0949447e88f911c85a7080c1699344855b037499c412592aa091409282aca583012496057d38092054abe8c2d127924a12930c31f02be018493057cf88e61602b28c2db04895406b2886872a015946b2886cca81b1ae4a0657b182765ba62ca9554adcb5d140a956678e1620ea144c5910511551e0b285448bb7176c209862a82bf0c6c18f81d902bd525e22f8677280f098c33152a1a92e4bb292bc4c708f547a635686a70a8527e68f489fd0a9a27e260ccc0b1832153c50251e98ab6155460151a18b4a064c3ae8812a27719c4a1850c799ca0db4645500ba48214aa631c4790af5276e28585449397188c22d49c18b2e4e924d8c495280d26ae38586da93274b7c2b649918d7e318a4bac6bf20162102008c3af008a00424adc5390a66520a4aad3130485252630d9138841709f4105865e8e8f00d43a3493f820e12f424a80bf003611ea48cc9750f9923f607e807891f3176484948efa66a0cda44cc1a30d5a0d2a448c58d2b81221e983887da34221b243dc3012ccd039e362888710f626ac44c80e70ab6153400f801310fa053caa3487d80d2019c192818690f726ac44c80e70ab61534443887b12924bbc43e487b93562264073855b0a9a51a42cc889110f622e61b5915b26a221ca43dc8fd25de21ea448c9b125de2242075d2eb256d039e44388ef01ce22e448c89db2b7e23e409d899081cf221c47786a701d6039c4ed94690b3216d4b728919127e25068ad891da9d2537244cc887113223bca7a80e901ce24644ed838506d60c948ed48ef8d8a256a45ec36312c9226692b888712aa039c44389ab0d6a1b3c429881f1092492435380eb00da01a49868993117a247444c854706ca16d4b7288ee917b03ac073806d00d2456c1b188bd1282151cb7285b49327431c367498b864e44324bec357069525e622f865e92eb1eec4b2496b827640524b2c301066d24de2ad97b092570c1c18d49118316211a485c41f2441231e073801f27f61bf41ad81aa910f221c46388f98d8a246417f89ab13b61b8c4b59423269225f4096858f138219ac97348c7910e1b1c35289ab0046231c4e5891112ca1b8ca1189790b1e26d433596ee918f221c011896701d6039ca119469269216d40969409078a231c17f88f912ea47a4ad848f9ab5a26ea463c8f92b5a242a462d2a106e5221e07580e728d216d42cc86c70d4e26ac0348067003e004cbe897d3118a272c488898b110e1534a5e836106da060c49b815506a65ba2462c889004651a42cc86b50d4e01b40348067003e004c0c1812d02aa0d6c463858d0a9a44ec36797cf0b7a212c26887fb0a4e0f1422b88c4918f264c463863929e6557c1b096e912554e2e2c6854d27155f4e4d597d100d2019c00f801302d6156c0a9976eafa31b144e757cf80d643ba78dc16d1e355f3637383010d315f2e3d286e70602500c34c57c9860e0d8c18d57c786aa417abe2c16b0651581e84982732c55424e33990928f1302ec3c455cf8b2a573a580cb012c0d21d60f4887488070d5420151a581f246924d4c67113515f0e38585cc99c71b8c67153c58e1e4f12be0c431007201da001c075000608dabdfc2ef05da03cabdec5890e395eee0248086af7304ec95b43eb80ae0faabdbc76f2f6b4b5c95b57b3a18e1b32bd8c13312115af6b5e94dc90d321a485d57af8b3a2102bd6c2930749536605794d8af57013404557a98cc238bc31657a78132027c25257a58136027c2c051f98b863d9c8fc8f84af474f7476e849eaf431514bb18542af3f0c041b2976aaf3b02c4251401d86ae0384071838500395e36b3780310282067c285978caf37040c060579981b63f92bcbc35b039d) (ReplayFast.packedGroup 6 0x11726e2c69d0dee616a5cac53b1729359634d86a10df21a7cbdf829506924c5c2d8857b098a14fa56fc20f0d620c9434d86f90dee1a7c1ca8adf0a7e2e547f582aa972b2c7c2a68e6b309a37b258fd6432c3e305256fc69d0dee3fac395866495b3048445386b1064a01a437885cf0b9a4f3c08385ad0b4e50b4bb84a33972a616409698610306229c3588189064a25d409d806910f21bc40b38ad915be154451985cd279e166429d836129e637145704a3382762c7c6b2821b14652b7e09d86b115be612a58fc6b10b6e15346b28adf84362a0256cc12d0306059c17f88a70d620624192813b00d2056456c854d15be54543d88b1f0d7e2c9258fc6b115021a7434d86f90de21a7c18e831f06c208b411983a51cb23dec58f4ad985fe04ec096818302b2062482f86bb15b23ecc53c831d06c24f3a82fc2ff0d6205643788b110b9a4f3c2cc986516492b66096818302ce0bfc3588189064a229c09d806902b21a7434d86f90de21a7c35d8fb3063a0c7c1b0822d04660e949e78e59161a2b647bdc223081e559c9ec97be972b25d4c2c986110f21ac40968189064a04ec0c186f90de2417c1d294b3279e2e545a58f7b19154f3e37886f90d620c941d2816702ca229c034869d0d42173c2e6810d0b5a169c9f097bf27aa4f3c1689833069261a498b96b90b8d52ce37c86b10b6e15345ca8b5319323dee0e7821b1ef6396282fc12d0d6204ec28d851d06c2417c2db854d172a329c5a98c99196a086c0c5884f188223dc64394a9101a4b5441085f5252b1a54188505f825a062435883250306059c45380690de2323c2e6853b1b8a617c7384dc58de217342e784c125292e56ae18aac92eb21e434d86b10d661a7cc1a897518fa14fc2cc8b9506c253cc63f4b958d662d1c63b86b118fa1a8437c8c7f3056594c61a905f177925d6c2c812d30c2060c0c494b3306a582434f869b0a7e166435886b3172a371410d816705fe229c192806902b260f41b089751ba160f634f869b0a7e166435886b30d3a1a8437c86f10dee0e94c378dd112ea60f41a5872b0cbd61be26797bf30db088c72c560985fe616409698610306229c3588189064a21e4c1a806902b21a7434d86f90de21bdc34f86bb0d9a212c42487a50f5e0c741b083a52bba059c29f96092f7e616e26384cf0cbd5826b0486b330b62cbac35c6b10c9158263599608b0d31ac4bdf82230c923a2ac1ad4b310f21accc1a8dbb0d6239ac7389867888e193ac32c36112e960d6c2c812d30c214ec0c15663874a0c92a59c6b12966193c43c8e70a967616409698610306229c3588189064a1bc42e6853b0b9e13040f3806910f24a56c1a96631ce21a7437c86f10d62192494a83a5279e0b44ab352958d3a1a6c35894b305b24a52c31c4450a892b6635886b302762b7c588855115b16186c2c88790d361ac434f8e5d1ce205f42a2844b0c9d617e358864eb0bb012c11381fd04461be437b8e870f0a0abac2dc21b18096166358985786523972c2ad7bf0749125624a8107097a13aac29c66d304160ee378983b01e552ce378942905ba52cac28cec500b261026abc1ef046f0ae411b4ad99aae04ec56c4e6b9cde39aac27c49707e13e2e24d8f8ab09b11042238ec49acb1ac46b28b18b0971ac409d8b18b093174c49057c181fe5f02c23c6f1308b16bc2e657b38de207a42e6532f8d765eca6f6c6b10d662fc410e8dc5265e37b2c21c04d27396106359939cb07b1ac43598c7d1ba20db466c583b8b5a52cab31c9b70de217342e785af24a14f6e9ed85552cc6298ac1cc13715f9598e9ed86312cc560de2a6855514b5598e2aa8a68aa13431c6f753db8d66370c3188dc89acb1acc57b854d1615229e35086f9114d26de34d869f2a11229e8d7889490f360dc43c89b70aa215546b288a713e53596c1b813b14fd28ce09d8a78914f28cc31786b1114e42da519d71316f126de43c86b11765229e096869d0d361be434f840f0a8a14fc313862b02ce26da43cd8370d6221e431f88a7026e29b2453c63f0c8228cc6b288a6a7b3133c29f4d718df24f62453c62f0d3a1a6c358869f139e42dc20796970a8a14fc313862b0106059c26782db114d359631798370c7e1904519812d0d3a1a6c37c86b10d3e273c85b89d3081e04ec2a2853f0c4e18ac590816709820b6c9ed80f294671ac46bb4879b06e1ac443c85511bfd21e6c1b862f025a1a7434d86f90d621a7c43c8d7102762c64b3185450a7e079cc1f86270c5626de26782db3076073c083810308b921e6c1b812d0df21acc2a686390aaa26dc6b2853b2cc628cc43c81cf1d0e060a6b2cd652cc7103cc1f4d658de217346b249b79ade1a7c34d853f0a8a079c317869d307260f426089b72cc660fe35890b6936f01a434e869b307603cc31589b6b07b139c6f5583b80d2229ac1cc6f10b9e37aac1bc6b3306e370c35886b30c7e3732c1bc6b3172560d637884e70b9d60ceb909567081e193ac18c6bf0dc60db498e582f8ce660b62ec8660b057086cb6256bb8d825aeab34c3470eee59a2ae2c363247e0e2c13195c4b053165497358278d6649aac12d7450061608e2c081570af5608610e9500b03f4dec984581db03218b2c0dc26f2569598eb3186268fe700643f940c3809e030ac0cc2d90fd552de2078626a32b086ca80519188e64642495c36d0d76))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9493185f2b1af0f4c1b958d58d1a497ac69c35d0391634689b85f4b19f14242098544b19b1bd4c2258cb8d0a47b27f3c02d0036053a7eec13702662bea7e6c13702662bca6bacd751fce3f341408fdcb19304cc59058c789c2129ac62cd8f0cd6376ac61c1e3262d527e387949e9edf28dc2188f6eb1830d6c1a981aab17f19d427558bd821a4a2a3f8c66f0fe11c6e146871b062162ee1f08530a5d74bac420529fa53e59723b0c319212d064ec05884704ce1d840c9568186d65a02c5cc67304e61992c5bc397070961364d483df2ecf00c42f0827b2eb311cc7fc5683b09a16542c88dbcacf35a0cb3c8dbcaea712948d8c107017945ae33a9758942b039cbb34a07940e5d4c1b5836d1429457e1ad83a49aeb35d48d8828722d535d6145828322bd15d62ba8d751aed62d634184c90cc962ce04c8357316551e6082829528f162ce05b978eb16311b4c57c6711e29521e24b9486b15b060c19158ab81ba4d1211ac319046962a630d864ab14f07eca2758a585a64c841585891809a4ce2a23c089288e6242c4bc2cb312d628e0fd97dab143132416894d68c0312b420c8600ad1b0eccb465377821a4ddac4fc17d26711d0e30f86250d5d0b2625882c90e8562762d39316b137093c47e537785a24dda11cc31902c208e2a10c4192841626624884ea80eb03f403a524b83ca492ac4bc29305e957ae225861b288e1052a6bc067021203caa25d329289552ee229808c880312e42005463a9ae02229dcd5eb01110b0e16194ba8c270924140877286ef0ddc9dc94628c1b184c306568d88861cea247c58f0cde123ab32c35d015e073a521d681288a599251bca371ece109490e4a378832107c7be4a2f946e28bcb46855d0aae290ac4ac66d0cd62ffac49c5550ab636da7d8cfb1202d413612d8255231133de819904d05024162628cc5119ee0d8c650577f993634fc1b18cf297cf2f9c627836d19652f9e1b5836518752f36628836b06ca30f25dcd77f17722f341b68be6aeff5dfc5e5836317b55d4e50397531459281e5038a12a0f34434786817120f15d2e62a974aacff490c64d4c4d98aa31341b28c3906d659fa626d74d0a9a31341b68cb0a10f30b460d854d18193e460b88173200128261aa8a089f1b3e3414382811f213e367c68283210d34962a6813b159d3066692813b15a927e64fc8c18949b27ac526589180361052c47ce8908ba38f2c46c05907e1256607b8958b117013c0aa584f80a61accc27588980ae0552c27c3b5309d52de34e869b296d522622e8e0aa337091ca4482b09e631ac41928eba9e473c8c8bc919b04963d52791cf3104a609347914f31a29a09647984a09a56a07841a44a07940e28227d6c6ab0cb21d22797c20f080530e61b2836b18713c862da977b01e53c7609381aa939327247978fad1e3a27247978fad1e415eee08597ba98630dac618588798fe336c1b18d26b10b2cac5b64f2f9392095c12c824d1e5d3c761288f1cb1071b8c3738cc2b103109420c8f6ab0ff0134044587d885e48a2c3dc109011961e600c802f07dd56f609d95bd25cd57ce2ca85971b05567e27f959eaa0f1aeca8348d191a257cac3ac09f013a026c1a886ad0b0160a609d98289107220c81149318dca1b9c49855f3abe6274abbdc0e501c2027c04d977aabe70394071809f013a18bcaf9883b0de61a0c331587386462192af9d5f30c5e20ecc37c6f5293557cec3a80e50d8661bc07180e1013e009404e8027013618bc36d98730dea1f1c9cf95f3268a22549498628b0ef026404e86f30dea0ac2c3ac62f12d961ce36180e501c6027c04e86db0de6509ac38c287050640b2c37c62f2cce274ab5ec353235d49ae3398976a29719d493550a5813e0274a6550998b224d52215c3012d79031e317842b018d3eae7d59099036a40427d6c25304b609648a54f1f836a3eb276dd0a520393b5e78f986f1dae0a0476d586f85060a1c790549581ca038c04f809d292961b604e809b1e770d4c1a64f1f9db23c7c1458f3a9e8f3d1c18a55378c7e086ca9b9388b0d300bc016830cb0cb619455d858d156d61962c8859519a56186016850d30b31604bf1857ab0ab347c2c88acab0a30d5414a82cf069e0784079584d95fa1634588583d8dda465631f9194b06b0d74c2a56fbadf6162c2c38ab6adf72ae42ca8cd0ac5b58b466e8591157158b62c58585157534a6b1685910b1634a2b21c1492881587e01881a92ce5582633a82ed2f7e5bd423584a2ab87163c2cb8abaaa2b09cc1aa840329670ac408280bea7c30d1c35753d986ca5beca6e53cf8b22201a9dbc3651232537282fc6b31d464f8c7524fb38de2173a6b2ce231aca3b3a7d7c2dd0cc13dee26483329cc74ea442b4d71884a10c46b84ded88da197a6e2c6a10df21bdc04e8099235e0abc0004d71b0a23b226b2c4251d9132d61699832972b1a8437c8027013a005404c91af1f5e000256fc44b0a892b663359500946703fc07e8ea883eb07bc0fa831092eb2c6c10d8a82914f1aec9ae95dc90f301649db83ee88bb25d428e9859025a61840c1818910f21be409d8a33039e32d456c845d30da510405a8e630d660fc401782271cb111760c18cb503be048437c81cf114e1ac40c4832500d21a7434d86f10d3e2b7c1d28d65163e15346f68b950a7e37146b893d105a2559c73186491ad2) (ReplayFast.packedGroup 6 0x608cb14852b130616642e0498386b20d541ae86f521a2350c3c598990a8e110c2228983030d1f8e0c592f68b8319ac1ae8355273204b42e09399025a0d6469d8355085633ba2e0c66b0dda33cc58d8def256e1eac3b4881f037e12242e04751afca0cd4a0887510fc5556e1b6955ab26b0db442058818286052c01855fd8cd657f211ac2c5046957fe2c695feb0c3108cc40559f8d66567a237c46f30c1427e1aa909eb05718fcc1556df89625b7aa6cc35b29b120ce3718832a16b165485a58a1821a6432a02c70d280950862569420a77304249dc53f380964fca9e8c09f31414b0604c93d08bbb05e496042778bba09dabf5c0f72fd55b2e01996ca8bb71b1c2ed49b1897a26c200ec02900395f8604897e083bf13fcc0741b183be06c27c5c1071f1515963738564b2671b8cae456898a0e5a2213ac30904e90ec620c83b0af1f0d5cbc74c9fa60e327ab02c3bb2c09029e35c80a6ad931bd48f147998cda1e62aa1c66d2a853d3e07e8f4eacfb05bcb3e401d802a0072a54c5b72d91522e2c394a890331654aea40ad815a522a06ac81901a964c6318955ea1e7197c33284cd21e564be1a99672b25b088c10652ff80aa4bfac4cc14f02a2015ca04543582fe5eea909c053076a125c1f64f6f897a62623cdc0f90f350e4e1c99434946f3dbc51b84290842106c7b24f6f9ede484c21a842d1ed9484e909843b1ec13dbe7b79214b03f114c2289520aad70b64122534187664d0285fc58f07a61534c0f44f18ab613c498648eb8e3a41fc4108687217d20762ab88eb10362074412884d2ad642fa9cbd4dd272e4b722dec5bd0ad6134422f849eaa335464368592bafea4a22c94c7b30635649e33a94c4b24b216c9b197e4ab4319d41a395a12cdd507e83f86cb0d1a507ac91c677288564860a5991f87ca14bac8ec7770a8950ae387835b2856527ac8dc3dd0a55646633a982693bb13d44ee856d2d9b04b4b6655738d8e103cab955fd8b2657f2c8bc40f0d8e13fc29f56938aa25a4aa02c6c328095aee33a90cea453174cb5d4f6f9ede48a2c8ac645250d644e09d859503715f2ebe582f6b22357b4a1d57cb878a56c442597cb1091643e6f2818f1645643626184eea573092495c590b8d8e1512c84d3d521fd5a1e693813b15ad496eb43847701e631762d98c5c8523028c2cb925b0521641e35886c51e5a1aba842c12306193e3e332865f05ae1a0a7c6d0851f1a3e3ac82c54502325c72c81c22d2595640613d820cb1ff0c0418a58fdabca50eac7dc5d331ad63e62ce930cafeb13fc9a4852b00ae0fb401683b30a7e5fd42a252f3a5e60c6ac7bc671298960862838954b0271aec9c84bd986da2f62b96c21b2bc15bde3738307108552e62839208904f209cb5d430f8ff60c3c42151338dc61db43828829226516e6a7985b929715b56180976a89b312b426c55e18eda1bbc41487ad2bc1287650e9813143158be336821d104a1e94af0d2950be543262e8868721921982a9cd7590d525f3aa7ad181229b453442a54278a5a04b421552dd8ab646028bec3650d6e422448e92eca29b1f4ca6e50898b3243440c593b69f671b8c40387cd29b93626a118caa96f323048c049c38b1a57824dbc5572301260e41d8324918f45348b6831921111d1621795388e131c2437b88c705ba07a4c7b809b099e1d144c196f51f651d1638486f7118e63e4860835b039e0b740f498f7099e1d144c1c72b1fd6509a3a2c69b0de21acc37b869f023607a416e84cf0b4e4c5c1a29427298211ecabf8fb30a8a04340bd83a88e13231cc7c82dd03d263dc860835b039e062c1b084cf0cee16641c38feb03460d0c4c1870f283a63c436386710e8a1abcacf84f31e5a173c08684e731721c3c09689b713861c24317883b16f2356c31e8dcc96f31ffc5bc96f70b0e18f46b14b798a4a1fe492492db2a4e15b46f149c39b3e35bc6e18ddb0b260f34b9647098e121ffeb6a8d5b079e3612384c12d0e1254ac6044709a88604b43848bfd1aa6369c71b8b791476154c7e547098b2614943ff87f910524924c6b86870e1126de6f28d791b5238046e78d890ada0f3c96e48eb8b1e58ba463c2dd03d263dc463937503460e1a463c9b705ba07a4c7b90c10e1e231c8be867329ea19a431783610cee273c1c088eb3042270aa7ac0d906b6133ca1894f50e165074988867109d6173a8bed41d05ba133c036806b0d8e45f2c7cc1e905ba50a404d98f7a9460e12c7ac133026e2b2aa7fc30129fd63ce2808473304614ba847c6172ca12dde31886b926bd21de43b8b77170542160508f8d210a0a2c8475539890e17b46a84b7980aa519c0a8802b023654e40e54b7796ee21dc1e68b7890ef21dc5bb58f18e1e4fea85cd28331da115a857cf9721720a1c85758ef8dea1732685c36306da342ac76c4bd08f550fe0e5804f039109960f9943f04c955c638e868d0be1047e08f9570b1d716b42e584bf0a8d63a6339958cb1cf046c0d6561d843618fcb0e58e598aa329ab1ec66f0cd63042a63cdef192658f460d4ba78cca0ac426494c68aeb15d4319863d174d18ce3198dfeb1c716ac62e55258ce25492c70c02f04fa0b5c38958df8436634418b58dd8a9a41fa785c5e12eb13c26c6e8f091e16092c8734f0984aa3c22c6ed0d91e0e093c86b58db8096022ac6cc67304e60d541585263904a)) (q (ReplayFast.packedGroup 6 0x286c66c9427188133662cc88b898332b0c4a08aac943734d45f286e315aa164438e92d52b064e6243dc35906aa0d7411090948a4f1b8c1ac835d0b7e286c43d98550e3a4b543fe8c19266233646918ad30276149cc7f85ed1a7530661ac8a1b10f630642a68d2290f7286c43d8cd986aa0d6465b487bac36306450d835906ba21ec2ab830119b242462c8961928462b1a66cc6e30b7e4b9a60cc3591a66286e1aa835d143630642c8858f0b1a45f455b8ab528462acc2ab95891531306628381bb0afa166460c891d923a546a60cc35519d1286e2838355037615f42df859910d621761b28a1a83770d541ae85bf031645b42cc8157183206ec42e909119b2481c9cc8cd70a9a33a2848c5bf18320d641aa835d037645b40ab885d21222b3c903854d27322b2a848c35906aa16fc1ae916d02ae30640dd818b0b3215dc42e92f70dc6201c43695270d6e1bec9cc901f0cee1534656940721214bde3718cb1060260a497b485d86b20d541ae885ca5ef4e6468f485d90ba4e64c2a485da2fa4e64c3241bb86aa0d748b6815703762174589858d27322bfa42ec5910b2a4e646df41bb86ba0d548b68157044206ec676939929c506ee1aa835d22da055c0c583590b7e1b9c0dd8ad710ba1da49cc99131a4d474e2f6977e83771b9c2df835d1146083c42d93630316259484882630b8221743b481bb2cb6028417082a898330d741aa916d02ae062c11085bf18322c946fc8cfd0b221b9c42e87692732644c6e84c1986aa0d748b681570b32062c11083590b7e306266cc3650dc6216c38293630d165df260cd3990dc65a0c403871d10b6217443692d526c61da460c8ceb1586597c66c4c1998320d948e9977c9833306495b516d86ba0d543c58fe98a0e150a690cb2519fa374457ac6e729592b9ec648a6c8e8b47648ee916d0e8a3fa2571cae3188263944b24ae395c6211c45e8d4895c733f44c08be49307481ca378c428473076411c4975aa021d64b9445c186ca0d8c557422186ba0d5411086c50a0e5e142d3898284430d641aa835d0b7e4bdc4ba86f51a42088466d835d06aa1bd469098650b7e1b8c37787d306b232b44c08c3484431bd4690897515c6619428385c10276592c3718691199e33b418996470f5656bc0df818b103e121c110857c8b8304ec377885d30521eb440082ff2b7a17041e9959a95c761945628ab10dc6572454c49758dea1b9c6908ae311461bbc3e9897506021b9cc148af492eb1b9c57186ef0fa6228c4ba94dd15a52b8e57395cf15c5348636285071f264d2441d92893292608cbfa84c5081e44e257ad94b16d2086c6904ae395c62bfc5658af50b1e3ecaca5d4dd3263621c1c652f78d8a1bd497b86da9e37409478d9082a5ef0d541ae9931297e11bc36285070df24e5c2d997cf0f163c7497b53978a0e4e5aa56c595027652b2c98d4bf0d8a1bd4948993110756156c2a85950b1a2b3aca2cdcf0b1a37dac98c5072f9e11cc3c599310a89650e6fa854f1b9942565908d451c0e33e484a8dccb2631bec89c8447093d035625d80d4b0b31afc1b694bd0d9e166442590d10f762442adad7b53225538e5628cdb103233f250dc36b187d278650d8ab7026e278250dc13b0266286a9d0ccd702762b02975d2eb256d4e5eca0857a947b059479a45c198e2311c6338a9f212a30ca2dfc5bf0b820d741aa83591479425609d842a9b3b1664ada4a3d947a351c6d48ca50dda141cbe78dcf164633ec0c5813b117a42540dc4a3d8a0e28f465b8d1718a60db4be792090316166442393a1108128f62838a3d0b3243442bd818b0f16150c94986b50d8e1b146ce836b29c61e8c9cb54e3a4924d8c38197830cee54946654d9d98f6325c5558c3f193a328c09d9930947b28f443687a50f7636749cbc47318de36144b58aec9b3b141c2c0818b2f06335c61f8ac11a3304ecadf4a3da2b631bc61f836525da1c1c23986bd0cee62bc64e4a2788e6608a2dfc5bf06aa0d7450ec473126f141cc1193488b7f0d541ae9859273204b437a91e31f260f74ca2883b0b820d642df94fd0b820d541ac8a3d126e333cca18caa926f17041ac89371a2610ac6d04937a56e1e8c92485c106b21bec2f082710cc2346433b85eb1b521adc381955906da311a2dfd399025a158cc4c8d430236166451e93970dda16fc35b8a1d1b3a4adc18087a32492546c5648d11126e289a6ceca190ab6331a50ec6ed0b7e1adc50e9599115217ac55a84f1198d16fe51f8d9d199e156c2df94e3256d61661ae83552c5261629cbca391a2633246d093971b29651e32e86aeb0b3141cc1198592fbe14baca2c6f506b20d541ae85c10c5e141c2959399025a608cb148443329228f4ca29946b2931b1494498110a89651e68d955f1955651668c8ccf328756fc6194d198602557c8f88ccd8d7631c251ecccd1a3210ac6d54a1d944e28fc50e9939147953f628397a52692478cc4080e781ce53f261ccc391a65650628390d10f161502c9fc359064964f6353854481d703aca8d536d841e4db2c9dc4bb058564e61b294bcb26f2b4409d8d20aba72c5c6e195d31bfd5dfea8d95db9b8e576c58d529b991631dc553929b18bd2f9e5f3977e8b830d641ae866b0b822c5c69d8e011b8604ecadf8c96a9ef039ca7b52f7a4aa15124c1c78b0a85170637a835506ba4e648f1847d0a0e) (q (ReplayFast.packedGroup 6 0x43dc87190ff022244a40f8803728ae01d21b7c06f014e0d541ac812d022a00d40c180690a7622541bf836e84cb17041328ad686df024c898911d03aa3ef402f835d127e0a7415282a11f16041c07982b5226a43dc87190ff22520ebc25981f101fa4cda008c175007600441b78f1902fa42021b7c12d007605d41ae86f502b2060c7de81918fae257474340a583e207bc8c5401182d6029c0529411255200440c8817f1dbe0a741528f3f03e23caa0c8cf89053a0a9482981f120750046052811700c2024c008817f204500461ae8edf127e0a947c58f751e5600447b3403b82ae05d4053835d06aa0d6413f803b22190296052817b02fe3bf2052d00902fa3bd201dc0a10b5a16bc049818b02d60c94b33837f223a07541bb88832046045401d848502fa14ec78c913100be03dc43380a5083e1cd439b91290eb649cc0c891350b8212cc56b836f275d1216050818b110605ac840818328221d7c033810b0f061d3419890e30e6e43dca00990886ef05ac0bd817f21023c64a08874d25521cdc39788572fd611f420b83772252121420f9135250644c21bbd2c93111055e0ba835d06aa0d6413f8157302244320abcf9326921bd42e68157269205fc886426586da2a6a0abc4ff0df21bd40c3815704ca0dda30ec0f71139099627f806d0a7249ec1d997ed028605ac1bf861d31024c4ca419081223a43dc13290ee82af055c855461d804e0c321bbd949064905d61ae817503be4d240a7811b215605d49a4835d2a6a029c1ac827f06ed12d627f959f0c1e642a1bbd34903be053c08e8119004a3e4c27f86f50b9a173c2d7927324ea3e2c25a934108fa5bd415a9081226a3c647de806103a60ddc48244b589fe65244c5417582ea029c1ae815131de16bc811835506ba278425a818f035e42aa25acfcd027629021bbc6f9096612d489891450c3a49ea110c58b03721d9c3b192d525b6488a0bac35506b20dfc1aa80a706ba63bc2d781af0b5a1bd437c83590442279c0ba84ff0a56077c9a4812d029e04641bb92b70f5a1e9442a87cd2302537456a86c52cce652431b974486ef2ac488e90ab06ee42020bac5af035e05440ba45bf821652ea0bad11d204605d41b298f482eb2ae4b7d8ab713c216fc27a852102b205d22dfcab113c24024832900f06ef0dac1bb422196122b1418085cd0b5a088457f84ff0a56077c9a4812d029e0c4c08c811d0f5a21542df86af29f618dc41d8b2524862aba31bc60f227116fe35a86c50d9e2c922dcc4ff24fa14aa110c9eb0441149e1c687cd0f9e1e9442690fc8443537ca9641bb837604ccc1c41bb949604ec4f440a78dea478c1ac835506ba08842df850704fe06ec363852711de029c371887b1436260ca138a99157e0dacb7795c30b722ad431b94231565260e1bf859113064e945e6863117cd286e43d80a704fe0d641aa835d0b7e088429388ef0dc6141c50d8c2f15621644b774a1b944a286c54d4a258dc6141cc2c96ef0aae424243dc0a704fe0d641aa835d0b7e08840dd852711de1b1c699887b144a2aea43dc50710f6339c29583c505ee339243dc87b0856270e0db93b6814f09fc1ac835506ba16fc11081bb0a4e23bc36380a719da34dc6f98c9310f60d8cb0894231ad618dc99740a786b20d744e180a715ad270e1ac835506ba141c2df82210a4e09fc47789c3014e170456240a783760d641aa835d0d8e141c2df82210a4e09fc47789c318a2164443d8c4305fe5bbc347852b078a029c5f349c393862b5c65d8c570b221b9cb7749c386fe260c5628aaf0dce5bbcb08942315c2155ca2849839cc24262477c8ef164a37e46a48cfd194e1644a0348ef98aa260c6758d3519225d044a0859921a24d240c5812d11dd260e62a86e313062b545f285910602057497349838dc6426460c90891585149e0dd86c70d6a08841ac835506ba16fc13f89c30a4e260c571968315aa3ecc5614ae38dc62b8c2c6854d1e812b8e55b917d1595260e3718591100e216c3e6936313062bd4382859921a2062c57189651e8215346564af58dc631546268f4093071b8c2c888070f9a4264a6e8c55189a260a4e1c1bb06b208841aa835d0b7e1ad436385270dc65d044e18abb3052334a4e1c1bb06aa5d041ac822106ba16fc35a86c70a4e1b8c4e19829162228965868aa5125629e24e1c1bb06b208841aa835d0b7e1ad436385271b7a36e463a892b1719149e57a8d210a4e1b9ca7145278a4e2b5c8598d268a4f149c4e18afe8a4f16447a093550a9a621a0ddc22106b20d541ae85bf0a0e06ec2be85990a4e28946908e5f15eb2c4c6768af51b7d397ea7186e71cbe164440387cd216664c46934e5f958a2b5c57f86e70b1a15344e18807114647b4344886d23a65242512c52704420d641aa835d0b7e425472f9399025a53dca938a2525ed560e1b18c92944b1644b10855b2aca2892a7bcad71a6e28b42c8855b2c41397e1ac835506ba16fc11081bb0f8e141c2be85270df24d240a1814b29ee14ac0968cbf29064a7472f8ad71a6e32ec2c895649cbf0d741aa8e5f2a4f2b1495b85c10f4d501e373836326a9397e1aa8e5f25ef33b4649916da56e0d8c3d34e5f86b21644b2581bf01420aa4170965b064a397a84acb251bf233f450dc59110f70c0437396ed2731149e28381bb0afa08841ac835506ba16fc13f852710f6) (ReplayFast.packedGroup 6 0x29cc31f821b2aa50dbe35c86390d9906460c8813b01ab04b49a480d518f5099e8bb91c9049246620c8c12d00220d740c8934904ce2c4c2a68afe84cf04b49a48637014e0d741b282670a9a5b5453b836f0b3a2bca1b7c3652a3653cc43987d304ae4e8a133c01106ba035455241918c6e00441ae819129ea2c4a0c8c35d0c6e029c13381911645099ea7a8b08835f18f4a9e95fe83231674c9c411592320e3206ac12d26920644008835906ba035409681152692349469141158022029c1ac835d01aa34a4373811502762b3427a875928de45cc2f38ad0822b0d6406a815d1a4503561b1945106c60c1c35d827f022a1eec91f80d52fc9055e1928184822b0d8ca2940d5871a46cc3e7816f28221ecc3a6831b26ae034e15f81f304cd0046053835d04fe16dc00881af075e055c33d830706c61cdc09693490ac21aec1b787350f4a1eecaee923f2fca07c408a92f501aa13f44a091a101a6064a27ec3630e6a1eec3d295dd247e07c435d83071172159435d836327b24cbc45c84bb0bfa0b0a1b7c6f5025a4d242b0836309fa2c2457f851b09ea643cb91836e89fb04b49a48363060e13f409d87b10f9a212c9c28b968eb7132423d40d5860e1aec97a818f1f9a4f6445c80d52365158609693490df615846e8813b164915861b183070d7e53749db88b90f9a1f2c2b087bb24922c1c91f856504c6432239bc157035e45b433d47358dea21b4b91951a8e5f16b42e647078f461734924970e8cf718dc0d7815731de16641aa8cfb10fa456a31bc35506ba15b609693492741055e0d7835d014e0ebc0ab8355187d055e0ab836531de16642b680eb155a321c2c5818f0e5e5e0a2b6c12d269215b448e8aac8adb04ec639818f276d055e6448aaf02ae5eda1d7c0a706ba0d541ac86f90dea0ebc33d8c4302ae15b42e64157825a4d240ab456d8b5a16641808aaf1912063c2c596670d8a4adc3d192db26c615b419b903709e613d413198871f266524ba8968d0c6e263233dc3af035e029c1ae867b060e1c1c5418b9d031e22f43de92d506265ee40969349172d1c1e5918363060e37940c788bd109e1ef410d92d506265ee409693491b8d13f618387a50f760c4cbf2812d031e4d2427e467b875e0d5467d43af8dea5c8c1aa8ed52cce1b141ae86f90dea0ebc27f93491f261734c08854508865d442d691392d1a495408e85c1861a520cc1743af835e22e40d783552e7e0d540d780a706ba1bec33d85c1256e1e8c3d587a524924b6c9b188010f9a1c1c976978327461af4642818f075d19ee0ba83010cf62a8463989c3031e5df4397c7bf0f82203c43995910ad919ee09d8aaa8b8330dc61a96fb09ea4efc2e087a30ff20c5c29285ef1875170692492db0e0e4bb42b586770d7a117c78a8c3c875f2a8415e84f50b0e4efc2b58525075e120c33d4561831e04ec6d944fd827636d227dc9eb149a04cc57f4485999619ac67743778c922722152c10b267106be1ac8355035e13ec37a86f906ba029c1529349025a09fc1bb848506261e8c3d6936310aa15842e084fd15a9170618987ad10aa1e8c96d938915ae34c40c785cd0b3215b434491f08ac332ec9c48be489f70bfc1808c2e890b0d541ac848509f60bfc61744fb86b21bd437c835506ba029c0d782a504fe12145f29349025a0ddc67192e7196618f43358d89195112161ac835506ba029c0d79349025a1bd437c82a506ee0c0495b87a326c6121427d84fd9a5e35240c78c5512c913ee0d79349025a1bd437c835906aa0d7405382a506ee0c0467192e709f6508c69d863f0cd62d9a27dc4fb0c7e190c68244fb96ca2db2242c0a706aa338c1ae835915aa4b9c568863d0cd62b1ca118ac886ef121427d837709fa2b342c48ac928462b1c31e8ad089fb162c2cb8d0f2846340431e8d2a89f72ac42c58cae86ef0c04242955f06ee162c56b448595aa162c69743779a5e5c248f842a59f264d2427f86c52cce3b54ca4981108860ecc2a197630c1e12d4bfa9745061a173ca4192731ff106be0d798ee8443063c09d95b484331a0478a41af814e0d741aa83590b3206bc6968219195a2b2c514818f0266088210ccad309f632da108c18f043106be0b580a706aa338c2cc801106ba0d6437d8485035e64fc1088ab1185e32bcb7d8cad054a1afc17f84f50f46492496d86990ad61c0422f85d10cee197a108c5b706ee08446258c4909f704ec2c5818f09ea0866b5492b684231b241b685c11a3a252c4a38b690ac2162c0c7880506de213c27e84fb0432084438b45c186da04ec975437784ca2b3454d8acb09ea161c1bb44b3843653fa1bbc6bf060e4bb4950886d0f76202cc0583770ad506be2cc86f5090a16bc1bf81af293232dc25985c11a5e3474625836d0276221a2e0c58b031e4314ba684f50ada04ec98f880c89670994881448598ae2b5c65d8d311a4e5a1c27a8587031e15b49da880c86ef117c13185d10cc90dbe4c997e4854b25ac61742a1a5060efc2a2429da16e192465c419186ba0d549d040118dea00442e74175953204ec61a4157955e04ec63f407580b24f8a01dc26527bd00461aa80a706ba63340d790ab0dea173401d80111fda05d40ab801106ba1bd40c8818703120594c454011807616b42d7809302ae05d40b580a706ba004402f836f1f7a408c49f829d054a0a84c458f8b226a)))) (q (q (ReplayFast.packedGroup 6 0x1c053803d1bc600fc0c78007007a4a5a01fc03f02760044003835d014e00f4b1b835532261d9c3b1876b25aa1ff496d901501f21b943778c4107b263fa07cd7b919c1033e2ce92ec807f00fc0679349025a0d5401e80070bfa1cd2067c03d000e029c6f18735031e001c01e835506b2149cc728114807f001c6e6803d8e6a00f400880a706ba0d541ac86f90dea1bec13f856116021cdc10f80cf007e03e466b42b7a5e60e3207cc6f506b20d541ae80a7002200f439a86f90ac21cdc10f80cf04fe2c0437d803f031e15b201fc221027613d415b86e50d8a0b8c3d587ad0f4a1da440086ef0f9a06fcc89952d0a4a0e3c05080f90a960f1401f848b29321b6c05489590e724d34a0885d50bae05ec0bf8ef68baf40040be8ee28bab054450c8ee30b7e129a171c13b202a30fa15bc16b026605441919016819f087c39a873706ba1bd437c8355007a158441d862f15f62aac53f8b1d15820d8c27a82ff0dca1b04a0d82330f621ed439287b30f4a1eec421883510e61f3caee831326a644b491f85d70baa5ebc1c58131056e0b8c3c3878d0e321f2406780650cfa182a10fc0a706ba2c1437a86f906aa0d7401e8561014e36c439a80a706aa337cbdc87a50f9a087c1c6475f8a96408a39bc0a700220d741aa803d0e6a375437a86f90ac233a4587818f044236e463a88bd0f7a2e343d9941a8e6b1cd405383591a591cd6003873506b2351239ac6f50df20d641aa835d007a1cd42b08d228e6b0d641ae8355196e0884569463791d254b22b0c83b0d8a13fc7c999490ac25d4422197628ac31b142b043378f76202c19b86971079035696f82c0807b0d64003803d01aa35122fecc412b7e33f22e0cdd7031e12d66488483a02a4ba445e43d989ea54b4b488ff70a4a152c2cd84830bde01141ec40d5896a004400380a7007a035413f9299256e1e8c3d593630ed217040c78de28b835e0cb238df8896b001c01e80d5027605746e64303a69236f201ec4b501aa0c0c1ac803d2f6e04b409d93491a4500f618180d5096a063c00885c1007a5ed4b23403d831e4adc3d193630079170606a813b060612d40c7812d269215b62938c7a896b0354181801106ba0d5437a84b50ada33a43638b5f19de086c18b87ab1002207ca96930d19ae16642b0c4ff251260442a144b580220d5467486f50d8e1b6ca4c929106ba0d5437c8cc10a96156466b8a2309fe4d247c99949302212d40a1968d0b81149e1b187b911790c0e0538359060634b227ec5592c690c0e1aa80a71bb6337c5cd8c850602086cbc9421f86c6321206ac0a706ba035458240e7aef20fe206ac35d00222c3c1ac835d014e2b4c53f835d06aa2b04555836306ba2c5c1ae821b26fe213c3d192492f5e643a003c303043e001c06a80e70aae225c321835916e1122635d91f08607087c003830101aa0044053835d0df64adc3d192db26c60c0c24484fd2abe47c434486b92e12162c0c790370ae2098c22f94251be513f61ae80a701aa001c10f8303091200443218ba289134adc3d688550f561da44db990f2c8d0c0e06a800722da00441ae8aa501aa001c95b87ad10aa087c8b6924506ba29c210fc00706021b9c06a80a706ba039c10f916d0606122454e942309fa16142c78ae489fb508c9738a9f0cd62a9a244d2b70f561da418086e70b221dbc9738c5b28466312181c0d501ce029c008835d1602570400392b70f561da457d876f1b61087e07380d50022029c1ae83591a5257046838d2301aa001c00880a706b20d746949423256e1eac3b483010dce4b9c1ae8359043e2b443b78d2a843f19ac68b40e780220d6469980d5000e4adc3d193630022029c1ae8b0f007a063c6ea403d917a323a003c355002233a41aa803d014e03541ae80112c5a039c003854d19ad001e1ae83552aaa001c55b40e7807a029c1aa835d002258b406a83592b8232b201ec35906aa32dc27f80a706aa0d74008962d01aa00f455c86e501ce155c5599423156a2af433596ef1531039e10f884b0f4a039c189421fa4862a62073c2ff153100f6053835506ba0044b1680d501ce001e003838f275a1f3434594e4800f0d5401e80072b321adc67d4007ac42149c15d85eb04ae0c0c367868b06261eac3b4881f037206fc803930d0b8a075425784890f36001c10f43039096214c3b287a5103e06fc18185c50912087a01ec527057658841aa827f0da2593c42588530eca207c0dc81bf261a17140ea803d01f212bc24489390ee1039e053835506ba0044b16855701ce24c449285fd28460b8449489350cd6596a073c35506ba0044053962d01aa039c170838f0f9a1f3c3d2884d06260c5c348868b09fa201a073c35506ba156c2ab86370022039c06a8561071a1f343e787a5109a0c4c18b86910d1613f484c463789fe14ac1e2934900ae285c0a794230232286450f95ad1fc228822fec0a706aa0d74008962d013a02644688931124a0aa4a11820f125224d433595e08ac313fc29583c52692029c1aa835d002258b406a83590ac206fc05086370d8e338c33d85fd17ce5bbc17b8c3c8cf730c4661463782860d5437c975125fe6204a4182a88bfb0d54a118cef06aa19ac66545618ece592c96a884d06260c5c34584fd8d9a17acacd43afa4f25f520c8c63d0cd623aa06ac1910c6e00441ae835901aa1444692813b326e) (q (ReplayFast.packedGroup 6 0x15f48f484ed0a82151c0d381e1041a105c222820f216e0bd4a048061074a450c1148c4d310e381c2a6822484533fcc908919d239a48349008091058e121c25842259c0e37cca068dee81f719f428386672a4a198437986f70df619cc23b807f00320294095883b2f3619a485b8225082a58a404480dd0212042c2e782290a8215142cc85770d4e1ad43a4949d069e0e9407d90b702d60a746af8c4d29e61c62114c10902fa088c1d4820d1aea5c541848228844b19f428397a50cce549433086f30dee1bec339847700fe0294095883b2f36020c26b9399044a073c111820d04ea3c74bc290d10a761cda112d5250cfa141cbd286610cce19cc23b807f09ae4e6439f8067010603cc15a84170de620ec37b80a5216e07b4015979b0df619a42b1816b039e08942be85cd035613b4197858304720b7c25785a5102a204c3ea935704d246f48e0855f20a9160e85b9146844b5e6c0e7939900ce11dc04180f3107642dc09585070b3215dc2d38715253a055c11283a51aea182a26bc6f30dee1bec00c8507014a04ac015979b02f264b435391e90a8a15dc222949d28120552257c1db21050b7e25784bb247508e611c913e80c30184031908c847316ec8a1412b907600acbcd8507233e4fcc9898205025642dc1228d7501da0b641a482df03561c5411c934885bf073c11cc17f074a08a65dc91dc8257006404480dd04890296b9086c7262501fe33384770cc219cc37d86f70de619a4a9285072f4a19f411c80a50d5e04ac9cc873f0452135cb90840f0a7a4fcc8cf93990a0e60649a280ed00fe15dc16f407f80fe13ac41d979b0b9a47a40be83a50b06381c6af87f92bda25d22c1d1f522ae3164684836b0e8914f6c55808885bf019c00b807f01e60b641a6830c845319f428397a50cc21bdc33395250ce611dc11c80a502564e6435786f310765e6c37d866900ce08a400b8081009601fc20a85750a8a14fc0f385990aee169c0e780f3061a0d341b082cf1aea14f2114c67d0a0e5e9433086f70cce549433984770472029409593990d5e1bcc41d979b0df619a40338031024e048c2c182292f0a43440e685450b32105404190b712aa03cc112876f05be182e1b0853d8a7a421c6118b3d0436462229ec6e3193e53cc4368c0b1caa2a52112d0b72f360b3c81e85c71f7e42b4812412b80ce0124c1240a58de61bec33480a52c521cfc41d86c70aea1a9cbcd850700ce090c07d812b0aee15040be816702ca073c1118031328201fc1a480f3059e463443b91e482571b1c1218575082a1ad4353979b0a0e019c0b5978521a20d3c2cc85b30a7a04ac018804b00fe03cc11282cf207a0a746af8c590c160db465e8b29042a2d8214ec29d20e23ffc84b944d21a9089616f83610c16474491e91c1245a469c8c486030c2503ee0bf9110814b1b1c379883b2f3619a40338083010242dc12182250062160c079874d059e1dbc052814302361c52052c16510761b1c85b86a72f36141c9cc812b0aee06840d4854706fe49dc1c485c92ba21d4c7ff91d12382469c91b9189014a03ec12487748ea742dc84386e31672451c3a985bb227d1d4eb968c148e9b059436386f3107642dc33494fd0e2a15dc0d0854724ee1724ae89147227e450c8a48e73224216ec37f94c68e2b1b1cbc290d10a721cda2c1c1a50b66434211cc23904771b1c3628648847318bca9286610ce65e6c379866708ee1bec37b86690a0e5e9433e806702d61abc3cd878d0bf658a439f871510425e14868834d09d216642d9887d0a8a57ac443803110be08a4088811d039a57441d28163032e2f9c4024197aba2065c45787b50f922a5c54191e715ad065e2b181d517723e34a08874d0eba065c373858282c7225c43d8bb91f1a42bc18c816304721d4c10b932b047642c244bcbe72141221e033807f01e6193c16f8e3705e521f60be94990c9d2086283857723d214fc0be95eb293260ca38ad5250a0e1e34b1486f70d5e19ccbcd86fb0e2a0d0c2bb91e9272e05e40e747158a0e1e6c86881e90b325e1437985070f1a19cc37d86692a4a208427483610e7e18bc033864f1c6e52642b6817f00961c54ae8880510f757443da95ed1cae578242bcc1b174a290c69b4821a1a21664bc295250e7e141c3c686732f361bcc37b8669293a193cae884e906c218bcbcd816b1c6e5264c0e817f02fa0dfcb8a92b1065e1f24402c7f90ffb5b0c94d47f99bde371c6b997331b411f26ae887b52bda578471f8e53289a38aa3dac6e30e0a44cc38e86870d7e21dc41098090be51e6e325878d80ce0204225954700611e0e0a081c68edf09fc1128d748e33381c38c87048e7f01341f84737810613b404086492e151cd62ba864723ed1c66ae585950b262bba33ec5df08f2199a305cd5f18b22104437884d2712366c38245fd8d46150a2ebcfdd0276279a2eacf891f9633dcc38842d20a112c6258873e8b8361c47c4456d86fe59bca0b456181ca11dc2bf858128521aa433344b5a5565042245c10d09dd0f66ad7831287af1bcc2e74303812a02447eb42e38b260f4cadd98d6843f128c1eb849e822b19b43358bfc81f3086ca8986352c91029e2648816807f14140a7403d8c6a17d2008c2710bc20832003c00706ba00f45908011000e029c01e873506aa00fc67580f90b8204b418140f99bae063c09d84b4807f) (ReplayFast.packedGroup 6 0x2a76009944a9537004c9bb4a998026614254bc0133075293600996089497004cc1a4a298026587a512c0131e4128860099528943f004c8054a1b802659ea50cc0132f7d285e009978e942b004cbc649ef802632fa4f5c013285927a6009975693c3004cb7a49dd802652aa26dc01309b52756009966e8eab004c3aa49cf8026565a4e2c01327a9270e009945e9377004ca3949b780264f124dac0131f91264e00994289317004c9fc40f3802603ca4c1c01324a100c6009803092eb004c920496780da424a4a3c66b1aa525063368bee927f161c2c98d4c87fb04cc1fe49398716098c170898890575244344901e902719d4ac643738b260f4c40986870d1220ac1b94935abfa4c22498c21b0ba60bfcaf39540925304dcaf2492581625e6248ec35d01761e240e6845f2cc124662ec97a892270d6c89d490b8cea02ec1584905a44e486c2b390cc91df19ac6b7478d86aa1e32475c3df07ce1e0a474c6ab21821982467c2732c5662e245dc01306ae068c45d84792ce52316009984d07ce26a2460c655069922661ab88992e2d22a645483452f9d22be267939e915319c423997590cc61764a0e407ba4124644354807a913b1b8c6bc407b88e65d6403d857e9113004c2ea8c6300611e0e00983ed2f9e06a4bb3474180da1aba2e2c30b029d01b6009874080d719cc37e4069a6021712033c19f0f05008e372926680430f7c295401f802619cc13282733172198c3558a0926ed004e467802312ce22740358889002600840368e37003e40140a98a1529b601a4033931129f226d409b821b1dca400c0b8903a913b5414035c889002600840368e37003e40140a9806900ce01ac77c976c911301b40108e371111225e2cc951e80db01b446748878cd6205243ec70f06b60ea243dc1371151218e2cc914090bf092470a485786520e7a3fec58d0b3a27723fcc6730cc101b603689128fcf40fc775824b205901b63f3884b139e0dbc4e2806d13a91f9e3f383290f4a518409682ff062a086c4dd47e78ff21ff4444406b80d63be482447c98ac611ea036c06d00d251a479a85990f91071e0e487e7038d20863019164902b1b94bde448985fe1222074c5d331bd03661ae80bb0cea0aca010c0e901b2004c01082f9044e233c03580671e11204e33590be900b19ac2e988c48ffb01a403390788ff301a403381868fe7549435492088fab095479b47c980da01acaa295670c5e648a3dac27b069d1e6e02b96a28f1b09cc98d834d0d5607a499390928eeb14043ca47538ea63e04485922a8edf1aac35386ad0c565abcb6e475d8cbe199416b97f28ea7218cc308f708e9b33042698cca8e8756bc18986910d2e4e9a312c6ed25f5187e35997450a524bfa0dad2bd063d04fe7dd81b5204102962508eba80c301849dc8625073e01849dc813f0c460b4c30f823505b24d143a1875301491d0e37886f9075118969dc8e87046a628c169874d00c24a1c2508d750552189429e804920c64794298945523ed189611a8061027e4a1c2508f310c460b4c30f86250ea64c4a09fc0f101be518a030c61f0c46018400c813f05a64d14078875289431284b898d6f0c862ea2250cd772ffe2eca102c4c51e5904fe0308017003208d410284a105a604fa250c6250df61bd436d8743061a4fec192413f80c200649a38625046a04fc37986db2772598a102c6f705a604fe30f86230cc10186030802b0a7901863a6817f0112037c311810b0212036c06b8e870c3e628c0338031040a080c3ae80610552187c311945d09421d0c37c813f038e1dbc713845d0b8e3a223b7ce431c963e2472498011c791d76101861f0c461d4e283898c8e9b11141d9874d048e10549ee940f01e2090410386668e9b1d34222804d00ce0ecc1f786250c46610427f89ef02864c4c85280308e9b1114bd54745800e0aca20ec41d30f91cfe912922d083248da39bc091012e3e8a2b9c573098e0efa38ccc2b05ca351a38ac35506911ad61728c288cfb4904297460b86da32da2eac50f0a1a00c22d2c54d1725160e33a98c68abf34ecb818d4489170fe4078848a89af1c2c8f144b184323e3a257d8b90992424a1a1c051044d0c661708f2e85bf163cb0b42b595ce33e46a2842b1c0d0a76bdc8dc284eb1b8c3738cfc84d320646e741d58ce61784138866083a707540e981d92141075683981d520f509961aa827326f108e62ca813b2a6108d622595eb0c3600bca2380dd048105860ec831902c208d2114d2932e41089604e9116832f07841a18f1c82c7036c07784ee807700ec1328ac4807b174c10d803c8257177c2f0988081f72304365407f86a60d22030c5072f4a19f433086672a4a19a437986f70df619cc03f80fb00c1044e2a8854d17d903ee3178067003200acbcd850702d603ec2fd86c72dd64c4c94e82fd0612559cc19844b27ca38dca4c992b0fe60224b8a817f02fa4a3c06d85cf2cda15040d58599022604ac7e58883152d044e2e795d10dc6058c3da8113186200ecc148cfe82c757445f387fc8227173cae887b517723e342ea8113032e058a095d5d10ff204ac11288ab10ae152c57f42259772621c2a583d10baa3ed4589412bb10657b4af040fb8c92192c362933f2931018633086f70cfa141c03f95250ce65e6c379866708ee1bec334883b014a04ac07d80ed01b607442d985cd02ce))) (q (ReplayFast.packedGroup 6 0x57cc57c4b6f9a0218c431f8b6e9e3b372c2a68df2991b32342a68c789a17624c6854f15a5de3bf2783cbff0b1e306a77ec6c7081e13fcc8293489df331c42c98c7e9dd7346c1b18cce9dbf481cb184e73805a3986284971c9cbf324c2a68c7e95431b1c20793f08bab175463a859115410b7e16f8b810b2229d272bc5950b262ba26a1c54d240d34d66a185951a690f6617f813b07a60f625c2d6db18ed29f653e85971709349e69382aa9ca7165409d88f49be30bfcc144d2f9b9237c469795d516392c363648b0c9c97354c2cb8adc9c8719d43ec4e3f82ba51b2573c55d0aae296a469c6b315cd031e06388d31ec210bc7b64e2b95764d22713c5970b1631a26fcd34918c6104cc824dd7960616245744dbf8b163632391c6bb0d9e1c8c4154dbd8df60f5c6b481ce9057366c4154db982a23e226d9c5cf1ad25e5a639cc730b12319a6cdc68f0a3d17562ca95e8834b17540d2858092131aec17f81370aaa24226cbc3cd1b3d36262ae8551148935d617f821d2bbe5a74b6389910f4619dc2cc81590f5e640c1144c838b0e320a6b9c7a52cb935ae3a586289ac352a4b058587181d356605984a29aab014402a81ce9aa31c3c9344d219a42365c2c98db89a9b60dcb6c8dba9a93164c6c74d4396fa165c53b4d358b2629d2698cd310b4b16945d14d318c7237c42a68dc89a5f37242c68df086eb0b341ba4d2b974616345c944ed81ba03c427643918722449265eccbd172534a606e80be9a4f57341574d258b262baa690c58d0b1e360a62ad39918aa5022685ca570a9a2912682c3dd13d1340669c863916d933fe2cb8d8099d7005c0604ce799ce33aa67bc5931b6d33ae5d686391bf9339e318863f17613396a1f80c1294531762838c5c99c3082c3314cdd830a061c0249584998706140c38147011132fe58d8c230146368265ec58d0b262e0265dc053039d32e6c078030995f001c15843e787ce14b429583df15750f9e281897515760f9c2984ca985560d0c1574c898c863222648c5870b1a3372644c63d1759321e35b85850b3a4b32631c1df07da3e4a62fd0df1735316e4c185ce852319bc14842118b16084262cc5cf0b9a16ac4c14c5587ba2aea628c5950b0e2c0a626d37f288a4e8a625c5a908ee15ea624c58f0b1a3602622c6e3263930f61aa9606961b12845864c378a122aba5f5c59d1f6e2faa586cc61161a212c3d28d6f05fe0c4410d8b7a98630ca48fb4c2f8f4a3066b11934897db1ebcb42433786da5ebc2ce818f066e21b25f2c58709ea5b5c95b4bcd8b4e3fa25d2c32915652e7617f83130b321c9c3d145418a8e150420993dc96ef0d745b2c0bb039521ee2aa887a892b12546bb493f86da49249b188410b3224fcbf24b618b3a54425a1c8b90a4e166449fc18b0ef123be2ce88b8892b128424a470586da063c3b985eb109d12564778495198231846bc836d161a53cc42585990f765f940c587790e0923be2508495127e0d6c6608b61168635e41b68b0d29e621342cc91ad2abe594c0c5812d17de1de40e680bb1ac623bc40a8d5296c30d6c6b98c5f06da46b4b66955e927f19ec630932f1a0d1dce0c7858b127d1c1656e818f1ac5178e387915e892b35dc6ad8495198235e46b78c61060e0db42f1947715ba18fc3b9813b202a1554a5087a30f5e4d8c38245e3998212546bc8c61060e1adc56e813b23e1159638783a8892b356c6608d791ade2d842b285e328ee1dccaae96c90b4e0eac8a085cb1a0e12540e7812d22d91dce31f836d060e1adc36789091166212c42481370f761ebc382c7512d09178e6bc83070bc61c1447793432ab91c1635b8b652749178e1b686b7217621a442588490b321eec3d788473016062c2be84f32dee174cc1588030ee65a122b2ccc11af22d841b683071ade22742b2862f0aea358c27a85870e0a178c2f595068acb33046bc8b6106da0c1c35b856516ca4e94477894106ba02ecabe91ac96cb146c8f84b619ade33045a1cd7930562d0a594c5a722812c4e2c993a4927f216c9b188468acb318435d86cb127e33042b2836d1af115966ad83070d7635e48e78d630d96212c3fd82e90b0e15942f293a4927f212c40587fb113a35646b0858709ea54b417491ed127e04b41e2891d12812ace7ca8ab32281218e43194f28e0b1afc40387050f6221b42cc831b063a1c0c11681590cee08a2588c1c903620612586c6cd27121aec632493f909a212c44e88ef100e24fc6aa88151a9525064a08d6e961319fc34080f28cf719ec622867b1a1632a2580c67f2992131478a467b8cf60d8c6188c6495ff0abc94e834295eb0bfc5bb4af38ba61ae4be54809901215c2573c4ff155d2b964ba852c95c7350cc4c4947aa262dea021c0dd008523be47789471aa12b860cd8a1895af3c1c871817120ed2b56036866695a34c5ca514acda77a173a0eecfef006603dc0ee4acb825a5102564c3c52a55242e1ae890a958f07942a44ac5a7fe0aaa0e3d7872186052429885cf0b9a014c24d8129038d2b0ec1e972c8c3f193c2508ed08027004c30f467d802619f2112c0130449175600985d48257004c0954abf80264bfa55dc01331012ae6009992e8ac3004c2b0456d802615b255bc01321e52ad6009925a9567004ca154ab18026568208fc013023d1d2e009874a955f004cb754aad802662ca552c013269d) (q (ReplayFast.packedGroup 6 0x164cb004f0f9e1e05c483d5297b1c603ca949c349070a4a3e1a481e1069d49f6bb981c8a4f74f74a07865ea4ef2c2432f51b9a37230a2934c66d182d19462f08650a4cf1a14a0f525ba4b60db41b58caaa4b730cc1b28c46954b1bec25384a502c6042c5525251ab3a1292328c06d0ca202743ea52458b4e2222920c3db0ce211c4270849ea47b068c28684790b0148ae0789592a443604c87f5217a47a37fa90ac5df1b6b63848e94d3799da560c69b4d8181ba037c341465180da196432880e323c52fd635f8703325221ba39fc27923a5109e37186e51b69107620e8427245648842109216883b107439f44239b0219ac3368bf4883b107490e8423242948ae216841b245510161dd84051f1d48f63358da6a47752cc1554d81980a19bc6c05237b026326a913d88724475d341b2836b186909f63388ff904fa197a90dc4070a7d48466738e06a4034804536520d947619ac53152018c7a298a670c415299a4f740788ce0a3f35dcc9d8834aa3eb17e4a1d83d31b4547be6e7854d1bed47966cc854d1b092b1e35386ad03d22b1a8f1c5df0faa4a9434151d388e23fe252fc55514bd4736ca18a6ca383370ca968dda90b311dc42c51bd8dce33ca08ac115183e19bc6cf51ada35a280a8dcc66d1bfd46ce35386ad271946b63368a62a34319cc159519d8ce23d9a517c64f094228ba8ccd40f0735365e6cb8dc29b6f36dc1e68d949aff0f3c1e88d7ea3273e4c1d98c62a0db25dc8364a2f945e47da8c7c6bb207d455e8ab8542a28f5dcc0e54f798936058c7f24f6b8b9e17347b2c10d098213aa67fca6307a229223a9ccff1dfd10e62b38f7888673dac3a9843f086610e47b245c3a3f2170c8c79146a0db176461b50678466279261bc83f186e00c240bc8171f1d3bce8339069083e41b2778cef11de5462e2ec959e9f033b941248ee69ed71d4c7b58435085a3e027b5cf6b087648828bec9f71816154c502515781de504a8a9c49f27ba031a7bec02d07dd1d4e3a98f7d085e10c47c24f7d9efa10dc91b40058496001267fcfab049633fa56ad7e915a93e0e33884a49e8b3d147c1514994b6134c51d4ad589d6130c55280e515a93e0e8f58f831ea53d9ec5a866084fb0b5c13e4f2b8faa4a14c5a85df25491f563308663013e01b23cfc23319fd1d4e912921d087a3d9a173c23f268e0e92162c2c52a063cac1279168858b464c3ea9152857f015c1f742b9857e0b1c16291b8800703f415c82e70f3e4d9c9b48002806b121c4ac4033806a00cc7c440c7818e1d4a8a3c5c32a453d468f78f549e8b3d147a884211e993d162148f44a28b042c046513f89a6369a89cc0f126c103261d483a327a60b3c0645135acce36be27f93490d8a3e4c22199049a9336c42c58afa99933524b834abd9992165c55e45238292148a628cc511b5e162c57b5133962e063c6ed51259a220f4c68f4e278cd64e92551c5512f612a7e7138a9f0b122a8a88bc595154d31ceb888c72a1ff57dc63b50fd8d9a43de425884d104a55c2879cd71272143be04e809925b143563739812a19b3a1c15950c58d26149285fc551126942cec298c08923b54b4174812d123942c604e8099056142be5f68848a15b163c9c850ab81322852805d00b2d82161c6e950a59ba6162c58547e3a61a1f8cb2350a186c64cba84dc6f506ae071a291c35d039e02d4a2090c30a4614c284bd31508ad42568078a34a1231aec61786cc845f08bcc9d4c2f985e212a846c21b2bb9422616982aaa10f093c87c5083aa4227bc8b550818316634a2ebc5d71fba29226fcc6c709fe37e2415c66f0b260f344154bbdb0a62ef283bc58f302541ce364849486e715341b9507186b25cda40ec63d103935c63428d709807105c6014c5593423152467c355119d1cde0498736a0cb140cb7345bd8b0a16f282ac3452cd1414e15c92b8974f2e9c33050518d8a64aa558c33d15611fc62cb87f0a07f1634c6e4fad85ba3eb254cc0991531075e0eb91a0a07b1aa4b444ab58a0e2ad26b8c6e931a923164d088c4980710f46b84a29b0ea28a25f8c6732a29001616380048e8f05cc3a348a38dce228a089c11317e12fa63629604943759c450d411397d2044c2ab8c02a05b104cba1502580ae0fc21f5c6af265214a41f55021991e163463d500f8aa215745244b038b0a16445814a87950e162c5e84e61805a104c7304bc1950a16445e04cd398d6163c6454cd199a21614669500bad8236da804cbbd1caa2a12802d7970236528a800c6c917493ffe5af863f19dd3fce55992ef065124761e2891c9fdf36842cb8b1a9fd31bcc37a82aa9a93161c6a44dd79b8618fc5c94dbf9bae165c6df4fcd8a0e169caf14fc98e1e2572506c5072bc5282e506854d0ab6282a7dfcc8f0a9a31ea7decb1d0c622c5a692cc970c623272680cd012be634927ddcc6b0b2e2a9a7d9cc971f4718fc5a84f8dadde325a7bacf7515f616446dd4f758b1a16545874f7193c6165c51c4f6d85fe30fa7b0ca67141e0dac5154f4183c24c9a79fc52d32362aea79bc6bb0d723252798d37f2bba30ea797c1a71e5e15fc3568fda9e5f069c2c0476f8d421dba78fc40f15421ab40b38fdb0a8d395e041810e99ff404c78f909a9907320c63b4c759cae33fa506ca0d0aaa31d267bc58f240d31266248cf71b293c866e5855514d533fe67f8af69a03) (ReplayFast.packedGroup 6 0x29d621193af14ea29de846903094eb5ec4574498dacee1b2c4258ba114ee29d498693cf0dc641045d64877904a372c43b95fd043650ec6d2487792362c6a431cd7f1b6d109e364842706522acc58944279652109c3648b130c92218c55988772f3605fcbcb4877adfe139c8a08ce503c613041ad949b10ee178c4e28a9b08b6101c29d81830282051c036898c90ef33944f58cea90c71b2485b9677161a21dc2a88f650bc61b341b0884b10c620946e548778d9242dc32484272dfe45047b292250982474443b84eb209a042c7c24bf79d163a6c1258e2296272fdc08a86c9216e2c4c9d28c2b176a3804702821515e92fde63a983d1a692cde16e83a489bf61a41e0446798ba5c049e94427822a1b2485b83c52cee137c366884b104a119c6c58b37084d119e36484df216e192423383291a9a47da233c5070ac61b2485b967709be1b344258825022a19241e28bf706b632ec1f8802f07660ed4121971708ce31e417b85f1191a3484346981298f331246c64467a31241fc9169233234e6024119846697ef212c41286c9022a42dc1e28d951bdd137e4c283e9078a1c3c5948bf71b664094abf91410b5e5bfc939844109be139c1ad8fe515661c3c6d9949b02f627ac62d8f350bc609e4942866697ef045436490b72cee2fdc17b8d0118f12fde63a8bf6966f363483785f90436087459b4d8da1fe1b3442587a51b1a59749d28bac9b1b3ccc60a4bf988461b342a6884b163e2fe43d295dd21fd31e6aa788250bf24e94af64bf7a74a326c6ef8b1b269e371a213cd8b2cee1b2c42588250f4a1fec5fb842720de4dec63c95df180d109e2138ede97ef1b2c42587fb08460ba46c6866d17ed37beae890f69b2b57446f78423275e15345fc8d949bdf37bc2a693a51b9537be58f85f9274a37ba53acba116fa206453a50f790962db49d290f71b8d4ebe33584230cde305440c8a909b37164c2a883cd1b353c9e10a91609977051c65d49798cee25e26cdcb6d10961b2c342968e96db1fec6cd472d8e5a2db479353ad9f2a4e9e4c196fea7431b349c496749ecb5bfc7b29140a72f05340e74cebaee233ac5684ce586b6339261bcc3700621ab4209854895a34014568507f997a4c3483f538d8e1e0d6c06453858b1e4e92589cc7b18de2c4c65253779746163c5c353699bca0ba46e7536799be0ba466b536198ba53641ae8859156a286413682aaa6af30241748c12a6a71b247f952318e22609a48dc13b123648c4365534f89ea4d0609d96d712d52a4e604896b15254ca65c9896b14fd4c1635d93052cb9398e9ae965c953f45dc7a9825523911a3e8f8953b060230fa28fc6cd10961e9454f9390884f1a3c28f84268c3b398c30e525d97e2014cc6c50f383c603ca84ac215114d2a7e80a8a9e843f11cca928f8f1b02130c10f4d9b9b36201a52fc54d14bd403e84a900f0aaa356a7f2d1412dfe16bc6b48fe4a1ab15441745041926a1b2c92e8dcaa06319ac3368bba9fdf1b9c317836d263a19dc0eb90b69bf34e2442486b70dc62af408a93909887310c37393910d0e1aecad182171795310e6218bdb0d76085c879486ba5623fbc67990d519351d4637186ef0f821c9490386b706da21ac3a8931c8ee71b8c37787c10e4a216c90386b716ba2d3453d877306da60c45cc886b127e1d462cc8750957b36fc55e8c75127e3eea5c8cefd1bf11d4633b862f060e0c6c18e822d0bfe05643a882290aaa2e4259ac6b70dc64e249c8884b166a243c3358b2c9e434e4480f86391e413bb68208eed049640c259acb350cde2e0a6e5cdcb1b8e2e5c6b68c0c974f09c45d352d9982e163460446b58d6a2eca962c4db094d3d0e8dc926925d25bc2799c54d1809368e3078f349713035c07182f927dd272e30b89ca96774c5496282ae89db13b41fc4a8195022e240518b3a96db1cb479982491e851ad635a8d4496d711b40794b45968a2d325b4cb6d16ce2dac1b98b689b232d2c1198b06969f4ca45d44b4b9b4619ac6fd4a7794f629e453b837314e92c1e9958c9695df2d2c583858915dd2d2e2cb858b1b212d1e10b95a2968b2d1c5a58b4525b22d3a99fc66b1b094cbe354865e900b0f4c402532b8cd631ba994c66b170d4c3659c866f170d422e8d391892f12092484591d097ef2fdc49a8c00a0ff1b2c83f884b0dce1a3c3fd851f16b12e865cf8b81171a2e8449a52ff8dca1b9c5e850a5a5fe30a2581cb0321494c2627098eca4d349a46f552ab84e64aaa80dc4e3057d361e4c1845695fb302c6c380a315f93ed67da901aa533174c94c53018cc2198c2ef847aa5ff19bc6d352fb97e2013cc6c52f79bd619ac6cc5149a29228d297ac5c1205544662e89118a56362549584db580da36d401852f3899e3e3a612c66d184935266a485950b0e2c12545ca8b0b2a162c60052eb8cda2f1a974d2690cda153460452df99de19b45eb52b9917a4ae491f52d98c620dca546cc770b2631aa545ca8b0b0e2a32658cce90b1a335a656ccb10b1a32b2966d6a11baa161c6dd52c997c619b469d4d378cd61bba61ccc391a6d075e2ec8dac822f045c0eb4bf98cd619b45fc52bd88e65e7455a52b984c6062ca9c52b19b4219bc6114de78dc61b946f34d8dac7a3632955c34f251e639a952d4bf08e63e3a950c8070dde1f343e095c4a537166433b87f2a5330f4cab198d6a0f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c55ec67308066364a6c8099016a21dc4f584af0d5601b40cf931a951b3e5462592969383030c00a972f0d3a19cc38787510eea198433b972328851a3e663982b17010a5e2c9868e802b00544e08297157a2a34561c66b053a2d3a55ed38910924924425880b0f761e94b0a93a525ee19a424292b7025a4e64c62913308ca40dca4b82c0938300549c4884b0f4a030c4e08a7d15192a46c5c84af08f52a369d2919505bd29f65a7908d265527064e08a77a4ba4bec29849c1ac2a1adc371939111cf4bdc58b88191b85005606186cb002911fe2cb8a7e802b005423f88e70bae54da347c66b100d11fe63a86b70dc64e4490695fb1b85005635b8015052e4d24096868e852f0a5c4e088e7053b60ac6654297a712212c3d28c75274a011e242829d162d005638780c306b2005435991412dfe4abc2cc94f306c20e94176829713160d3200aca7d0186239c364840317e2497497d98d905da006400a801b008e4d1423f864f14ed239e5a788e694fb030c364840317e2497497d98d905da006400a801b008e4d1423f864f175229de339835917ee49fa537ccc530562df24e0c66b11cf465469a93a4912f1aec63f487784e6233c79d8c3d09922b823bac2ed06b20a540e596ff131645023b9c67304e6424c5048b091ecd1d46b97867306b2178c20182ab05aa5ecc1c346cb8d665cba23fc2ed0e1e062462c90b9072a233a1bbc67326c105d67fd8c8708fe0ba2061c0c306ee05d40ebd6e31c0105d60ba862f0d92147c25041758dc6109c0ba81d70c7e32f4b228fb283af18fc3648fb3170e59142c985971bae3fcc53f41758d921284317851f02ea312435b86e30d921764250862f0d8e103c08a81d70ede18ac33b82d3263a481c377836121fe1eb403f965d0ea22d720bac6c9094218bc08a817503ae1a048a085af275905d6364862f094205d428fc40f0ede462a0bacc750dc6216c92486ef0f5a1adc36485d9094218bc363840f03ae1dbc315867705a61c0c1b0807f0ee6566cb2e93ab02e9109eb938c1e86ef109c1bb851f261a2634b2986e316662cb483b8b268a3f109c1bb851f2562086cc298d711e0e578228fc42706ee4e2442587a514ee1b8c561437786ee1b2c4c64377912e4e2442587a50a3e0ddc5fd451fa712212c3d286b70dc6147c33790ad163e5774645451f982a163c57441178976045a213c4270a3e29bc4c6451f90ee2634977930d0d6e4e243ba851f109621241e28825166a4d2455e812d0be21a548f8487791ce2e5c59e8bad17162d541e98877136f44dca7348e7a61a1b8c9c4884b11ce594c5968b2f0b26201a473cb83171e164c59a4897993642546114427884e3804435d8531855109e21386c91fe621ac9c4884b104a225cb5a88e68a3f1adc37194090a6204b428f48978d662c4c3ba8df890d74e2442587a5174221aa3bad141112e1dd2435c6c917f604547f989c11521109e21396532712212c3d283770cde4e94b2e8a8c884f4e2442587a51742109a2b2c3d30bf1109e6028bfb0b262ba2061c6c9216e109c0618565261a2634365886b2ca627b45998b2d0ab633da4c6cb3d30a62eb2435d2ef05be2cd2365cb9f1706163c59a45658186159436592b12cee21ac10d937d1be632846138a6b0ab64c12365c5650186109cb3b86c906521b2c36489b68d974e2442587a5131a0454365965d19a64e92365d38910a6207c42487af13fe30545e18c1d0ab60bfc365823306360d849a4814d11764e6c608498d822a26322b2d6770aca4ac4435821b26fa614c613486b9936398c6114565a712212c21380c3022a465408a86e325de58544034377acba31aa061ca7d01862eb45d88b552bda2bd2061c37714fa109c36483291fe626dc6118a67163632fc0998215205e030c7e143778d920ddc2b2886b136f086c32491788acb0d4c4db94930ac90dde2138a7d25621b249a4812d06ee21acb0e85d31c0921ae21392ef14fa21aa1bbd6ff168a1dd41ca956b06ed2d1693c817f0a6129f62138b4514fa29be364832915664c349c4884b0f4a2634b1789ed14de42f45934a7da61a4e24424914125de1664a7983610eea2cd455e8a7d26fa0bdc2e383c50b16165ca048b7e968b4e2442587a5084e1acc3648b451fe62e845894b45a712212c3d286b325de2d145d0ca7723291dd697791412dfe1304387835330da0e947b5810d2786271479d83490eea0c2479f4b45a712212c3d28df931e219a49d28fbb2cba307a589cdf9131a19a4c784a75aad63c8a4c6d38910961e949d28fbb1ee242f4af746cb978624ac5ea4427884e1b2c6738d310dc6460442587a5131a32f49868806931b18fc31c8c1d2cba3252365c4272cee1b2c5fc947518f21d863b08b1f043615346e59653165d1d862fc943b1e3a4e24425965324c6147460341138d92594c08946cb884e59dc365884b0f4a1d845a28cbd166a21de59e95df17591d86b3b842710ee1b2408a8a75162619244c68b750ec20ca475e8f20931b1b24324898d05a6090cb28956b003200ac8af86f30fa92c4e2138a7515d304549d24a75b07a31223b0d1f72312469cbc48395301205f43b0920e931b47dcbc4908b2f365e5a43bd5d110ee339c6989181240e212c98687a514e921deae8967710ee2fe4a3a8c79274a644478e4877aba259dc365884b0f4a263453a933110ed) (ReplayFast.packedGroup 6 0x6dc2ea84610a0e4e24424924910961eec35b97cf2412062c2cc884725da510c1b08677187a33a4560881919ad17562ea8aab18f63efc48d421f836e118410f85d914261404487421f88c211cc0db867127122124924884b104a1adc10f86a90ba2177c2f097cf241216649768361121e26e453d86ed0be20f14c798f830a5e0d4c0278a2894f74e24424893f10961e9437193a5184a4b7caf38353035228a44628053280526e6c298bc6921f26e47ba938910961e94371890f152526e69c4884b0dc617543ecc90f178d06de23086712712212c371870f036e0d6495786cb24b21a7450987d91a92201a3ecc461036e1b2c9c4884b0f4a1f644dc8a759f922c324dcc7a50dda08bc5c9908d18f51f66555908d14fd06de3719389109626e440384610f4a06dc2ec87d914ea162c2ca8a7b102a4054c29812d150929ee9c4884b0dc61184c299009177e14045094a7588c22aac40a8ac08fb31c3c338835331e21f6434f8a751427549490486771af520569c4884b0f763f14c05867704c6516a0dbc6e32712212c4dc880708c21eec3d28a13102a165453d901530a604b40db8847150b2f3c9cc8a8694f74e2442586e330a62f148048af3176d284e387867106a663c43ec869d043e29d240ad853102926e623086710cda4e2442587a510921adc5e38a93165a1accc788bd6902b2a142e388a68fe309cc47c86812525135633582f12a7e1aec2ad8a12891f0f4486a429185c20a42231c8a726551186231863f08c22e1a231c12f041e229c097820f26565402230c46308c2165c335812f090b083c7d981d70dc64eea23fc3011ed9118ebfd8461825e083c56c412f88fe04bc6cf4369861227021b3d3a5246d084e439956e825f29ec59f8485166611fcb0a812f000e29dc3398c9719de1b9c95041398dc646f2097cb3308fe585459e8c1f0146595c0968139025e325c0518deb137226f49cc85311bb60f1437288150fe2123c84c92d508c6118426a836906ce57741099336967f29ec2429349025a11fc3648b3f16aa2d146df85970756169cb1499171f792d5637186e50dce33cc9088ddf23162e441d59629061231525a2c4ff1f192cfe23f84891f761a42242ca7b16664d24096847f192e45b408a8a77090929ee59f847f18ea29ec58b8c971b860bfcc1486e303ad29ee5a293a514f6371a5a2d3a516352cfe599866f08fe31d43648b3f0c5e2cf45a28dc3192e574c09d855112d645b458687a519de1f34c6c840324ba1f5c170970d2e0a48425a2c47f183d2cfe23f8b3d167e04ec2448c96967f11fc6e14b3d88fe2c5a59ac01b15212cce00a847f1a752cbe1e98524965b4adc9bf812d0bce5f34279852c96275f1c981840295d304ec18b85ef2b5529c61b082e10e4111fe23f863f15d21aec5384af58f4a4232574d32b232929c69ae908c9243098cbaa447f970e0054335892108fe2b8c5388b5095c71b242af4a71b2662ed2490c9211a6a165c8488a70924319ac9d286850d220f141e9812d0a622e5a342d0fd0d0e1a1449043d98b2e19ac1ec41918aae0642570c6e30e392b0e77e8d4c832319ac0c84ab1b0a6306a0c8c191079e499a54ccc2b10063292545c66b23c929ee09d8691aa3a1a1434891f094eb614c5454a6f8c6a48a24e0c5e13201069600b81a48e7f177c39f49bf8d664f2a474c5df23a5008628180208e0b1b9438248b78b0e4aea19fc33f20a920262c58808834b03840d248a9868223a2444c8b7111101ee454807a835f15340d7456181be1582473c09b15611dd60828a988ea32b8c9cc43358ce649ac8aa8a1885bf55ac32482df2632463216fc64914e90a7691091ec847f14c45c9422f8aa2246a061c2ff06022cfa023c215183d005636480c3002a011c0eb86b7053a18fc31e823f157a12545619377045d08fe00a829d0c7a18fc06181d70d6e011c364823f05be41cc561822f845e3ffa14ec0c3002a075c023862f0d920a7455e90b70942147c6248deb066a2e3c5a78d42866b375c6778fb30a9a0db48c08b79109209345f6429d8d92030c00a823f008e5854371829d066a2e7c5ae8a7b169a0cdc5cc8501169e5bba19ac29d0d92030c00a823f0c5e190c839851f216d0a7636480c3002a08fc023961511ce0cd211fc8d1080609cc5f882ef003642dc2ec88f9095e2a4458489eb034e3cea023c01501861b24365823f03ae1b8c023863f1f662e4c53f8b4f1be108fe339862f2e5e53643a8869f0d361a7485b82ed0eea2c045468665250611ec315802f047d011e06180150d9631d414e8335008e2d3a19ac6c909421adc677822f9fde3eca023c6b70d9609fc31c8cef008e3ecc6e18b1706021e8c1b6813b24921ebc9b19307066a5a14117955a853b030c00a862f0d92636492e87d7216e5c342504015853a0054240919517691a3e8ca8b8a890319ac6d4429d9c0200565708015158612049c2829d170d12065708015138205d6674982b174500566cf868f0b1e00540ba8ae12712212c40587a501860d6467792b7274a04b4977920d0ab626fc6ed8c87090207240c582c0937f19ccc13987726c11a3e4e08dea82eb2b844e086b70dc605d456189bf14de40fc34749bf95861adc37190ad0dc64e2442582971c4e60f45c641758186270400a8deb1b3e19cc9c4884b0ff626fc6e1854d02ea4d846ed4ae1802a)) (q (ReplayFast.packedGroup 6 0xb542f740c9917603240008463242a1a1c33880d325d2044c20786c7123219dc17a816718ba151c2cc9443131a376462142f58cfe1a041ad8b09136a02c446293170282073a065c8bb0002118c90a82230ce21a1c069835b070e11cca929759043219dc33f82d3118a0bd458485ef2eba1664a21898d073e032c16248c588e619c405897971352406c25148bb8d0e59dc366884b104a22ec974876091771a1cb3b86cd10961eec231867101a60d6c1c384732a4a5d647c784cf04c615fc0c59853206e2f5a064c0010d0e118c069835b0d920ca449b88c501920e7cbac93c328f222ea252c35b0d5646bc2f085df155a285c2528057039d12962f085df0d5619c403f8aad0cba1292509c4732e2d26e606986d110961fec4058a9930a6302460b87fd182521a6364886892f319c4a2d865f04f22daa4b0c6710b6a4dd46f648af88e654948c881a31e5e22ba49bc4630ce21a1c069835b126e03ec968493785aa231423997591fd615fa462c6c9118917be33884732a4a17bc5848f8e81f71a1c2ec96770d9a212c069846306b603ec35484732f9e5d240d088bb016e01b2462c38710d3614c4fc438781a61b4442587fb1016614c6b0838712c221a22f7c473033a15fa07dcd4d2cee034c40587fb30a6358443480fb12c217bc9ab48bba352528c08d974f13524c5a434cbd117a62f6c3fe8bce8d0f034c2318687017619d438792d1294640147ca89792282078c16a9317149a178a343c4630d0e5bfc2708b0d0aa242ca40ad2eb211a2ce2343c0d308c61b24387835b27963f2426ac64f1da10e1e96f92eb102a30aa16ac1e9070e0b5416e945a88c7005410780d310d24d4c34384d508c6497c35b8ccc89ab034c97784d48d0f1a1c34a935e89ab19ac92f86b70d761354649486990d2005410788bb1516540245dc01504d2034c435c35b1aaa089c0fe820122825bfc260867310d607543328f7b250a178a435c673109e2b6c1ad96ff2e5e355434f822703fa09dc6c9866515aa2a349844869802a083c368884b0f4a29f4a80484f805e5382422cd9313d51e1e95b96cd12c911be2378a168bd7068c45d814d0f364dba089c6c90226357a230d853179d09a611180148427324c72f8557284631920dbc66d168d069628089a10d660d4c338942324125f3c93f81b703524a2c08388c482eb211494d886881a7034c0ba81a508c2084c134886b0bd6265c10781d70e0b0bfc1b5976a8bd717ac3828b2318563794372858b2c891c163178d75084d17ae3188e051f7a30946f0858b326509a610980d30c7a2c340d2846108e601eca1185eb0e0a2c8c9a182688e0b0bfc3718705315e19dcab7969d10da08743d28a928e0b18c47de8c25305237222f5c46101a618f45869423034a01ec5e38aab194a2e14336821d0dc608e2109c0d302ea2b8a0d2c86b0d76034c31e907302ea11843c381a50bb224dc1098ce31ffe0d8c382990f1bca22f4427858b0f8217ac37747058c7e1c145cd42138bb25d641318fff247e084c3de941925aa25ac6e74937996e351c382836d1a5a5494bac867704c648d20d2c1750f0e21ac069863108c22dbc67a81a5257211cc3de893725aa25ac6e4486b9f46034a3c3d7fb01a5084e95c95250f8219dc10940d382ea118406987871372229c107899710d526e606987870d7605d4366985310aa1f4c23088a7041e265c4c08be2932f0d54139840331b223a404c80b913aa286c91587748f0f32940ba80d330a62aac6299389109621543d287d3178e1e1c09d815d18f51e1e189818d862e0bf41078b1281a705d44cb827f13721aec36688550fa6284c06990a1130233ea069c6bb0d9a212c42487af091232dc6a387bb0f4a42f417f86bb06da602c4239685063a034c0c6935b0f0d284e0ba86bb0d9a21543e9884b0f76229c10784610ce22b4c56080072b8926e64dc9389194926e64dc8c3f229a32924dcc17518a5265e0ba821f0d9a21543e9985317720e345f148ebaade4a6c8ad45e98ba6579a2eac273252511be13d8a1a843f1adc35d890e836f140447592ce82eb5c6c23081b70c7a2c34a118174834b18c47028c9d1bc233d43828b1c82eb11840db863d132e23445868fc9137217640d2817504e6087c257944913d6427c79d9557236505d67ba863f08de3efc8f78a7f02ea2e6a237cce30d9e407c42585e90bd61fec9b48b7926cd06962ec867100f61754239846f043262bcbac82710062069458484db1ab126e63188d2e932f06dc31e8461132e26e4a118b0c937306dc31f89b904d22a0a4dcc1b70c7e1b8c7ba89b925d23efc38e92d5265109a61348df693734604903884b0cda1e945498bc6932f11840db863d14e906de0db8ca5114e086c5da49798cea15a495786a10d3a087a487d85317951f66403948f043a4bfa2eac0b907c626a2278c67711f10cde2328979132d01ee23998b9119e1aa403d421f84e65f1c257944913d506de0db821f0ba905d60ba833716bd087e6179388836f175410f81b708c21f649c488492492321448b8aab191e11942ce84f10cee284438981d51c551f663ec965317811f669c4884b0dc61f622eac1b72712212c3d285d5211a4ca210fc4610ce24e24424924910961eec3d286b708e6087c487850121da5f3c2cc818b25da510c1b08677187a198c1319037187e42345af490f843e) (q (ReplayFast.packedGroup 6 0x16e46b49146843f1a1c586855d235a18f403380fb01a6087c366884b104a3e4c33896330042172ca4d89e90b5200ac2d685af0dd6125c0e59317081227548c547d9961a27dc31e98528ec317645848dac83c302dca3e40c981f61a1c2d785ad00ce4d0c2b480d30812087c366884b0b3207843ec80c90b0e155452a40c980ce087c366884924921b240649227193d1bae338849f22320892343c0670d920c94886440993aa10240cf94168be3631c0e783e32dc9089633884a30cbe3fe405882248b5319c423985a90b56128c05880f309621aa403681a12f9d102603682f5066611ba0bad2f30cbd03ee06986c901f618f431f8b0d08123ecc85b85f102e9102636480d301f618f4586863f216e10242f8cac32d6e1692089c471006103ee033867101a61b24089832701f617c49188a2e8be30be405d942306ba5e4217cc0bb06ba19c448580d92882072c136827107f2046c17c84a32986129a2d1d3a92d9503ee03386c902260c9c07d85a328465c622d1c0fb0226508c9a48b0d1f2604b42ae8557078a54ac4fe40fb822603ec0f0c6ed0d0d03ee2d180670d92044c43486d110960c9c0f0811310d203ea2d1c0670d92044c43483270b4617c4343c66d235a57ec60445f18da2212c0f0ceb9100d044e06992ef02260784366884b0f4a3efc84685a48227034c08986c900ce0c940b585f1017609fc23e864f082e607c7f689591ea517c603386c92eb505d6565946c8227034c0ba92ef0ce2034c97481e10be2044cbbd876108e6086462e84db257905d606992ef0da2212c3d286eb01a61a1c10f85d101f605d2343c6d110961e9437585a331961a1a375c66d10291a1e2d180670d920c9475c901e83c31adc0f0460d9a3a161468f45f18b464e443729853180215346074175a03e4cc4373985317b503ee03380d30ba2087c37686eb01f605d4911903f187117461ab8a130d5222ba2d1d8531ac114a6b9a8888890b11c41ed85df2d59118e52f968a80cf019c069852908c621ac00a406780ce118c31f801526ee2d3c242452984d2118e29480d308c64002294c46300ce18fc31e86c9161a42dc4f98ac3284618fc5d18fb324da212c3fd87a51bae34ac09b950d0bda55ea231c0670c7a29d406980670c7e118cb219441025a3ecc2d2946c88c7034c033863f0c7a2c34b5b85a500ce102631f8fb310062ce216fc71d2c7e568a109c19f02820722056c67108da130c24f406780ce02b4365846301a6019c35980ad06b63e54a208773028a084c1ef852900626464036827103aa26244858ff909924a141ce81ff0c1a4442109c0d300ce118c0569643288205141ad87731f2a1e24a9084bd08e200c413881d513124a1477e98a0834b12646a840ad8d9202b4387806701a61acc23198f7038e0ca49c640ad81a60d6c23180670ee63e5436492ef284613fc3388b0d0426069405683df13aa11bc8c582df06f20dec204927b12c2151a204c6a300da168cbc540ad8ce2508c9778531015a051403682f50812462c4ea8471205910262048d813219084e23180670d66034c1ad821310961eec3d288251092508c586867109fe4bbc7ca86c910ee0f142f885d10ba62314363918b0eba535423984970d0e528c0f197730a85231690a835b0ce2508c9778ce10c8e243c46281cf0392484c3f4818b2ee6197c78d867714d629649538a52918b0d6c3b981451189243e33892a4918b0d6c7bc839b010e036c98b92d28be3034c2f892df25d62b9c54c88bb86da1e1a43bcf9300cd10263239152815b02b40434405881210123b9c14d2da11a1e338835b262e072c969921324ed168e3598145029a01b48ce827b068225d43a0440d8c9e1924206845689c7046cba742dfa76249f2109d3890da21b340f0c6bb0425019e23180670cea034c05d94a303c21a7416f8feb072626220f0c0d308c6019c05d94a301360d6c16f81e11fd62624a24890b05da4f4c6aa822703fe1dca16fc0d308c6019c05d94a301360b7c222c87704c90b7e069846300ce02ec36486872882528c08d809b025a0b7c27185a3073e0bbc1768ab503624c5c0c38cc303c6151c22292472a41168ea2080bb2946046c04d86750b460e1c17782ed032a2ad434f869b27ee4c5a271c48914150b7e05d944104fe06cc16f816b2286193cc0f841709c63d4c4338fec89c705ac33a80bb04fe06cc1c381951c42219c71c4387931203641388f5a85bf0ca488640fb921e2ac48c780c9b0a63032056c10b2615019e064822308c619c434380d30d92019c354869d0bb2129450983910c920d841bc82df22f2263458f94f30b3a2cc2033c4630ce2019c4bb949480cf034c1ad84630d0e03241118671015a032c07d838725d2044c3b0812101ba02c42718083039e019c96284a3021e0bd41ed865b2986275450d820d072a0e4c8478eba8ec359dca3a876081f70d6c06580ed01de0dec0cd80fb12fa5ae455c86ad0e261a0c209990a870f034c1ad84630d0e032445789b885eb1c4ca2d827b006102b606486c90d0e118c33880d306b60ca44348a2f01f647dc324812101624b4c05681cf033e054a090cb0912f103ee9e1837b073d0326000868708c619c4069835b01921aa435192d10bc203ec0658db502820724baf81a102424e52065c1472da103260008463242a1a1c069835b01920e1c06588c52272) (ReplayFast.packedGroup 6 0xa4456e98f71982178c3d18c61249224fcbd78d62852363a4144c221146a04cc0e38d670b2235bc44e8bef12825762034c6e1044228d46bc81c71ace22746ad854f00d22b7409a89fd1ac60a44409894105110a460348add1ab6028c6b7889d052101a66ad81c71ace088451a88991a0e153c2c686e11af2028c44e935500d22504268897522d611cc6b1489992261b861108a35038e359c6a9858f1ade19ac44e8c612d622c4cb4a45e3928e35ba110c5e31c6e341c0e38d6704422b749778d5b0b1a028c6b7889d1aa619ac9aa45e398c238dc6838b7b038e359c6b78d79211a086c3d196c7249216744758d628b9335e40e38d6701460e34bb587cb0d160c049248cc125da16642ce8b2a8443028c6b7889d0442356c71b82919a0e2ba4a29422198c2071c6b38d791c6e341cadf812d11724e642ce8d62838f0a4468381c70642501432586e0838f071c51a96670c9608848c5934903be4b0a110c2911a0e35bc63080a305fe071c56e90bd0f461ebc3628d790d7e0c740ac8bcd1ac6162c38586b11ab613d49a087ff0ce208849fd8cc0852331843858d6f1af22dec10d97232d8d071e358870b052217246b18ed50bc635e4c7b8c610d7e028c48997250b0e356c0e383228bc75f644a045c98756169cb6484930b910a4638580a31ade35e46a9866b18c21afc8288d5b0b265c92051cd7918c20dac683836d19820d4c2f1913b15ba2cb45f78d7918c20dac683836d19820d4c1b08d6f1aa6392c0518291146a04cc7fe95f92a850a466b78d7918c20dac6838b2d17de08741b68cc106a61c341b0889d06420a441d045e39af231841b68cc106d6341c1a983612862178c6b18899034623022f1c6b11af231841b58d070e1a0db466098f70bc613d459845e38d6235e4630836b1a0e1c341b68cc131ee178c598d0511ab5178e3588d6f1af231841b58d070e1a0db466098f71aa60d8444e8b311ace3dac2f14b31a13a41ea596cd7918c20dacc748d069657437c6b14b1b8d7e0c6cba38840885735e418083652d7e04dc2158d5a962705746ad41b585fe08cc0da965c95e71e943fd8af2885705742154ae98ff61e9472a859515d12c46107801495e70c4c34b960295cf213c5484ae3943e34ea56acbd917910d464ea8350959707fc8424ac38e721f7c30085fb0c9108de37984a683df07bc8298249046d2ae62ff8251175d293652681ce956f2cacc42821517bd2ad62a285470a0e4aca558c4512f55271637a86f305e64f044e282b0953357c46024a958132027c2514a938a6649522e1c4331dba170a509d31b0d5662e2490c69512424322112c3570ce211cc50991911e5e1a7c354928104492a3610b8b5295170874a1b4a878292426c0e742898b221bbc3b582891b3a06e2542c6350ba61822541c40f0d8e641229cc5390a664a7219bc84b1092202c924833694fb054480b44d98832136253dcda118d60dac6894a75aede3e4453a967d1ded29d67c88ee294bf3c3c88e4a5d84da0ac2518ca3116c5296607893c893bf419c4ef45bf8b7e0e9a529c2d316ea0aa2516c0171ef90f061e0847a93eb27d4515965314592936b9d97d2945f130c3414a29899e4faa50fcba905ca307a505d75309d1131e26385b4827f04fc85445dba83231542808019253a176a4fed39b25e254b2271c4e32a4116f61e285bc93ef0a1c8d544c5898a2ada4f6c6e30dca377a4e0cb1b0276371a4dcd7791e5526d696b81be931b37d42c68dcc92f3302c09d8a9485bf19b416f4975aa4245ac1e2845f2d4d2586059810e926f34cc2c68d22924b087410d8b38921f494427448c58cda2ce22e0cf890b820a2c8254889843a086c4f6418f831e259243bcef31de121ae7f3906490d31bcc37d83a8902b205413b479b829a1e6c2974815829a647a1e1c671080a11c41e148039bea163c6d347d98aa654323dbc59310091bae010910913d11836336860c8d0f0d6c065460d843a568a2f8cdf5227e35da2edd48324750b7e371821d05bd16a652e860c8b072c24a2d456984e214a22afce870112013425344e58216129a204c26f302d0e1e05a9396870b02e41f1858284ef341450f403f8f6e00fcc5d421f8ce211c41ed849e838b01341f7414187de0afcb6840fb8f4a1eec3c340eb87de5e8a064c0670ce2034c07d80c906ba02ec5c482f901d651040e58d55023601b4073838681d70be48b584730ce2050405d835d0b962b6c11381cb03aa07fc0f1931721825f1a064c68701f6019c06986c905e6032407584e109ca2c3432797130aba4bbc195808d23963d541118409269245e41ab81c504aa0dfc50391c313d903ae06480d301f64bbc2e786f52846087a064c68701f603ac06484e1201d050605b94ae8193019c36480c90c5e157c85b842703ae35d47d940c981f61a1c2e786f50de2172c069867101d61f640f09241019216bc2ec840f0d8e08942f88497212d03ae03380fb01d61384b8986c90c9e0c9488840eb81f61b242e580eb242a1c4c47492410e7e133c34182d30c9e176a075c0d300ce03ec2e585690b9e1bd406585a90b3219c4364832504460e14588812d028236d449282770abe075c0758ffe84ef019c36483250b965cc42d6911101e609dc3244385842611bc4ea8fdb00620e1416c89c089c702ec1ae944109c6072a204c0fb0d6619c406992811f26)))) (q (q (ReplayFast.packedGroup 6 0x4d24594812d1736162c43e41b993e606e45a8446788ce2ecc0338ba888cf119c71b89f2879b0f34034446796a214440b581b902a2119a462cba90cd2019c462958d176521f6b4a8b50900b1b8c5da47e381a62ea2233cb5126922e4c7ee90150f521eac41488012cce18bc5948b9b2a5a154c03493112df22ebc5d498fb170d06e60b5835b03725e5c0e493152ee629d20dcc16b025a06e45c987e3176620141948555100221f4a4f952d08ce2e6a3f1c12d06b6599c1d38b29228218bc2608b9b0b32161c27a95750fc64c44b7c8baf17524a645c347e389ea161c03489fd0aa6062c8eb41b98e1e05ac3598f93308a173c5599413034a0ca43629135232653ea09ac7e3174604d40dc8b9316be22e45a1859d17351f8e1b587e317264d2409695508fc71f8c5cd816b0b0e2e14afd8bb2970b0e24a3541b98b6e04d45c988b90b3216745cd8fb70ef229fc0c589810b221f343b2815d03711f8e2d385272c8229fa09ac36b0d7e14445d182d50a9e50cc2cc859d1736141c2938a7f026a26043e687d10eca207c3f14527a1be43442938b5e900b214c5d98555248508fe5da8b4f0dc60dac11f8baf26224ddc9aa423f8dc60e245a78b87175208fc55c8323100a2e4a55cc5fb05fe0dac35f86e30f6e164c9378807263a2ae43d8831a900b4bbc53f85972de508fe5a78b8717523b5443293770c5e5a544029849025a0f1411f492186ca2482117c2d5045e36ea4b4c36111cf239c4b4491d8ff6202c48e45d586aa175240ac4ff10292e0e3bb93e08e331c645da4b8194c6154c6e144e58fd20234bd584e48fb336ec16a83d10fb12dfea4282b096f71c3461c4a05940a04dc6054b798376034ca524a8d951a2f225b7c1d50a512daeba8962496cb070cbe74b63aef24ff25aec2d326460aaa5a6d1db23aa10a47a44b27b0122c9c10e8b4c911357b45d6821518451ad644486b496b727ac03f4b59819e45e2546ca8d19312d560108cb89237165448d4b5388ba3a22435c3e710d52d1e1aa82b31fd202e41378030968b2c2447c4b3f837636e24fec1cb287e041c4fe4b3daf362932599c7e9149915e62bc879484d70d4c135837906990cde27a833696631c440354b2d809e046c0e0814e923b13d448e4b1386ba02ec589890a931b3cb44c64b2b816a0aba4f8c36b29d51ad64ff821513e1147e28f86b516562ea460f8215114e325a595c51f0d6a249459588a7178d2cae35a98530a3f1ad4111862f084e42dc25083251f662cac33695df019218fc10e87ad170e39fc37785930a3e2e4a595c2f315c63c9c5d446b585e61ad411180cf064a4582061c0c306252a76aef87a50f9a2602370c17d02fe055a310c6fb0de621a431083a28d731ae43704a4bae96440a51ac04902fe054a4fec49d317e4ef205ec01706164c6c05e49c3897e111c92a498da50614fa25ac4b52841262e21a8068926f110c7c948eb94c618c4536478188fa0fa221ec43d00d117be6a691cc8b5313643fa87df2841143e3ef8400860f393c37e42d59eea5a6416a85d125990b56b4c90210a1e402c2f7902105aa1e042d489c306c60c1c10e976a8f034084b4c850f8bde0b542878937328a34ac95c92fd2d01143e81096990bde0b54656850f0f025a04a7488ea8f0333b42c68cda8bdf17bc03389fc8cb31e046b645ef9eea0d6c2f79431131917be33896988a1f2d6c2c68b5885ab5a6496c8f75146a0d6c59584730ba245acbbd89b50986143c34f86f10d3a4824ba482d51495143e239916b06b61744bbd89b5098602ec4d4850f0cea1964bac8f8f04e21b1c2f7830d153917be33a8473096245ac05d80d929b2528c4c585ee8cb31aac35185e10cb22a7448549b5817626a428784730cea54940ea86630d521aac34e86a304da5f3c4da8a9d23412cae51a8b2b2cf2019c8054b2ba5b25a644098a3496270734131958092ef068c139897695bb0d8c49c4a35946a4b62287c1a10a1e5f3a51ad2cd1eea5a6456e8a352d312b761ae81a316c915a6339835d0566505405a8568946b3dd41ae8937196228d42c689651bed28d61ae89651b9d27f66e1858d1bd5270e6488cd0936b45ac4c5857a8ef713d409d877a92ef1e348a74939a88204b495b87a30f4a4d8c3e6893927d125961b280bb12ee1f343d287bb256e55b44b24977a7460b845b280d903164db2473c3592f8e09cc61e88cf11d20d34264928511cd25a61ac867304e630f446784c9128f36049428d26928319d426d81e1210524fe33997c704e61aac7b341338b2204cc4da90bc862b0c54ae387ab0bee230640090c48c4b20b417f95d68a4f062c29343f3826e18941f9489da94a03240dd4899ae9603245f3487592ee2c2216dc2db048e3d9a375d19908651b8636086bd194d1a2e30b82db290115de2bb92568b83170497a45c980325ff2193c6c900ce0c9a006c095001910ae21585c91e2e108478c45c9884a10a489e442ba25e3c4c21d9130852321d43844289994608860338c96819f58ec06741c7a7860e92067cbab042a3082051c1e9138501a60348b0d1aed01a66bc80a3038e359c1108a350dc20a44683806915ba10ac1c68133051233043e596bf00f6492434580cf1ac501a61108a350522341c37080691ade25a421585c91982083c10e8bef0bc7242c13786ea852301a43708d79038e359c05186b10e1a) (q (ReplayFast.packedGroup 6 0x5234431870d10761b14190822300ba0e543f393151562114c225892912275dcc48949299f12088c4949029207640e47d59033206a0f1c4ef4929b01208cc809405da91a1c34111886306a620ec36283210d6261b402e805b06965dcc0e382cb0fce112c489d91d0a8d0b2ea46822306424f3416594d714ea101e35a901080b71ab4355830b06125c742258443080e1f9c510947900b50176a46870d0446218c1a9883b0d8a0c841a6807f2ee6049c35686ab23d25c7402e844b0fce50f43334863848e468cab5807e907f01bca468321025a4d242eb47958a0e1e52417d37107491c2628597388daf3f9c0a884152ec613fc8ab443b887601a2312c42900d10fce5608150862b411c824842d208505c62c9821b0cd60f4c18a406f82e201ba15dc123107d06d6384866682e31c34948948d064205c48a096ff0b5a2ca42d7891320a213ac086810722be5e5c56894a30e1255fc2bb8345299505c6489870d252201a4a46832120a213a41f481b502e228ecb998a4882e34a44274905100d2156415d8dc31b0a5a940b842bb80d215641f497331b3e086c3ff83f2836b296c6f58dbb10c6149c10d83f280df01bc38686c50db6192c489870d0d8a1b6c317948d064236bc64e8a691bf637245a5821b026e18948fa4171a52211f41e7905109d20fa490e406f80de17ec038c70d0d8a192c36d406fa91a0c841c498e912da18bc1118daf00de2f1c6048c1f1406244c038416d85fe1b043d7882f2bce0c7c30484f302b24932037d48d0dae18bc19086b1042a17ec0378c7b142224a45a8406f842a17ec36082332cba06d43d487ab10521dfc4008d6d2d9e097c53182e100de05b40b882c5304247020add0471f1241141d8904280e308cc17f86c10436174c09b952f2af63d1c3be87b110621ea402f807104ba0c7c18d8a6f0c1220a415d815b0972635c4bd82ea973b4c5495682b297373e4c27f852d08862b021edc6770ff10f0e1ed83c297272b6ca334b87a06640ec2169038804b0094bef4b7182762a9a5b6c993074923ae4758a68913b0ca444e90628fcf1f9c7c08255049e40a25b2c0e50e9628a25afc9c903712d4664b8d6d19392b0627f99048f3f30fc67a879f1581278e53089e30f3e283a5a7cb4f16a2439c12b90f096a309341249100969f436486b825121c92ae617f96c706d653b41248b1a953b1bbc9e38a7f8f5a4a5250ed37f19d127ce5e1806717910096015802507ce28b2462c19f11d201b43388a1b1e8219823ebc2ff25f24052027c7d7009e054401f87e88c1b174c30648c18d621c2c9e593990a022d9450e489186ba01aa43ec5d3211a086c31a91628cb318d417282170cb11f8e7779069087641aa3afc5950c6f04ec2d2c21b062e637c46087aa8aa716142ce969a8a9f19ac2c7972c8a4f15642a98dba86c72d5c0dc42e38aa25462114cbb30187030c3f141b9850a030c53f81b917461644114812d176a1b8c462887c850b2ed4114812d0a4e2dc2061cb51176a1b8c0618b4f045204b40dc93772d2908fe06181b926ee08a409683010dce2d3c97340c3845204b40dc8ba3047e2d7c5a8828513e6030c3d6885524da2ecc8b68b7106b608a4096916d22762dc2142c1b9174608a4096823f02922e4c4488bb305aa2d445af86e701861e8c3d293630f9a38dc5b8836315ba48fcb4a838b050a2ce211fc229025a06e45d1823f16e22ed45a8901506d61e8c924915b2f5e166462f423f837219c41ab943117662ed417185a5047e4602171c1b90ce20d5ca188bb304522e8c0a489f325ba08fe42587a5045204b431b4229a69206e45c982d504522ecc2d28b512486212c11f8b8717522d3c1e98b6c847f03245d44229847e38dc114823f0e1a2ed40dc82d517262e8c4f981370a9e20ec9488ba90c5e2ebc2e982e305be2e1c4098b38847f2ed45c98b710ebe08a454e8baf0c8a2dc45da8b51047e2ea46ba944116712a765d48b9316a22ed455c944116e22a7459c4ab996e22e1c5a78ab88ef71b943bd4637a02a2d42187c637202908a61148e3716e22e4c5da830f0ebf29fc09d8527ab7e2d42187cbb5045238dc5b881b917460c3c5cd859d11722d42187ce3716e22d4445c85990a4d08a603489f3172604dc0dc875f174506e609a8b9d03722dc45a88bb314fe2ed41148d19025a0c3a5cecbb503722dc45a886bf06d61c2c09a8a7f1a322e4c9a485cd025a2e725bdc70b16f52d6eb5e8b5a96570d745954a8b8cda2a2a52ec67314b9294e4d78a52870f0d741c3421386ae084a597c593165d17ae1ab85ea8ba304744424225844a17425ccc67f31612e5e3638c36972317648f1482b8aa220aa5c6c673174d2d0ea539244934b05fca5a49918b2a4d02202c5df080920161b5950a8ca317643284003849e000a233c41722f90c3e9a48b92826b0c3c4f981b916e204d45da430f88ce3b545d9880517262ed40dc8b7116a20dac35b86e305fe08a4096818502b226944c8831d0a3a144c28d87b10e4a0c3c37785e7175108a65a882ff202a12243d192490f5e456c114956e900b06e45b88bb525de27cc09ac13516a1119e2338bb4845318bc2cc86770d7e0dac965831d045a05642ff8229175d119e0dc8b7116a20c94bec97c30b325b1c4928ba8837320140dc92ef08cd06e60dc880488cf119c5c9480594fe231440284671726) (ReplayFast.packedGroup 6 0xccc518f3904d600fc169931505520054151822d268e0e8438785ee85772de459f905720c240bc14589f88573391c37e42ad8d8e3982153d5950e690a8e83091b5140909de121824500320ab2116c35906b61c7c01f826b314608b400c802b2672036cc608fb10b8e436a116cf3904d64d1c1cf404f8a620134572403f9e7209ac1cf803f06b60aea01fcf3904d60e7c4348b5d1e7209acc5183a90e1e08b41cf8361054e0ae4033803f29360b6443482a3009e5f4c5268b3d1a1600ac08191b52eca38bc1bd8b991375013ec51804f0092051413b82070406234c7b3404f8fd20b2a01fc04f007e0b2eaca9774857717249a342b98066381c79c826b073e0d840198ca3025a08b415c42a7825a00cc1538bc9185a0ae635f87d6854f00cc033870f13e6308c60a89ff215e4b7201fc03f025d0a8e79c826b0d4e1a843569819073d09ae019832884232b0c06841f383f60d0a0e3c777301e562c296415b93d60d2a09fc2d316ea0aaa092c15102474c545264111936e577a046c6d707e501be89b906e806706e4019870d0d861b6c322806f291a0c840888069024a048cc3d97ab011a4e4c04598db228a037400c8b87268a0c54124905d20b210b482d41238e1a1b0c36d948d06421ac40918da3027e13fc9a4980d2ff104fe092870d0d861b6c3228069291a0c840a8813f00e62e0477a413fa91a0c845314123824a1c3436186db0c8a01a4a4683210d625dcc09f81510246056c40982230b9e17347fa8017057646c43088a630ea601cc2e38ee482b75234190870d0d861b6c092813f0c8a1ac40a8806902b6071c7fa8adb145a0aec43b8611317a1f9a0e3c0692ad2142c0b481630855056e0a8977300d214ec868815b2046149c2a58a4482b7295c6dd8c8b1ba6149c18741238c8a01a41f4812309d2365c3f141238d86398432286b1024614ec7fa85ad0e1221dc56d84eb0c2204343f341238d62172cbf481690a16048c4e1954a827f6044a464125a91a0c84096934929490446019806f0222523419086c30e1a1b6c32286b1024a13fc9a48ac1301e183cbfc41258436523419081510bae04943ff83e91dde636c8194125a91a0c8431780690bae04940a8948d043654bc3ab83210d6213f418b87ab100219c43ec85bf255e5f9a092c12513cd044638686c30db61914317948d06421ac4034807313ce223408885d7024b292467f85950b4904462ec8e6109fe4d248c5980f0b9201c6ba289d50619017610d805b8c6a63f201fc151009200fa019c071291a0c8438686c510762e6c0194035843608545fd4033907e01c4386883b0d8a01bca4683210d62054401a977300664c54558845308960174092805a80bb01c4386883b0066112c229948d06422ac498a80352ee601bc0a8883f027d016e7c48929038e0b2a019d48d064200d4bb9805b00de054441f86c50d62049401982230fce0e549e18eed02d200ac00b81112eee404c1bc81f300ba1f0cb1c875280bb3b84125900c80671ac4a4683210d8a00d441f806f02a2049402d870d000e01741ca803328f24d640508eed2026056c1088c9d06da3812108d2b70f561da41198c7b192e2aac85a821b066240aa0adccf5046630fa019d48d0642054435886c5024a5dcc3cf948d064205447c4870d000e01741ca86b10d8a0494bb9883b0c5e4adc3d4877f02b6086c108805f006603dc8088adb02d203bc0e8928504364adc3d4877f05c2097441482ef04fe625c15c826b193a3814c028b1c84d7086c7c4943b0466329433587710cf2409a02ec3a500ba4dc2108cee504c22b6c170882e82b705448098dfb0466325a01ad48d00b601bc1908151107e1c34038883b0c5e1b1420b815b14ea288c95b83010f5220a416f827f04d63e2452982110886111c1518a61141e08cc7739043006a411a151cf8904363b8c4ac81710cd650ec52342119f1229d448985450a8e278c27985070b3208447738eff13bd0846180895910ce05c41088a4084d7523419081510e1a1ac4153800704d60a8cac643799dd2092c81542df94ea088c203415ba91a01bc1908151107e1c34038883b0d8a4c54558845308963e24489813f0446071c2e39033207640d481c900d20060f1c25a413f9f1209fc529815b027e0b7c1198aaa853719ac64b426b8fce091c121824514a620e400c8d2880bb00ac56d82430fcd016e037883f00e2017402d826b08161c3441d84470896239ca468863064205441ca837b06f20ccc9f787e701e62b6c087805112cd09aea4683530d8a0c84358891304d6239c1ca837b0536100a16fcaf9162a2aa417f817110262baa09fcedb1f6a0ec409f405ba91a218c19081510e1a20ec362822300b60e543f393151562114c2258f890596244c0e342cb8446171c4f2903b206a40cc1e39038838f088c76d8fab11063ed409f83c70d69016ea46870d06a60c840a8986d00b60d2c03f9773038e0b2c1d2405bb0da52343868223064205444318353107618bc36286b10d5a0c2c02d971d069a112cbb981c723d206b42d38a7505aa29ac53082df14010176a46806f0642054441f807100ba239c03780710e1a20ec41f948d0642054402e83530d8a1ac41ca837b06f24fbc201829b0896111c20589eb054e043a14dcadb26e25c742a386ad0a0e1ddc9638749289e089c14d804b08ae1304940888e80bb))) (q (ReplayFast.packedGroup 6 0xa8e06480d300ce15348c08853103e0a9c636863105464e6c63442a3a30221543e9897724b630cc1c094bd274619dc2cc82e103aa0a8a153c54d2b110a8e1ae85691aaa14a2149c0c904122ff42ec826b019219cc1498481265647946c2836b23020cdca5e8d8f0b322832149c2d501921a3c8f2920684d703246cc423d8c7e030a05bc671093e129c05b81128413019c0e3c27f01671b2428f409980ae58943c18a26811b027404f80e301ca50e2038c099013e01cc010934303be4d247c9800709fe1acc04686c70bb2462c0e38070811b3e4c039809909220474909809f0042004c9a1867503be4d2400393dd0c8e15d42e585af31ce15b43c684950736023405983e707521e145c640b3865622648ee409980e619d49a48013023a082404c80b3047a16b42d780f309620864046c6a30256023211ec0731f26126c2e5420980e619d400386b309464a0403986750946004c9a181df26923e4c08e800709fe16e454486750412194444a866504e22d52104d8b90d564aaa039c3252692004c08e84ff1f265f7cb1280872c4e0ee41d08209242e08f40398494847b0eac00380691bce2bbc096823d2fd206b4a0b82fd25cd08f67a285cb0b5e06b4a0b85dd327901ce1bf974b00e5082606998b900d20dfc5f38073a3aa2d348ed842100e647620a6c331044d021e1d9962480e75eec0bc810b31d613aa009c4ff0a5a0654977801306520822009c23d0d660474977814d032a001c27f879b010e14ac33981450ca201cc7ca86c704d65d4400983768413082408e92ef029a065400384ff0f36021c295823d0ce60514328927b092a18cc39a86471ea1082608e92ef029a065400384ff0f36021c295823d028a01cc3658067054e047435986c7231609ac5b5830d04123c2a135c00709fe1acc363918b038e0c32039c32b04d60a4c33d8a070aba3d4c0398a3085270dfc195910284d70cac1d8423d89fe14ac0a28195000e05343cd92ef023a08f4838826b1f2a0b62135c4ff0a564bbc3cd8087028a00a41d9971d0d4e1b1c8fc815b0c8e151c260826a847b001c00e82d907665c74353897d2496505a043c0870206072a0cacf9325de4d2427f86c5320a0ecc0a28007029a1e6c08e86b3027261bc11e82d9157e520c4858b6a829b4bbc27f86b301365dcc9a4814d028a07040ca86c51f2615141d9813900622afc37982ca84ef04342748675121d09ae1cd8068832b4bbc1358329032909ae9a4814501360534036867325de5dcc3598f9331d609ac1398271061a00c413b8b432dc2205a135d2ef2ee64d24c7586cb028a026c0a6806d000e19cc0e0811d09fe4de433287d52ef2273c2a08f41302e16bc1514195a692051404d814d00da1acc003806b0ce60704977977309fe1c440ca93790cca32bc3ea82ed0e5662d4363929d172d0656359800700d61c449a4814501360534036811d1fd609c41cf8277052613a400a8194838f4a742f08b8c829f2bfc1554139800e390c828811d862a3bf47c983e5062a508c1a182b50272019c0e39349025a053c08e811b0d964c6c90b82750575071e0e384ff0a5a05147c983e507ba508c198826b13d1071e15a8343062a268440a8c5d10b2075450c81c682730ad41a18f9307ca0f7418a942309fe19cc09c852d028a09ac328881504e2075433284c9250a071e199885682730ad43658343062a508c27f830f27321d44c4c81c7023a4c6c09c83211bfd0c3e15a86cb1f260f941ee83152846001c27f830f04e62a4450d86ab0d460dec95a977327290c3e7c9834307ca0f74a1184ff07be0c3c0974321ac2a0de479b812f041e0c821bcc8eb14ca48341e3432186424bdc2ad83790eb20a6a1efcb191bba33c4b0997b6878f3cdc9c843a9a7660aca15ac3a9056a0f7c1e342b587520d0c15a83df800e19cc9a48f9307ca0f7418a9423028a1944135881504e2075416f866509924a14bc28b2d26f10ad69a483151f260f940a7811b01a6047498d82b4878f4d2418a8f9307ca053c08d811d0686508c98d8be7078e218409743c79a7a299458c83fd19e10ec61bf8a4a87530d0c1d0c0070d662cc21bcd2bf18d6584c24443439f260c5427f80330d8a4d24c82844306461b7a15dc47f05750c5618a8f92866300bc16f43218dde4e443d695dd1a490b7e33985e105bd0c569a4814307ba13fcc90942304d604ac18a8e2a84d719cc013809d01c626845c8826a862b19cc1ee92ef2846001c359827103aa199413584770bb61b1c4a3430f8ce6089c10082df84e209aa16cc03113aa606a165d483195d0aee40192e68553192c43242a59e8a01a2151c5a713b909de33981130cca027401883e71fce0f7c3c44113813e044a0cac6730e2217c425081950c9e47ca135c6610eb61992063c0c700d108f6018949b029d08b62e18068840f480403441b780b2012c22b404f8ba618d40db403f809e08b401f8f3904d6628c01982d3262a20e4103823d04ee624455880d701ba036c0e793a716f2227415d85c1084d09de13593151e720e7c4349347094e0064152423da62a5eac8a282370751081e29883e12f55013e01f823d040e4d14071804e840f00fc9cc8f3905a609ac00c802f040e4ce406f847b10d2199211ecf3931460b4c98a82a9006609ac00a8277045a00fc1518019004e08f499c808b01b62cf49d382ba8547) (q (ReplayFast.packedGroup 6 0x196c358814122f60124a2c8731328d01260ce801f01aa0024049809701223e947d48f9f0dfe06540244141833a007c32d800906ba024c04881a12f2a06647d28fa9039a3e7c37f812d028106661ae871303aa00240478199039e00c402a82f8834303541df92832a96067606a80090d8a067407781e303ce1cdc5bb82a0833b035400f8009098e1b143588737262e5164094802b0d5e16d4048809701e2133c26585d9033a271a00fc1a1003e066c5bb401f83422ddc0d0801f068a0fdc4c4401f8812068400f827913120b4461e401f833e00240d086b131ee007ca90908300ae46a200fc08f033e250400f849104ee099200fc671011e007c25141a18012024404b81a1012a09cc7ec41a184e6035400497e1033606841fb82648343636461e865715cd067673482411fa10356004835d01aa068c0e540d5832a03520a0c2cb1285035606a800906ba0a540ce81a10cea0d7404780970122025423989a9136a128c7ec82d7153609c44a082b3109e050214ac093012202547cc97951f3e070e0e1895681ab00241ae8093012202544ab80d51f325e540e18f9e81ab255c0048097012202540ce80d51fb245ec7f881c393ae0d9449d40d58e561f1442c8507001219cc0d08195011e03540e182710cba0c34c8341c386ba0ac4a3381ce81ab15ec23c867306ba1ac40e781470a520ea413881d5250a0ac43618abe8093250c4d189951fee20443e0912c801300240498097135a255c4eb899d05821674407887101a9002600489d712ae024c04a897712764dac3e0887321a21664c9a89148013012400481a312ae24ec4eb8093012a4dac3e088730f8a166406ad15b1229002600489ad0126025c04a895713ae24ec4ce80d526d506c6049809526c606c44a689a326d624ba0d8d36325b6024c04b8095058215c419d89428013012400486f3016a067c09ac6513171012602480090e561bcc05a80bb026a5cd429484770ca207fcc8341358e5602ec09a872b030b06c494186b10d8a53bc2a483c101de1cc209ac0bb066202d4047819f17d200c2024c0090de6070405d808f012602540638049129e26cc97b8ce90dc64dac3e086ef05aa049e153852c818f02bc05a80bb12ee066c0cf827308062d1419886511371012604780090e5626c437981c1015e02d405d835d018e01244d886f3005a101423c83b5262e06c409a829508aa1b640c28b9d08ad031e00489b12426049c01685df08f20eec98b81350cb6070c743864b018d070eaa486d91d0e0a9209ad3c11fd1049e04780090e5626c437980b5017601260248fe9024e14a452c847a824f02bc05d82df03aa067423b88752509012605a835d0d6209c414a826d0cba00c4ac39253024e1abc36986c30daa091c8c68a31223d00263588890800b5f6413583a703860bdc09a84e726221c2c2e690750012046c0e080050092114c227928d0db605fc35294ce800b105c1878577005e53040628091012a195432992e11db23f041818fdf048600147e7430f812e02447dc4009811e1c2c2e684e720ea078c4c186fb036603140048097012a073cbcd8d69277a005c00d85770756630c13c904f1e7a46fc3a391ba83870bdc09a9575074e0c3c0e18321062a114cb33432186ae5b240d8430f86ae4c44187979b1ad24ef400d83212d9242e2190c093012e429a18ac18314ea222a187c9c70126024404a8f990e6e38bc32d8f971f52180c2ff8fa1088e3e9a17bc70b12ba04d6b33862f026a55d43c7870b0122025417b847d0b2641444c388dd12c60f3c3cc42f792f61c2c35898f711ca0bdc49d413586ae5f0c2cc8093012a04d446d88d911da235c35f9760826b024c04a8135124623c44a1969f11850bde0498095026b534410a813485c719cc139884485974cd4896426b806627420c8c6c900ce03240d780730412305c1658209035e09ac0c8881d161906462cc80d3032241cc5f58bf28323163c31e8190859708240648bfd035e0aee06480670d9201ca15ac2730ce6233c5098f410cc50a9e28285010a060cc41c38030835f09ac06482d5035e36ecb6982a71a9e4bdc15142a7819206bc6dd826b2da60b543358b0d054718f417141af84d60ad4153826b161a0ad42a682a305aa03240698067041218f40d783d10da21a4c27a95191096215433488250f761f4c2fa820f18de363c5fe897706ba571466542b584d6032415a8d4b18ce155c921884b18ce2bd45be42b5857618f415a42bb84d62c3215ac2d503210a8e13580670546348c06480671a2e0a9eb898372854709ac03386c91a120b540648d11224a36ec681866b0c7a5462135c26b0cd60a8c16a82a7047a4e92153cca51b9e0b5433583d323de1c8a151c2a304d619ac069820900263e4c78a9349078a04b417b8c272b7e2f12151c26b0cd6019c06982090546004c7c98f15078a0bdc5f042a380ce351c0338d2305aa09ac33580671a8634ca135c0670192034c104826b1a3634445ee8c47023a34342a69181109249241518cab24b664d4bd785991a1e283468a863112562da2151c67306ba25dc687859d066e1aac45b426b8192034c104826b00262ffc5dd8293a69204b4adf426b84d603241048293054631c46d295b110961e948468b8a8547019c06980c917fa0a8c6c18c670c6256c41b5884b29e61eec2cc859d1afa25dc86889111989) (ReplayFast.packedGroup 6 0x1bc435986f7294a054415c43738d6242dc7384345819e38f21a1c26d2ef24de219dc9812b4a591a005c59d00150ce6336960c866f13d42ce85bd05d10c861b28786862b0d744b2431185e64582187c8190276322c5cf95b91bd108be1178b0a813b027404f8ff8861b0c243da429d835e0b5414e4209981208246e141cd8aa20732181d6fd18110be6107856885ef24c4374887c85d706e48a49197238d0b7e11981b885af088c5ac42cb81060ca2164cb1f14390b06b788dea854f3d0c152cb171236370a150c2d1166d0a569a48d88851f1b24618428da10e3c32143c36b26a109de1ab846e84d7087406c423f8b16162457892ef147d08ae2308cd4839b155c6dd4005800a4c920e1c005059106f600292608363001411541a1800a1c5a0cec00505d506663a68ce8830353c40c08a6c832b360451784c31ede12c20b8c3d3043619ac0b886950d2e17dcab08b2e827f26bc09f41858c16351a0a0ca191452578a093c93d081e28f43a540d98cda5782047c3170dda1ea4414808e81ab04dc57940cd85060a2c8ac40c5818a0a1c1458e9c818b39dc1418e78818710840344097883601a204ac41900d1024e1d497da81231304879408f8c6a56ca00fc12d1625002e48e8975103643d2002c0050186275c0028141003e212c48a86bb0d9a18fc1b789c70bb2002c43687cd2ade5a0433b909311c5002e49d80950282245491f87bd25aa00149c0801f10961aec36687b12f920944062800b019a023cad895df0f39023e04a80050282245400f884b0d761b349c087b12f920944466401f8122083c0d8808f31b2100c00f800502820e24049812f12ee02d406a8141071225dc19882e106aa09cc0c2867705a24a4c35598b9139e23fc4f88994812705041c48996811f0244107801f03621eec3d28005011e44b449688f1202a04b40ca80c9024e034a048c097012206c43d2800502820e241aa809311f60c4448682fd15b21fc469240938f4a5772048c093000a036404880c9130d03663d2800501a60662048c097036209cc3d28141071200143648091012a02ec11f8a8706563f4a06ac1b11016001434486bb039a004c47f40978f761e94896826a812706c43f6876502820e240498091012e035406c89770342067485a88b08343024c04890b51149036606a87ed0f7606540ce80d881ab070c0d84097812e024c4058ff70f4a5774481401f8a2206c40a083890342007c4cb80d48343025c049880b1fee06c43f687bb02820e24002812f034206740de41b18362239410e89bc83631e44048809503620a3c33689bc83631e940d8426babba23c211fc005032206620e6c093012e240c0e6889a815b19c423680ad0cbd07362c58570838701ec3dd8005019206520dec96f12ee03668968926803f05041c4847300f6007c05d80d906ba45ac52e83f88363577446b41a182820e24002812f133625dc0ca418582820e243398273187a25dc0c24141800a05044ab419d812e02443359372803f1eec3b28093012244b400f4199abba24320cad12d1265035640587bb0126025c0ca912d01a906563dd912d1259050603389bc81ab3fdc497401fa16a227a004c1510d665fe2002c26b12ae001406a88e4800b00141358284800b0854172814113a200140498091012a0a343c9879725aa1da480390b5032a0c5c48388ff025a007c9cc8008832b0bfc048809505ca085438d41398e1604e206ac0d5135a001cbeb89d0830b48ac98040d58282164413580d513a200140478093012e02443c781851346257c80387670ec61da440492d525b606c43e884f309ea15bc1aa89950b321b14b2a8543123e555c09990152bba0e3c449812d041e0b84298816505660ecc02982d8830b024c04b90070ec64b6c160899d01ab24540ca80d513a206644d9870b03090666803876725aa40544b5812d273226520c2c18501aa250c1aa819513a21ac4aba96bb0f1e165c4bf4195800a035445f418581aa001445f8185273204b4165418581aa024c0488995225a1efc3b490b481ab09ac4ab80d50dc605042c890070ed606144bd8d3713790616049809501aa0504803876326c64dac03d893a8283001445a40d58ce62744358800504d6024c04880d51142253c38590cf124644b43df8769216a252c9cc88c1025a25142cb81bc81ab19cc37189d1000a03541aa807b2aea25cc4d3866b115a165c049809701221db437787ef0ed612340de83c507a604b49b78dba81ab274406a84d719d10356049809526d61efc3b480050126024445a90b5131e4e6448a812d0905007e38589ac8013173c298852d1f1649cc2e687770e6d00164e8826b000a255c004801f13662384483836b05fe290c465401f8012255c00f814111be240c06a82ff148623220a0c91513ae0dac049809705824e1cbd740d592060dac4d14049826e56fa00fc01f001208944ab808f01aa0b5402488e481ab068c91e83570a0217ac3cd8c5d0ad901264eb891512f619bcc99401f8012239449d801f13ae255c049809506721eec3e6915d047d007e00f804906d60db4491404991e60d94478401f801223b44a18093012a2d0446a400986ba002404b80910092007c04a8fd92f2a070c7f84049833a007c06a814101e203bc2648383009211b40c241418282007c1bf80910012025400f81c31fa90506362801f01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x15c01b807904461ac40dc82551cfa0b3c194405780f2003c30d8e23037209541ba8e8a806f003c001807f0df21ac437b80371c46193c0628456806f01e401b81b904aa0dd4741403780f2003c2fd800300fe1be437b80f70c2e3b3c6b2806908b2629c1598e8b309e00dc02b80a91d9503de001869d0d361ac4313864f08ae01fc37c86f7018b629c84440a9a7ae12aa03cc00f000601fc37c86f71d5a3aa430d8ea500f2422403f80030bf6003c70b8ead0c363a9430b8eaf1d5202a471880791cf21a7435886f70a3e033c00a847d018a3a8cc27865e818b03fc30087df0fea1362054c07f1d5a3aa407f80791cf200dc21286f90d621bdc05082b30a3e033c00a847d01520b4c06240a98152143c39c407980fe1ac4c5381f304463a8c718827f0421003e03f86f90dee0dcc03f800f1c2e1ac473c82590451003e007825b01cd01de37886b30b9e06ba007c07f0df21bdc0dc825706e6384a001c0790006003c317845b081e01da073c6b10451000e03f8e5b0006003c03c844101ce384472c80371cca1ac40e08f4e81cf384403c8417000601fc073847d0922126c7428ea704a238d2073c0e7309e399a073c6b3130a3844001800f00f2105c03f86f90d621bdc15980f7311204bc0a08e791c62391457e80e712f10506001812f0dee01fc37c82b30d6205040678e288283003c12d8003025e1ac454040f781ee01fc0d981411d0a3a9c71a82570b3e4ea4a0041418df21acc1da9025039d01e619a800e80ef60fc007405784aa23f2022c623230e00bc20a400f828217ec00180570572105c03c8e131d163a0c22680451d02003c03f8e7901fa1ac403b816b065239f203cce1100ae399415c8079089a39c203cc0370282015c15c84170bf601fc22d82bf1d46095407e80790e521f6c99d8d571d22185c2008ec6857f0afc03f8e5a857f0eb401b84170bf6095407e80790e521f6c1ff42b980ae000c3588069057213540018e1100d201fc37c86b10d661bdc21a84291d823a941f4849b04aa11f41598e33051618740b584668573384c74184291d11015e0a080570d62619a02bce231da2103c37c86f10dee01a415f82d100ae094e22e830684a309542d191a481ef01fc07e80f71c610506c358e70808b050470d80451c25000e15c8002835b01fc12982511c2d000e00186b1216e000c0d6840f0c5e116a0e0c5fb216d000e0d68003088e39c2001c1ad0382000c22d437580fe1be437b837383f60b4c01ccca90445000e0d686b10d3e192400181591fc1000e01c800306e63942001c6b1007219242fd822304fe01fc37c86f10dee0dd4722832506520e240b583a500062d7472043758d6200e419486b1007219242fd816b044609fc03f86f90de21ac437b832507120e945ae845d1d32000c75541c1835a105c01c86b11c3a386c71183ad0c9238842fd81c11c1a52241b9c6b302f62e4a0e0cadb044601fc37c86b30dee11741ff8e0b0fc22e4c7ad8885255205ac1d494110382383a0d6d85f00d20cd471182bf03590cd635884a0807300e415c8eb285a31acc220939c8573016403f86f90d661bdc111884f044e0fc424d83a8807301fc3588ea11c3200e41688ebb0c9e192422384170bf63ad475b82b921d2626c007c7290fb6003a15cc07f1d4203f437c86f10dee1a2cc0a8ebf057212e40b98efa85a301fc750825b03710afe21f84351d8906b676184371da1050601c80371d01039e10e984a80ff039c1b9869d0d622e5403f93c3279a05048cf94d705a260ca0a0c14100fe088c1bc80e706e61ac4359869f057e0b3c067826900ce1adc54c81ad2bc63f242cc938b163d0b3e1678e7c857f0dcc358862f09420e0c1ba9696835b1ac4034864f09421544768414180fe088c07386b10d660ca473e80cf0d6a019c54c85551d6d01fe03f80e706e61a7c0a080ef066a578a0a0c07f01ce2e541b986b10d3e2864550985680ff01fc07382ef172a0dcc358864f09423aec19481411432059cc2384ef1d9e17c40d68413057e1bdc2af41ad80d21a7434d83870c5505061b9869b0dee2c0203fc0e705de2e541b9869b0d621bdc033807f002a0ddc0a0864f035a2c0450c4387a77235920d6c6b10c9e01a43599847039a3b420a0c0e706e61be437886b10d3e103c0a08aa10652492c1d1414181ce0bbc03382ed172a1ac43598a9702820ca46858eb68283039c177807f002a2e5450c94bf06e60bb454b806706ee0de435086b30d3e3f840a081652bc60b4c2cc890b29e606b41b094d32a12370c2a682a486ef1ac434f862f09420e0c3b082d31542242c194837680ff039c1bc83730d3a1ac41079897264260cc33b807f07071a74358862f127a128203fc0670d420e04b62836100fe229c61d437981ce0de40338e0086f31ac4703414181ce0dcc34e869b0d3e2a840a042cf8d621a7c745864f1fc205ecc4742bf80d21acc21982bf0305039e073838314b21bdc37c90ef27821ac41b9869d0d3e0b3ca6b83f927fa6294c1983792182578a073c6b1064a3ac41c18a590dee1be487793c10d3a1a8437886b32ef2039cbe394d727fa5d2c5f398a5035e316c1bc4383a7821ac419282231cfa2adc59383f711120dac75843798d62147c13f86b300d2193c2508ebb1d9e38ec711832d0862300c0b58ec517ee1e0430e43738d6219241b943778df2) (q (ReplayFast.packedGroup 6 0x4f1c53f8d36818b1afc1b69935108e1c0c08b831c815319b448040a587a201a203bcde5190a2c1403b8d2d2b7e04b409d93491b6101fe00196ba80ef00cc6f180d31bb501d62f0802b04f60c2418697592b4d015e06980571a750166c1685d91969015e02b81d7091204b406980572692270202bc8b9009626041b586bb0f965aac2cc862f0d9242dcab984a080971aec366828710a900fe139867306aa0d344cb98d9018e04ba01ccbe719de11fc0e38c1f0ce6325c69d80390bf6601a01cc6b71bf6176401c803f0f724fa201fc2630cc219dcaac861317e900e635b94eb189a4e04a7684bb03e20b0a001c03900b2000c37c86f10d621acc37b869f007e012c09280571fc202a202bc003007e00e434d869f15bd012e01f803900061a6c34f8adf000639740bf804b00721a7435880751b5a42da01fc00300ae000c34e804b007201dc225869b0d6201fc37b86490c5a628c37c9315056600fc28f40778072016402580030df21bc435886b30dee01dc09280a5089257d4054d0b704a50296359807700b21ac405290b71d760cb4b7f85ee814b012ca5b803880ef000c02bc17d1cb900e6358985f094200e40018057286a01d602c86f90de21bdc129405780d20164358807500ae617c2508ec5085a3b3a03ac04b00d20164358985f2bea15d476484211d9d0166358861f009601fc001869d0d361be435886f700b2112c32481b90c5a628c74482d3042a086c1558c1e80b31ac476890b7009601fc7558ed100061a7434d862931463a2412b81b88097000c37b86f91cba0164111804b044e1a7c03f83a90e9e1a6c2a180031cba1bdc37c80590446012c11381fd167605fc068807480b3016422e8e6c80b301d402c8e5d00061a6c34f807708964cf4001807f0df21ac435986f7262a0494159834480ef000c37c86b300ee049437b807f0df2029415980590d620d12052c077262a000a03bc07500b23974001807f0d361be437886b10dee1a7c0be817f1c7a39141838257175617b4c318e4880eb000c03f86f90dee01dc866807480ef6174001407580063a1c0018e5d00ea05fc0be80590df2073c03b80a516a6016435880ce814b01fc71e8e4505163e2203bc06900061a6c35886b30d3e3084605897907a23924026939d0a8901d602c8e5d000601fc37c86b10d661bdcc6d87e916660acc0dd80a906890166359867700b2166403b80c52886029403a84fa814b016403b812d014a034600180831cba05f403f86f90de21ac40ab8dc516d9031605280591cba000c03f86f90de21ac446882cb1326598a052c07700b2166433b806908ba02940fb8c88814b01dc22e800300fe1ac47558ed10c9a3a1cc2e85fb0c2e38e474481ef1d3101de72e80030df21bc435886f700ee01a4052817f1c9a1544062864f060d0316359863d1b85029600186f90d661bdcc6d8b3309ca04ba03bc0590b321acc72e867700061be437886f700ee02a472680c5014a0344183944308a6173c23140d183ce000c358862f11a24f6c1658760814b031472e80770152393434f80a51fc24f6a062ce5d00ee02a402c800300fe1be437886b102fa020c05288d113260e940ab40a59cba01dc05480030d361be437886f70d3e2b7c183407780b23974001807f0df21bc43588291074a1b8403ac0030df21acc09140599cba016435980030df2048c001869b0d3e031202cc0030d361a7c02c932d1cba02a402c807500ee029473686b30a3a39ac6dd40a58152000c34d869f014a03160be8542814b393435983271a1501de03b80a508ba3922054c0030d6605fc0a840a580061a6c34f93e680ef3b3473780771bd5016603a86b300061a6c34f8069039a01640528ec3009a4e7429f40a58d6607347668e6f085e36ec1e8822e80b3016400140758de2173202cc10b3219015e00186b3308500e6358864f0d62029201bc42d00d1003e5b88c7680071ac41148057006e003c001803900b2384437b807f0df2088c6548019055e213c56d86b10d6628cc12d824f1d2e3a6c327807502d62e4c72081731d3101d620b8e9b0bf601d474897c10e521f6c300840f1d2501d63598075309e62347498e95017612ac0aa87e5018a390202cc0570dee01fc37c800f0072088c6548019055e213c56d80370bf6000c35886b31d52385c7478ea1146606b4756864f082e02a4751905f309e62347558ea70176016425581550fca3914062c73316e502a62fd807f0d62103c75284ad2f8a3bea02cc07f0d6605ac0b98b931c89015e001807f00ae088c0fe829904fe089c02c805501523aa470b8e311d463914243843112b205cc75540a981ce015c0fe822700aa0164111827f053200dc00780030d6202a412d824f1d2e38b47488e411d36034424384310e7a2b0c4ac87f71d2605ccb6f86151da502a600180570532039c0fe822700b2088c13f8037001e1ac470f8e151c12386c0d680d1090e388c39e8ac30c9e1fdc70e84172dbe185471240578d62003c11480398072015c709824f1ce9015e12a885e807301fc70b8e7904963a3a01bc00f00fe1ac432490b71c463ab474d824f0451003e03f86f90d621bdc0078649216e091c7118ead006e00e474582ab04aa2ce201cc07f0df21bdc0fd8038806f09fc111807f1d5a3a2c1408e9e801f015c01b8223001e384c03cc1b9008f2494023400f801e) (ReplayFast.packedGroup 6 0x1dc1e795ad214617e434a80c501ee010447b922704560e2c18d8613247d031631e90be80ef18f435d86cd10aa212cb17828717fd014ec4a80c50845012e002819101a6012c0a480528097026400280690c7a034c06a8077002619ac9c4884b0192012a03bc069000a18f406a93891096032404c812300ee012e0258125ac5e2eea091c069000a0354064809901a603dc02096b3002618f49c4884b024658bc8a68bb6824718f402540f78c7a0f3c2c4868481ab03dc020800501921b24000832b00d218f406980131f26625406a83c50aba08fc34240f7800a03240c893491f26589c1d54099800a01a431e80d300021b2407b81232f020cac06480992f02035204cc0130131048e03480050002348c1e88551032203dc09180d30c7a03241f489351a365c041bf925b23fd048e35b86bb18ad03de03480050c7a000402080f71a461544247880110a642eca388c5681ef0014034863d01a60004364934902920cac0648077013203568c98c631ce61b1c39a40998aba27d203bc2bb0009014e8618a872c9a426ca4d85231b7a1aa490980531ad207243328ae50b9609ec0944005992e01dc0008057000a004c60f40778002071a024c8a706321c82002c00100d201240028057154e2a8c63b400582d606cc04c8d2312a2313c69f855105fe0084a36884b109204c409e87a50f761fec3d7807717ce32ccb4294bd1aba22cc16381f50b32076c00240778aa20084424924910961fec69f86e300ee2f7c4158d13044a01042c392c9100d001633b80d505d20f2400240d58082064c3f9882b1a2503161b5855128a10266059867306ba02645f381730042212c42a87a50f761f4c798838b041e0b84155826327d230ec1438cf2813305cc010884b10922154924807718ee0a1c6e340778ff625dc4f6804104e619cc27a85872d2624746d08c6b14f643248b94049800201a46c480c50042212c3d280f70092283c7b094511455012635b802110aa1f4c0248d23130231da024c02110961e9443d80d52aee30ec2c98c83044a31aa000c06900ee000404c80670092031664d8a671212371a024c00300ce3624010884b0f4a1fec07b835b0dc61adc0248a4513fe20ac51c91ad203e0b5438793ca80931adc0338d89018a01049878048818b019c010884b0f4a03dc0d988490f5e49243dd8563024616dc0928c7705fe51b4062812d11ee3352092c137035903dea5280f7202a445caaa412380ce008442582d501aa082204cc00100ce1b2403480990aba0a54507812d040e122204cce3f044100868c0967e8003000409185011342055c0a08021281202649cc4123800201a40918b290399048e09186bb00ce055c367884b0f4a370c4b58b168247019c0ab8aa718ee003cb74400180d2019c0008157024a576c35b81cd024601043678853103e4e6a092c15700ce000403b80692282166409281738aa2370a092c00300ce31440d689c1001e049433491cf31e24b7a000c003028205cc38785cf00ee1b247c9984526921264939812d31e200044f08289091208642ba41ad8d9206b20b9c06713da01dc0ab86c900d22c0c27f9349025a05cc2ab81ada8da0a220b9cc8b24d25bba0abd2ef00ee0504364806909421b24144800300ce05449c4884b0f760d6c4538489153204b42a881c9039e062c42381571aa21274b7f415795324e24425880b0ff61b8c14e8b1f25be1ff4112804082a3326c44488a6828301dc13441258dc61b24a3782888247019c6458b0b28ca36ea03bc07700ce03fc03481230282326c0928bac828301a40a080ff00ee048c364828900d2155c6179180828301a407f80770246019c5cf8c8b024b190c848412380ce048c5cf8643045d048e0e6806702462e3c32182a48247019c40c8b1680ef03fc03386c90246005403b83292b2a636c009806907d213a4a3d4077a5de03fc09183e90d9201a425084e90c9e01dc219412380d203fc36481232c860734250864f2285048e07f80670d925654250864f051d03fe001972e81ef405463b407780ee5fbc8a140d18c9e444203bc06700d2155c03b812d02fe05e466e96ff173e322c321848880ef01a49a485510093019c6e14041808200cc06840419a5a04940248ddb1bca32140208077024664cc07b92ef01fe0c0a07bcddb1bca32140248123326603dc0204125809203446ed8de5190a01043858123326603de07b82d4824719b4609404981a23794642804100ee048c0248cd92f85048e6428de53266376c335807706ba321402083891b1e267c56e8cdf04e62ddc06588c481ef4bbc03b4049a5de0b52020cde5008216dc0918c8505263792020cc85008237940688dd50e161c1c60c4041808201246d840419bca010464040498092049410a8b4901a21c2c52a80f71bc90496068870b14aa04dc6f283170e0e321207fc7072bbd012607f80488247010464241178ab201a207fcb8501a103de38395768093379407b8bbf0526012207bcde500ee3214009804081cf290c0dc404185aa0dac07380f71482514c37187a5100e405409895dd008222041b586bf05fe22e415b838d0b4207d43e787b32696001427b88330bce294207bd5bf026e36c2073c36b1b76293c3d3957680932efc600804913f500fe107840314e200fa068c0d11bc60a146ed80c9318a4652068cde300ce376a067c66b0dc6))) (q (ReplayFast.packedGroup 6 0x21443bf800f157a015c4c48b2b0299015e107827304fe0b84176829f04ba098449f839503ba46da007c6c9004242dc01f93a110aa1924339800506ae04fc0dc832504b225c464b4005814e00840dc803f1e6e003c0028057189e325464d81250c72557c425885523e230ec3d287d30319049601081b9007e0dbc64a4005814e19cc01f8005023a049400780210d9242dc2448691154e31dc14d830f049631aa007c03f014e001408e800f00ae00840dc8173049604bc1079803114d05ce01f80a7000a047400780570d9200843398007027e06e412b830f162a2c2c31c82330a9a19248d340939d0e1e14049414f8b3a019a053c021037200fc3648223025e029c0a786390aea325458a8dc100ae3f24187414f8372048410a80a7044604bc010803f0d92192428f8b170002370c1528e8d1f923d0c11c4121807e307a053c223025e508c000403985ca314a010c0210072034a010c03f000a00e4364802109c25bfc28f4021807e0014a1182c1014e19c401c86c7007e001420789190cee008442492491c0200fc0fb8d5d0b325424a5c8465008102ce33881e1043e09da053c0390d92147c09080b3014d04862ec809d01ba03b413c8582816700fc0028671035e0d4c2ec88af08e65494bac8a0d0f8e1b1c0b940a7814e071c01f80050ce206bc1a994230bb2027424280b31a161a1c78f82770242136c1cc80b11cad02ce01f80052846010433880211096214c3fd880b103e38046f583371b85029e01f8005284627b433881af06a600e42ec86c918a201d49a2893d0c5e0a9c1b3407b86aa0bbc50c89eb034e0d3201cc03911f21a0413985d9317212bc1aa926b0ce600fc00286c7081e01ec0c98f2d06160c240a780a728fe02cc0db82268167005402440a7881e1b1c7e68fe1014e5c740b393d11b0d01ee2ec803931720d54935803f000a11c403d8385049627543f8407b807209cc93586c900f6055c05d89890e220e64222407b807201ec02085d9007e001408e88f90cee0d5403a80b3127a18bcaed94430b3a37aa01cc03f000a103c3638039047a092ca1185d91c0237ac12a8dc3249e153416983db1ab90956677836d192d08f601c823d002a00fc00285d90d921b1c283840f0132014c059876f306618bc33b82550b32510c70042558bb21b1c2838053081e2b2c2a4423d8072005401f800506b219cc2ec86c900820cc405986c7081e24f4c19862f0cee19fc11e924f28860d842cc859d218e1c3c4c697ad0cc908f601f80050072176419880b3127a18bc00a820f04a902ce2ec82d3268a1a043fc4039807e2f9c11e8677016600e41c0423d8d8e17643fc82d3007e0014207862c8327014c25798b9077e0d54c5c82730325034e36482690a3d03269c4884b0f761e94b62801f162102ce01f8e0080cf52e402040498ce60aac5b182b0807f00fc15d80b2807f019c131803f0166019c064971b18de36a468b86cd06d621543e9804929ba332a01fc0d3016619cc046866b0522094402086e50b120a3c11e938f007d0a46147829100ce489c13180671a4600fc425884910aa21343dd92490fa6221c1c5804105c2373c06980b30ce61adc490951b05e2166417c429199ae0a3e33583d30b2608f43424125824a0b52145d7a70cf90a267e68040850f15ec02040b380ce02ca142c7790081098e31f828484bf496c775425b8cd6159212ccc951a720a1c6fe4257971e576c35b8dc106de18e44958849114e33543d78a9912d24b8a12ac8a71935094e37185850b3a2d8442d868925b620f209ac19f04e604d4c5c866316561764be84251834609cc4bb8f3b20e215844f5424b8cea049211fc4d7008108be60f84b317ad08ae78085671ec508a651b845700d106860d087dc833b1afc10d8635046629bc971825f04ba0af433c837101fa067200fd37f256e083c00f40038006137a0a7c003029d08960018b828443000c448421980062a4a108c003092508260018538834b000c0d2406b800601aa103c003172d07d6001874083e7000c1f541f1800618620f7c00320d9076e001839083af000c6a841cd80061d720e3c00331ed070600199268377000c1c941af800663c20d6c003155d064e00195168323000cbfb417380060cfa0abc00322950506001895a827b000c4aa413780061d52098c0032989049600192ae8247000c98940f780061faa06ac0032905031600183bc8133000c94e407780061bf2029c0030d5d012e3658070807f4e2444b86cc8003012c04c8069000a18f4000803f025a0314064805300ee2ef2062c04b000200140348099007e04b431e80c52712212c41287a5202a032431e80d518ce0c4c34a90a2818b0014064804b01320004034805301aa31fa029c0690c7a122201fc00301a618f402988912882634c8d4818b016a03dc35d86cd10961eec3fd88bd007e1544062848f008256244bb8cce807f1aec069835d293618f499f812319b600fca804123a67e18f435d86cd10924924402956f0246166433b8b6e82473324c9940f781a60d74a4d86730c7a4cac06a8c7f2a024e24107884b018e1e943dd832118690356069932b06ba18f42a883d105461b442c98c731df2212c4bb87a50f760c8461940538c7a014c5de80c900ef154431e90311b360494aa6405381a618f435d86cd0192212c4248855104a1eec3d787d300a6) (q (ReplayFast.packedGroup 6 0xb608f8b9904b203bc0568053005a05147d680c1081603aa056c06d006207d41db80ac81af2e6435686a70d56092c0ba853e816f037c05a835708da3e7200ec0b506ae001404681cb287e00744d880b70162040c3e483bb076a08a2060d11321d2180c88340b786ae0c34a4380c102b60c2c05b401d86ae02d4046943f0396001400e830701b60dec0f380c1094a09dc15c8f8e803b0d5c04681c9287e0c3400e811f014650e41a08357287e0724186808d01ae04640f785fd1f1d035e0fa806d0d8e3e3a00ec357011a072c0e4943f003a041406d830d06960e7c355830b0952081c7c7401d816a023405180f30182056c4f586ab061627547c782af03d6054a002c005013e035c07080e301ca007418081d7144900161ab807701460014174830105f2133c99740a386ae09e41a7834d0d563eba002c13506ae0c340e581c9287e285c4ea8031069e001408c8213014607a41348103316e41e209ac2c105ae0be2063c51f016b094c07f80b50336067c06382fb0ce600741fb93270595031e12980ff00e25f1c12980b50346062c07f80c7101a21bc3398135187a117c33b8ff701f6348cab78172818f4b5412982fd016a03fcadb8673003a031cc6c40b586ae02d4139834c816b094c1718b7704a603fc1ab81cb015e48ac05a84eb0b9502d61298357287e079405a80ff003a505c2b686a7243507961b680ed01de07945bb82d90f92284a16cc35704a650fc07f801d005e00b4103868312cd02d6284825301fe00741ab81cb016a494c16c436d86ae072c12980ff003a02d41b6800500820b0416c436d84a60b8e07f878c84a7094c0d1835704e6284c110834d013e0ba4171871084a704fc371835704a60db4139931b069a1aac1b09093029a08f433b855286db2ddc129c25302990a8e278825884a7161409f818b0dc60a8c11e8253187a19dc1b64253854608f409f818b06c2094a005c585061e002a1b6d2a710b50d9e163804085972cac4b342a384e619cc05d81c713121c440dd82a2858f0b1c1658a248603068c1804353a84619d4a5885e306ba0d4c3b9822686a70704386867501760d74184826f0752605c94783f6854324e40d9428184860a7ca98424b81de037c07284c480bb017412590b704b20004048821f05010176000823d03720964048805c8503174cb95802082a30544097829d2a55078e064831282bb174c140860c81230574048803304a902468a0812d002f0d6c0e481e32f2e1c3c39796ff020e02441508353074a51e40eb8f77093a005c00d857705860c0c5ad86ab0ccd0d4ebcb96ff020e1c3c397835b0392078c07f8f9513d60d4c27093bd002e62721a9d7972dfe041c387872f09d612740eb43459f0e10e4782426184c205421a1c21b00010cfe64e81b90c6a325a196cc9d065a06e219bc4bd0f9109f6178827d05f20a1c01597e2866b105c1fd4069883e01a2198c43100d10cb631d8068864f19040344321885e01a218ec43700d10c6621f8068861f152c03443078ac616d2181c563262d01062be8040860315fc02042f98b02010217ac46b00810bc6239804085d311dc02041a7834e010216bc47900810b4623a8040859f16ac02042cb8b620102163c5b300810b0e2d38040835306a402041a383460102160c50d008108662838040818b031410c415b86a6056a15fc6fb13f90af63398342851f1b04971402980520a3a15dd26b16890116266804485731b1cc67409181360242157c50325c9081e3a5820685570d543f842a78bbe0f0a152c09d05e90a8ec36844485071b9cc92414f8b32053a03dc3590ce609cc20184af157a01ec59a923a85031bb4b95404b8d8e13fc33885d900960732066c283019a3f5c1408fe2819b03344fb429f853e06342cb8192853f0a7c020858b03190a7e9a1814d0b22063214ec3cf00d10a6e22a841d00d10a666748b1f11450a56375806885271b043bd40c986020bfc0644283a2b23f1c14191648517186c5ab411bab9a29da05ec35500ea027c05c849700620a2c08d80bc8523134c034428f805e21aa000c0011bfd09d600082d6830300040c04269800229b2131c001151909860008ad484b300047014257800258ea12ac00127e9094600085f084870004852423d8002485a10fc001237107de000827483c30004ba541dd8002274a0dbc001139906ce0008d44832700046d3418d80022c820b9c00118f905460008c2c829b00046fa413f8002381a097c0011b5504960008cfc8243000465340fb80023742069c00119f103260008c40814f000459240578002373201fc001194500860008c28802b10442349742800b5cd4020400180ae00540008005004200fc36490b71c0203246774057807e0004002801506ba008436490b71c0233bc69d93a106ca03ec4254015804200fc00a8ce702a10056010803f1bf6005409081b906de35cc4254015800200840dc803f18762c9c64a86392d89003e1198ca48003000400280210d92003c32480a700ae0bcca4993cd250a088c0028357037200541b481c728461c4c1ce8399155a3c8c13b80cb1499015e0108005014e1b24324800f000206e402b822301a619c40e3808d231a272419483970102084c13b80b3094a0bd439f8a2e814f0b4c121956b302d015e364851f001f09cc3398005036600840dc86c9216e192404682512742) (ReplayFast.packedGroup 6 0x94433a809d04d2063401f814d027e01e485e811701421eac251881f31f20bc204ec0090092012c12884d1004a19d454a80071f2602749a440258052012c26896ff013e3e4c1e28024813f0024010800109fe028c1e2852f025a027a051c021022200fa04fc00904d2012402580012c5e54ac3ab8037066205da014c00900020124b5a809f25de01cc10f8025269204b401486e30dca0544161806680530a7c00086ef25461eb480a8262804b002410f92ef0096134402484ff04a23e4c014867126920534c078025152a04ac5aa80c7014d01ce0048072813f002404f807380e6001c0388711137d027e00480010656095c86d409d819a0f9a025c09d009213fc04f80c100963e4cc0780250922126406b84dd011a19441f386651f1e1b1c06a404b8096002419580a303c20dfc88140a38096002419580c1001201249a481df22221714051404b813e030404e80d11f26124424c80090096035e7c99349009252c41f380d7000e033206bc04929620f9c004814d1f260f149a484ff043e04ac332827b014d012e02e81af00950346024800906520342060c09f013a0024024801325de035cb8f8f93034a126c93a816306b609a400281cf282641e456b81db0182297a06bc0090026147a04fc09d009213a406b800900e63e4c1e29349025a0124631809f000203849778005055a078c037825881c30a7c4cc8ae102a1035e04e800901ae4bbc14f870f0b9a0b0c3728f93078a4d24096809f0012563c00040d7809200242748c63055a0172066c675216209c409582b1092e1992063c67113aa0a941b488d305b5029e14f800103ee09f4377880725461f04436826301825ebc053818f02490276004809d068606e204ec04900120272060c001043a0982051d18b0c8d027e004823c810f434c91c8567245d01e601f814d02660632024c009009201e402e811d0a3d01e60249349025a0474a1180091e2a0a243728079050101269a484ff00922a0c0a1814b081e021c31788d10ede06b2043c4ff00921b1c9a48a830296050cc8b811d001201e404f800100923c54004811d269213fc541814302960a7cc8b86c72846090c7c98087078a0f7409b81f725450126004811d2846090c12c80010c9242dc2e98009000201e411180d70be63a349778829053e1db2004c0092691010e55b8b1f111223bc59340098d8a010c56080c1006613fcc078323011621940c8864b0c1e186c004801305e60d8a021c0430272010c0038143029613fc86180c10d8a00cc0518b89009255a4c85917f02ce52643798191013e3e4c063939f13de484c5bf40c78e96001c36284ff0f16089409b80292475012627f86c50066010c0518b8908262aec0a1814b0e96001c0c880d50091028e0a584ff2186030436280a300525e848bf82a8818b3dcc2b38f7e8147030436297f50551010e02181b8813f03c407b8b6481373f2c76b86250199021e04d809f0145010e11184ff0d8a00cc021870b13563b547c997dd0b9a05ec2d6854505e6252478440438446050c27f90c3018204b43628033010e031402180c702fe03844e480f702465fd40718b5481c3030427f86c5025a021c01990c3018a010c063817b0a8a088c0bf864b0c363c22063c223006621948b0862f15c62b247c940c5956e2c7c44485c730120cec45c818b0b321674142408780660bca021c22302960304362803309fe010c0bc817f011215144329715046a231c5e340438446050c06086c509fe0384063808701ee048c0718b550085021e06086c509fe27245ab817b0db2150c2a284cb018a3e4c26584ff218603040198087092212640b18077273e0cf41af40e184463c240a584ff21860304362813d01ee048c0718abb0572104c8bf917101862a7a063c4ff01821b148ba8f292306459c0bd8319049e15148c298a922a1030636280c109fe031c944883b02f624dc2a240c79f260474362822300660bcc27f80c7322a219409e845106c5031e08e86c50182088c01982f309fe1b640bd817f1fc204f45af40c18d8a00cc5608f93088661ca056d5650331028e070939e813b193c8c240598dc604fa00ec03f253e06e200bc02b005e17840514005818e0d5c0608005034604d418694a3287e42aa002c0b5002e039436385d901824bbc1ab809d05a6001400e8f1f00b21bcc1738019004e00bc09183f1015a36b433387c90ae60cdc06f840d2af2627c31040ad9612020c4e5405985a61b1c2ec80590cca1a0433f8f2d01ed001600b82d30dca176400a80010cda19c47fc800500ae117c0c580ac813b02d400b80e50bb2030497782d5044600541b480eb0ce21a1c04e8005142a07bc1a388e881d71764000801d127a18bc372826a803b0944250801c81cb005c05a825901824bbc16a80790446000400a90b70c923a3430640d7865209d2060c0b5065202de111807921b5005e05a80b70de619c4063805d174a17647ca835722822acc00b814702f62b3415c81cb142a15dc13b827b036902de0eb80c6815b161c93240a3806209ec3ea866509921f22016d5310a3a2a7200ec64f09d201e41119184802b02d40104005816a028c1ab830d000a1b94046801d01be02dc0e4943f1f3a2e6412c824101ae0d2c0ed811f005a05241098a1505aa01b415380150aea0f14000821f309100b65cc93b1005a1a8c12581750a8d)))) (q (q (ReplayFast.packedGroup 6 0x7cc1148533040a008410c419383260c3c09f41a5801261e2073c0e7034a48748fe813f061e05320d2c0e70072482c4c58f5c807304fc0528146806700cc01c401b8066006a021c0330085068e0198ac480b300cc02c400186a600020cfc03304bd06160198184833700cc15a4197a52200020cac0331189064e5bd8000832300ccc56418f80660fda0c6c0331389062e0198ae2830300cc9fe417f806629620bcc033146105de01993c082eb00cc24541738066265a0b3c0330555056e01990ee82a700cc276415180664b220a6c0331871052e0199292829300cc92d403b806600ea0a3c03317cd05160198bb8828700cc55b413f8066489a09ec0332fa104e6bec8000826f26ac000413580665c52099d311000104be01994168257552c0004125af860002090d4990001047e9438000823b1b6c000411b8db2000208cc70b0001045e36a800082271b1400041118d860002082c033159d03fe0198d2281f700cc4a940f780662d9a079c0331a2d03c60198a7281d700cc56940e780660dfa072c0331a75038e019837c81c300cc6a040d78c8a0002069c03318a5034601982f2819f00cc19140cd8dba0002064c03317c5031e0198d32818b00cc6a340c1806632da05fc00902a902f641d800081730134c3c853c816b0ecc055c0090389029e1d9800907dd017602e8af68147017457d409facce000204ec3a700010096338802481271bec7b3409190ca0002046c0091811021e049822280ff002443c407d85a6010203dc02f00f32754137871480e700cc38c831080d700cc11188890e320bcc73d405d80ba0b542c5806880bb370c02e8dbb000201a437296670c5e09ac000870b00ce3022034c23f0001019e003806a80bb373c0198d2318f622e4c9985990b3a019c99f40578bae29f2028c0a50b49012e76a8000807f3ed476d80691dfd00ce019800080630a4460b4029acd613a2001c21100060cda010c021005200c401f831d018a3c0a01fd2190ace432a018c43d064208aa014c029087a0c847b440299efe0c7490f4021868a24141988086803f1afc17f836b0e0a093415b401d803a007c7ac898b2409007e04b80691ebd00768ff8f570c4a47ea00dc795282d005614e858f019d00167a991e100d247aa000c009027e1b8c02b801b05aa01cc0a6885b25b6000401480052a66522c22f818b142500160008029007e006c16a80730dc61bbc3d6800503ba00c410782552af5000606980570002063437380732959000606986e700360b5400a80730dde1eb43e0801f0036000406982d500e6095c451401b802a000400d870f0122015c02580d322820b0c5f2895d0149005600e801b06b209fc02b81930b2601cc09f86e30dde1f043d68021002a034c45d803e804301cc028401d80ae064c2c98073027e1b8c00e80208037017403c829f00e60954ab2801a80bb01e412a829f00e6559402e4079800a015c0f080c900f206cc073802080f307840698073007e0a840c985932aca04b4840828280e708f409f803f0d7e06e410f8057036e0004336908d0f521e8c3bf883524921ebc03984f500ce166455c99350e02067415180d280e706e401f8001211a1eac40087a305fe1afc10f80570dda1ba434c85e50a4a04b4a2082548037006c069407180120b5202ec02901a501260dc8215045d010665481fb1fd100c600d803101b603bc0d3815b0d5a012416780408093006c01881a701de036c0ad86ad01da0d9a018c01b00620bb420140318062006c1aa80488063006c01886ab00e2017403d40718806006c01886ad05de286416882c7050d017603f867506161ab41aa89d5168e02e450c82b105ea0d1c17c4051853e00fc12a96948063006c1aa867304e65f1c0dd9414803709cc339808d016a006c915971500ba00c435c825905561764c17868105761ab41858309032e22a4332807d158e081c1dd80b90f920102018c05d00365c5405a805904e619cc046800106aa01c42018d2700a201d447489d500624c6c15581a904b2174c0c6803f0526015a038c05d003648ac1b080b500b209cc000829f0eea4d6435589970ff208f433b818d188a03ec09083d9025d017600d9715285e099200dc0b500b209cc1aa88cf187a1c541a686570036636413282bd0ba221fc192818103125dca00dc2730e2a0c241858c3d119e13241aa834d0ce6023402e8071034e006c05c8112803702fc00d87c880e309cc38a830b187a233c2648355069a19cc15d97f1250a0bc4693405d84e61c541858355069a01e4467405984e619cc046835500ba1aac185866500e20d34039805900f3036c05597f105ae2752039c3090d5a6364b07822680e309cc02e86ab0ff212bc33986652e2a0ccc15d80592782099202cc67300b2046a02ec2730ce60d542ea97c7141203741fb82dd1a4e0994331805988e202f2025c0ff00510126387806a8053001401f800904aa0a7c10f80592d290096178849e80270bfc35f82b68013002402484a1001201741948009009600a4024805d04d2004c0129349029a49c408b918b0e690176014807309fe14b40128049109e406400480290c9e001c55d820103fe07f4acf805d045a589433a8661032a0a5202ec0930de62692025c029004a002427f934900e2017436381908053088c012c02900961344b7f8009004a004c02584d10092) (q (ReplayFast.packedGroup 6 0x420a01fc0093112062201cc17f007100ee025817522160344004987b00ae009c27183e8805706e401590e90466034c01f802b001e1af402482e10122003c197836527464f4c8ed87cb00761c9a024c1b9005643a41198043027a03440c78c3d187d00fe0dc802b21d208cc0258c8e807716642ce85bb0432442c223812a805706e40218dfb00860b8400780e104364ccc64e400f837200ac01d804302ee05fc0688121000e1bcc01f90e9001e381201fd2c1233500ee0dc80610012373c700821b014a45dc03f91e08057012408f80d70222033408c80090dea1bcc0dc8e010056373c01d80a5007e4782024ce050372014c12381210dea1bcc020804880c30024025802a80a7003c874404984462224039404381ae047a010c11f004e008403f828a807f5da4c538a9e80774724743808722ee0acc492818a807304243c28e87031900bebb493ed04cd00ae6fb830f1b9d00a6178819a804f009c01b843b1e95009e8f083311ea5008e1e682911b75007600e8f4d1316477a00ec0970c4a3d2a00dc0370876030c7a5940b1e99005e044822880230024001810b005e005c008913d225e025c0e291268023000c011810b002e00440178019004e275404e80df082a07c410c813500f2088c02190e0802f037406d8003020600440048039003600a406e80db0006040c0858011001200e40178019004e275404e802301be10540f88219016a04d403c803b0446005c3ca8043154a3eac00e401b805e006401389d5005605a4089817d019a1bd48d4801b01aa052a01cc02b0032055409a803a805300e4001810b007e04d4014403f800600bc05540398056000c0088019001204240f683610076055401f80370186448c83e901d02de02e401c403f8012000c0179131012a0714894403b805e009c00c8276807300dc061912321f641f4875816110f2092486e40118022036c06e80e30012000c085802f038a00e488a911b006e447201cc13f007244a418785cf029900a60149205241602548ff40298052480c04b91fc805300dc06191fa8023008c004800302060424085802f0de61bd408c811b07520b5488581c5046e04540cc86e70dde1eb41648291037203cc5fe80110672367a011c0910006037c0178019011605f40118415017a046408b8ab48047008c04880030032022c09a802b001228d408581030212037c06d802f004e04443a58137023a1bcc37a91a9075206ac0148061007622ac01f911f207a07341048141060e0bc4c3c8f9b003a1e848fe403f99d229e454791e7020900ee8d4803b0326220a014c1c50535008e0488003003200ac0048a350206036c017802713aa008c088874b023a014c37a91a9016204ba011c13501ba008a00ecb0f05222bb2001c01d0006192a011c02f0032009c4ea802b00da09ec0498348804310ec0618f4c803b000c01781a50459005e0178019004e275406e827b029500460cf814918e1000e00b8671026a005c37d802f004e006400189d504f60d22001c02f00320fb408880170de6033406f8003045213a42e6801102520afc01580190a6a02fc0c84011805e00641f680030452043409a801d0222048c04c8f0902f1000e00b86fb0de60044013802b00321d2c088802f0e76008427485cd02820b0c0018666804300bc004801100320fb409a8111002e1bcc06686690c5e009c01583d705aa008c0d680e705fa02b40cc8021025a228c373853b00520cc401b80391ebd00a689580491b765994c148b0e8047002416a853701ce008604d8190802f00440158017005214dc30d800930f2008c01080d1008a043c01f930b019e622c0c1403f8022005c01780df00521cec013802b00321d2c796865e804300a400480170a66008c2e58011026a61e430d853701ba009c00c807b000e039c01f8181094e008403b409b825a02b203bd079030e452201fc96100ee046c83c818705d5008e0868107007e004400b802f005214dc30d810d008a046c299873b026a086400486ad09e6009c01580190e9617ec07a80db01ba07b41118191041a04b40aa8131024a0c0c10584e905aa074c22f8023013649a414c409b8446053c2cd88890361008e16a856b0046203498f92de808b088c1b14029834a08a40868107005200fe00383a8805308a4083810d002e004406e8135003a00a40bc8147028a085c01f82230e5a0b1431280971e4900fe1698f11013500a609a86ad004e00ac00c874b01be036c06e802f044600fcab382d302960d44c0b86f50af21ddc2e68028807f185c1b44017805e0064013802b0e96044409a805313aa026406a8123001261e400b8229003a043408381790e8a1cb416281450c4a3b5a010c11b00ed005e017811101aa004439d982c8023044408e86f30dea004409180d5013203740d180d116bd0046088811d0de6005c05886ad0232009c01580190e96037c06d8219060e00fc10181fd0c5635ac05380110cb6008201fc11100121ab400b811f004e00ac00c874b007e18ac1068537110a064201fc0db0222047408c80090d5a1bd43798017016204bc08f802b30f200fc022982c8043282c010403f826a036c55a8229003a05a4083803b02f600fa058c0db0f29005e0888027005600643a580b10432036c01583030222047437a86f3004e006413d8195002d02c6356811d0dea07240e581070162) (ReplayFast.packedGroup 6 0x400180668027035c00040118012028a003c02100d100162c380688003002400981b90072000407f800f18f500060008033002606e401c800f013e031a000c0110b1a004c002820f007200040118c6e8003007c003858d007200140099019041e1b8c00088a3047230fc01b8aaa8023007c00980bd0022163401c827f03721b8c35f800f01f642343d487a30f5a1dfc41a92490f5e34dc0ce80f301c217640a793652e41007e11180048027325c0728005041e1c1401c40058012007c009800511a200e437181b9064e009c0cb813305aa00ec008802d01a603240a8929e805b06e401c86e30672003c5e34027837218d401c833f001e038200fc1b9000a00e464b801f01c9004e01380e50012009c00280390dc606e400980d3211a0c9c31a87ad25aa038409982d51a6e1c74079817302a1009e01e803906ca0dac016866d004d00b6004800500720dac01e833f0372086c088813718f60b54371802d21c500f601c836b192d00ee00d8127081e020422d95a913920f8c0a94005817a1bcc0dc8039000a439410d8c9706d60392002c1b9017a1bd48729121043600148808b4f00fa062a01cc03900d61b9c374868d194a06e47008cfb0436423443e87a91c0a20a40b385f30ede103c19340398012373c004809f05aa329417f81b9018a38044ec908d043602a43d587a5277630ac3b487cd090200e401d8b2306ba2b7401b8cfa8077002416a950f02760e340df82e1002602841324039818a329417f817300265daa01bc01b109e19d4a2080bb01963d6c13b8005075100d60048dce8027004c42e973c8067027c647402f864e0142015c0f30cd60392012c1132696456c0ac9382802f005c0634013830a034a007c21b0e09002e0058c9701a606e400986770436007461f800f178e0344111803310421962007c1d50ce60d54139800f1879007610d80f9189a4cac000801c802717ec009864b0016004c31786e30372111c2218c97043600945e3800901a2088c019804f02ba31ec28d9168804b1b8c0048c7b0f6e31bc01280010b0e5782014c00918f5004e0dc80290c6a004a014c00b192d004e04f80090372002c37182d5009e323c5e3854f2e5a0004637400f800a32a2005c6bd0dc60bfc01485d3001608ec007836b00264d2c0ac88b9071a16643e6884309e6150a007c029001e0bdc0dc400f801e13cc005823b0c5e00ac01485d305fe1af4371867709ea00ec1fa86030a7e15140b682c302b2208c3d1831f0e4a21cc01b802f006900de31798fb05fe00dc2e9803d0bea00e42899014807718bc2e982ff0d7a0b7c30488370e4a00bc18d40399ca623d4096814301ee510407840378dda145c28a806f0625002e16f800a806b002407f83d301e6031c0a7884080636344aee400b801600ac01482ff0d7a1b8c33b800901fe027c01780c706362c6c0a787b1052e03ca017c361019230f40c2402b80520bfc37195df0cda08743d487a325aa20a43d785e9151650ec27983c50bfe4b2c38e85150a5603fa014c1b90466002c07240138f661f3c1c6400b86d6004a001c11b0005000606981b904360004bcf8c3e8003000455580d30cd21b8c02c835504e601d463d8ca915d20b84b2c400181a6245c09c80bb191e0c5461f80290002099463d8177000a002c61e8a9b0165009e5838bc702e630fa011c66b07a61b8c54e402189ea162c08c8021192e3804383896a804302944c881b90c6e18bc1968111026d007600e80470e0a2f1a00ec2e50371006e06780028033088408a4017852203ca008c6f50de60b4c02082cd2642068a007c00901fd00160bb818e8007048437986f50006001416980b7008205fc96098a4800b036c07680030122012c0048245268a035c30d801930f2058c00b4003800605dc0dc90e9051a000c07780ed03720014021868321d2018c0bb81d10122114c22584512216492c88190f9220a441c889810128421f7c0e14005800605dc07780db02421bcc0258163005e442c0028e8730fe008c9f68744800b008400d4003800a000c004804b02421bd400e8081010606e4874809108a6442c228844b008600ac31782d50226003c01380a30022364423e8035006202144ed8154806b47248f091eb020216a2018d1050a3a405a013c0090096048437a8005037243a4048800308a61144021862f0de60b540078027039200446c8849f303e1cac934814f221d004600881b8804f000c00280090096048437a801d0106024422586f3022602142a38f350a8a0864c2d8306803b4c545268056800b0244317804b00120b5400781b9000a0046371972d01ca64cc64b4005800600ac0dc8b5721d2001409086f30dea056c02180091b2200740088056803b2b6c05d8989075209b44a0401195b600244428188800b00ac0224003805600440188045004e442c09086f50de6012c0048005097e13bc08380030e8a089c6aa80550312015a002c01d000900c601581210de63a1c00880230e8a1bd404340238446002402581210de602441d7910b00463a1c11b803480470a440188023018e06e417291c4806b06e41338035006e45ba008c1210de6012c0048091022600e474380b5075e61fcbd5804d00222ad40b289ef09460fa201cc009005621e41b1402b8242012c004802b02ea442c01c8027145a61e41f4803b01a2048437a803f1976))) (q (ReplayFast.packedGroup 4 0xc0ab40078012004402e8017162e325c00d830f000e37aa00dc009162e01744b587ab10021e8c3d792490276165429084f3004a3802008c0010c5e005c0dc8011014a1d7c555800f1645005e07280170372006c00080090006086c07f862f01ae02943af80eb038e0304a7f822102a1006e00580e0802f002c00b800101ae038200bc0090006039407f80a5002e000401580f30c5e06e42c9821b0c6e05c4a7f825b01d604b4060882d01a60d5c3d685cf0e5e577c0e784eb015e032200bc00907d2039407f80a5001203fc063801709d20c3c90e400b8016006c072401d8012370a00dc01b0016000431781b90042325a00dc00b1c0100360048d848017002400580ff001a06e431a802118f5003600580348007000c000400b801604ec0068aab037218d400680010006034c652801d0dc61edc61f81c718dd002e0dc800d0436016c00d8635043654bc2e986e901d200bc18b83cb07aa1e8c65286bd00160c1427c86988037086c047400b90da20c400587010c0a181c25b80650462068419a400d803605ac0dc85d30c6a086c01882f709ee13e4119821b0c6a1b0417f85d307aa1464abd8f472a5e1e8c02f877d0f6220c412e828f02be0c7c0de8a6f150a03f49a681d903f212e40064021801608cc1b5956f17ea21bc34a8826803f) (q (ReplayFast.packedGroup 3 0x7c03540018372001c00b8001000a00240968e01192e0bfcc99836b1486307ca208002801300040028009000e005c7008011143e0032008c0150022367a00ac01b062a33ba008c47d079a000c3a1400d9c0206e400b80472666325a002c009000a01c2000c001037218bc0048007014a086c00686ed0bf2008441682230f5a0c5c28d90e2801b005c0038009000206e4317802f2e5a09ac096866b001a003c5e3801118dd003624094411855002601a801d0372001c00b8009024a166455c80288013086c37180010c5e01c400480d9002a0034008808c8007000c00c402180060882004c0091b75006e00181c08023) (ReplayFast.packedGroup 0 0x80130016000c00b81b91bf6003c64e400380163812000c0010dc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37611 : (runProg 6 (evenMask 217) (s37611,get4 s37611 0) p37611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37611 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R (R Z7038 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4779,Z7774,(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z5269,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2623,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2623,Z2623⟩⟩,⟨⟨Z182,Z4017,(R (R (R Z7198 u16 16) u80 80) u108 108),Z182⟩,⟨Z1077,(R Z4919 u84 84),Z1077,Z1077⟩,⟨Z1927,(R Z5481 u91 91),Z1927,Z1927⟩,⟨(R u117 Z2864 117),Z6370,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4332 u91 91),(R (R Z7442 u16 16) u80 80),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5029,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2115 121),Z5590,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3232 u64 64),Z6771,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z593 u80 80),Z4560,Z7546,(R Z593 u80 80)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5141 u84 84),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5711 u114 114),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3515,Z6876,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7077 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4821,Z7810,(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5301 u114 114),Z1823,Z1823⟩,⟨Z2656,(R Z6014 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z247,Z4071,(R (R Z7298 u16 16) u80 80),Z247⟩,⟨Z1116,(R Z4956 u91 91),Z1116,Z1116⟩,⟨(R Z1972 u110 110),(R (R Z5502 u91 91) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6494 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4368 u91 91) u127 127),(R (R Z7459 u16 16) u80 80),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5054 u56 56) u120 120),Z1439,Z1439⟩,⟨(R Z2159 u58 58),(R Z5611 u114 114),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩,⟨⟨Z632,Z4644,(R Z7614 u108 108),Z632⟩,⟨Z1654,(R Z5173 u84 84),Z1654,Z1654⟩,⟨Z2411,(R (R Z5742 u114 114) u127 127),Z2411,Z2411⟩,⟨Z3550,Z6925,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,Z7098,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4860,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,(R Z5429 u91 91),Z1845,Z1845⟩,⟨Z2682,Z6118,Z2682,Z2682⟩⟩,⟨⟨Z296,(R Z4120 u127 127),Z7337,Z296⟩,⟨(R u7 Z1143 7),(R (R Z4976 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R (R Z5529 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z6602,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z467,(R Z4418 u127 127),(R (R (R Z7483 u16 16) u80 80) u108 108),Z467⟩,⟨Z1484,(R (R Z5089 u84 84) u91 91),Z1484,Z1484⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z5644 u56 56) u120 120),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3384,(R Z6829 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4686 u114 114),(R Z7683 u108 108),Z683⟩,⟨(R u65 Z1704 65),(R Z5215 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5774 u114 114),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3596,Z6947,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R (R Z7133 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u28 28),(R Z4889 u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1873,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1873,Z1873⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6315 u16 16) u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4227,(R (R Z7406 u16 16) u80 80),(R u71 Z324 71)⟩,⟨Z1182,(R Z5001 u127 127),Z1182,Z1182⟩,⟨Z2067,Z5564,Z2067,Z2067⟩,⟨(R Z3123 u108 108),Z6732,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4468 u127 127),(R Z7512 u28 28),(R Z518 u43 43)⟩,⟨Z1553,(R Z5113 u84 84),Z1553,Z1553⟩,⟨(R Z2265 u43 43),(R Z5681 u114 114),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3446,Z6856,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z4737,(R (R Z7744 u28 28) u108 108),(R u71 Z745 71)⟩,⟨Z1749,Z5242,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5829 u56 56) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,Z6983,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7049 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4800 u91 91),Z7784,(R u65 Z854 65)⟩,⟨Z1794,(R (R Z5274 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2637,Z5954,Z2637,Z2637⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4038 u56 56) u120 120),(R Z7205 u28 28),(R Z190 u84 84)⟩,⟨Z1086,Z4926,Z1086,Z1086⟩,⟨Z1940,(R (R Z5487 u91 91) u127 127),Z1940,Z1940⟩,⟨(R u57 Z2940 57),(R Z6386 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4344 u91 91),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5035 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5596,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3237,(R (R Z6780 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4568 u114 114),(R Z7562 u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1606,(R Z5146 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2356 62),(R Z5716 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3522,(R (R Z6886 u16 16) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7082,(R u65 Z30 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4828,(R Z7823 u108 108),(R (R Z915 u90 90) u114 114)⟩,⟨Z1827,(R (R Z5310 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2661,Z6046,Z2661,Z2661⟩⟩,⟨⟨Z270,Z4084,(R (R Z7302 u16 16) u80 80),Z270⟩,⟨Z1123,(R Z4961 u91 91),Z1123,Z1123⟩,⟨Z1977,Z5509,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6514,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R (R (R Z7464 u16 16) u80 80) u108 108),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5059 u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2171,Z5625,Z2171,Z2171⟩,⟨Z3351,Z6801,Z3351,Z3351⟩⟩,⟨⟨Z644,(R Z4652 u114 114),Z7634,Z644⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2429,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2429,Z2429⟩,⟨Z3568,Z6931,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R Z7103 u108 108),(R u65 Z63 65)⟩,⟨Z971,(R (R Z4865 u56 56) u120 120),Z971,Z971⟩,⟨Z1851,(R Z5433 u91 91),Z1851,Z1851⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6138,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4159 u84 84),(R (R Z7358 u28 28) u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z4980,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5536 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z6646,Z3071,Z3071⟩⟩,⟨⟨Z479,Z4430,(R (R Z7488 u16 16) u80 80),Z479⟩,⟨(R Z1495 u125 125),(R (R Z5094 u84 84) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2241 107),(R Z5652 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3415,(R Z6839 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4702,(R (R Z7693 u28 28) u108 108),(R (R Z701 u80 80) u110 110)⟩,⟨Z1714,(R Z5220 u91 91),Z1714,Z1714⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5780 u56 56) u120 120),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3613,Z6953,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,Z7147,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4895 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1898,(R Z5456 u91 91),Z1898,Z1898⟩,⟨Z2772,(R (R Z6327 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R (R (R Z7413 u16 16) u28 28) u80 80),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R Z5006 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2077 u120 120),(R (R Z5569 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3181 62),Z6736,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4504 u56 56) u120 120),(R Z7518 u108 108),(R Z540 u91 91)⟩,⟨Z1559,(R Z5117 u84 84),Z1559,Z1559⟩,⟨Z2313,Z5691,Z2313,Z2313⟩,⟨Z3456,Z6860,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),Z4749,(R Z7749 u28 28),(R u71 Z751 71)⟩,⟨(R Z1759 u114 114),Z5248,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2572,(R Z5838 u114 114),Z2572,Z2572⟩,⟨Z3665,(R Z6992 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R (R Z7068 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u26 Z866 26),(R (R (R Z4810 u56 56) u91 91) u120 120),Z7796,(R u26 Z866 26)⟩,⟨(R u107 Z1802 107),(R Z5286 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2643,(R (R Z5970 u16 16) u80 80),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u127 127),Z7242,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R Z4931 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,(R Z5492 u91 91),Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z6418,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,(R Z4350 u91 91),(R (R (R Z7451 u16 16) u28 28) u80 80),Z387⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5040,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6785 u16 16) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z620,Z4582,Z7582,Z620⟩,⟨Z1633,(R Z5152 u84 84),Z1633,Z1633⟩,⟨(R u62 Z2364 62),Z5730,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3528,Z6906,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,Z7086,(R u65 Z34 65)⟩,⟨Z921,Z4842,(R Z7837 u108 108),Z921⟩,⟨Z1831,(R Z5419 u91 91),Z1831,Z1831⟩,⟨Z2668,Z6058,Z2668,Z2668⟩⟩,⟨⟨Z288,(R Z4099 u114 114),Z7308,Z288⟩,⟨Z1127,Z4966,Z1127,Z1127⟩,⟨(R u7 Z1987 7),Z5514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4392,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u26 Z450 26)⟩,⟨Z1461,(R Z5065 u84 84),Z1461,Z1461⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5631 u127 127),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3357,(R Z6808 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z651,(R Z4670 u127 127),Z7641,Z651⟩,⟨(R u1 Z1672 1),(R (R Z5186 u84 84) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),(R (R Z5765 u56 56) u120 120),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3574,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7113,(R u65 Z67 65)⟩,⟨Z977,(R Z4877 u114 114),Z977,Z977⟩,⟨Z1860,(R Z5438 u91 91),Z1860,Z1860⟩,⟨(R u117 Z2746 117),(R (R Z6174 u16 16) u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7384 u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z4985 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5543,Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6694 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4445 u114 114),Z7496,(R Z489 u90 90)⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,(R Z5657 u114 114),Z2256,Z2256⟩,⟨Z3427,(R Z6843 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R Z4723 u56 56) u120 120),(R Z7728 u108 108),Z705⟩,⟨Z1726,Z5227,Z1726,Z1726⟩,⟨Z2507,(R Z5788 u127 127),Z2507,Z2507⟩,⟨Z3618,Z6965,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z3885,(R Z7168 u108 108),Z158⟩,⟨(R u117 Z1056 117),(R (R Z4906 u84 84) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R (R Z5463 u91 91) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6342 u16 16) u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4315 u91 91),(R (R Z7421 u16 16) u80 80),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5011 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2082 u120 120),(R Z5575 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),Z6741,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z555,Z4524,(R Z7524 u28 28),Z555⟩,⟨Z1572,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1572,Z1572⟩,⟨Z2320,(R Z5696 u114 114),Z2320,Z2320⟩,⟨Z3498,Z6867,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4762 u84 84) u114 114),(R (R Z7759 u28 28) u108 108),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),Z5256,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2581 u58 58),(R (R Z5844 u56 56) u120 120),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3677,Z7003,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R (R Z7073 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u26 Z878 26),Z4815,Z7803,(R u26 Z878 26)⟩,⟨Z1819,Z5296,Z1819,Z1819⟩,⟨Z2647,(R Z5990 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4062 u91 91),(R (R Z7293 u16 16) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z4952 u91 91),Z1108,Z1108⟩,⟨Z1962,(R (R Z5497 u91 91) u114 114),Z1962,Z1962⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6434 u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4362 u91 91),(R (R Z7455 u16 16) u80 80),(R u65 Z415 65)⟩,⟨Z1358,(R Z5045 u114 114),Z1358,Z1358⟩,⟨Z2145,Z5606,Z2145,Z2145⟩,⟨Z3321,(R (R (R Z6789 u16 16) u80 80) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z626,Z4624,(R (R Z7593 u28 28) u108 108),Z626⟩,⟨Z1641,(R (R Z5166 u84 84) u114 114),Z1641,Z1641⟩,⟨Z2401,(R (R Z5735 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3534,Z6920,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7090,(R u1 Z39 1)⟩,⟨Z942,(R Z4853 u114 114),Z7846,Z942⟩,⟨Z1835,(R Z5424 u91 91),Z1835,Z1835⟩,⟨Z2675,(R Z6086 u108 108),Z2675,Z2675⟩⟩,⟨⟨Z292,Z4114,Z7320,Z292⟩,⟨(R u7 Z1135 7),Z4971,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R (R Z6555 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4409 u56 56) u120 120),(R (R Z7477 u16 16) u80 80),(R u26 Z457 26)⟩,⟨(R Z1471 u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2232 107),(R Z5638 u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,Z6816,Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4681 u56 56) u114 114) u120 120),Z7659,(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5209 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2455,Z5769,Z2455,Z2455⟩,⟨Z3589,(R (R Z6940 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7120,(R u65 Z71 65)⟩,⟨Z986,Z4884,Z986,Z986⟩,⟨Z1867,(R Z5444 u91 91),Z1867,Z1867⟩,⟨(R u117 Z2758 117),(R (R Z6294 u16 16) u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4199,(R (R Z7400 u16 16) u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z4995,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z5549,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3115,Z6719,Z3115,Z3115⟩⟩,⟨⟨Z493,(R (R Z4460 u56 56) u120 120),Z7505,Z493⟩,⟨(R u126 Z1541 126),(R Z5105 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2260,(R Z5666 u114 114),Z2260,Z2260⟩,⟨Z3439,Z6849,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z7736 u28 28),(R u7 Z722 7)⟩,⟨Z1735,Z5233,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5822 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,Z6976,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3974,(R (R (R Z7192 u16 16) u28 28) u80 80),Z164⟩,⟨(R u117 Z1064 117),(R Z4914 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5468 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2842,Z6358,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),(R Z4326 u91 91),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5016,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),(R (R Z5584 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),Z6751,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z574,Z4534,(R Z7529 u28 28),Z574⟩,⟨Z1581,(R (R Z5132 u84 84) u114 114),Z1581,Z1581⟩,⟨Z2339,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2339,Z2339⟩,⟨Z3505,Z6872,Z3505,Z3505⟩⟩,⟨⟨Z833,Z4774,(R (R Z7765 u28 28) u108 108),Z833⟩,⟨Z1771,Z5261,Z1771,Z1771⟩,⟨(R Z2586 u58 58),(R Z5852 u127 127),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3707,Z7022,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,Z7039,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4781 u56 56) u120 120),Z7777,(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z5270,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,(R (R Z5866 u56 56) u120 120),Z2632,Z2632⟩⟩,⟨⟨Z185,Z4018,(R (R Z7200 u16 16) u80 80),Z185⟩,⟨Z1079,(R (R Z4920 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1930,(R (R Z5482 u91 91) u114 114),Z1930,Z1930⟩,⟨(R (R Z2876 u120 120) u127 127),Z6374,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4339 u91 91),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5030 u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2117 121),Z5591,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z6774,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4562,(R Z7557 u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1603 u127 127),(R (R Z5142 u84 84) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2347 u125 125),Z5712,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z6877,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R (R (R Z7078 u16 16) u80 80) u108 108),(R u65 Z27 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4823 u56 56) u120 120),(R Z7812 u108 108),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1824,(R (R Z5302 u114 114) u127 127),Z1824,Z1824⟩,⟨Z2658,Z6022,Z2658,Z2658⟩⟩,⟨⟨Z267,Z4072,(R (R Z7299 u16 16) u80 80),Z267⟩,⟨Z1118,(R Z4958 u91 91),Z1118,Z1118⟩,⟨(R Z1974 u110 110),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2955 121),Z6502,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4371,(R (R Z7461 u16 16) u80 80),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2160 u58 58),(R (R Z5614 u56 56) u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3337,(R Z6796 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z635,(R Z4647 u127 127),(R Z7623 u108 108),Z635⟩,⟨(R Z1655 u80 80),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2415,(R (R Z5744 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,Z7099,(R u1 Z44 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4861,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1847,(R (R Z5430 u91 91) u127 127),Z1847,Z1847⟩,⟨Z2686,Z6122,Z2686,Z2686⟩⟩,⟨⟨Z298,(R Z4135 u84 84),Z7347,Z298⟩,⟨(R u7 Z1145 7),Z4977,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z5531 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z6614 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z470,(R Z4419 u127 127),(R (R (R Z7484 u16 16) u80 80) u108 108),Z470⟩,⟨Z1485,(R (R Z5090 u84 84) u91 91),Z1485,Z1485⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5646 u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3385,Z6832,Z3385,Z3385⟩⟩,⟨⟨Z684,(R (R Z4690 u114 114) u127 127),(R Z7688 u28 28),Z684⟩,⟨Z1706,(R (R Z5216 u91 91) u114 114),Z1706,Z1706⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R (R Z5776 u56 56) u114 114) u120 120),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3608,(R Z6949 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R Z7135 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z4891 u56 56) u114 114) u120 120),Z1023,Z1023⟩,⟨Z1876,(R Z5452 u91 91),Z1876,Z1876⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6318 u16 16) u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4231 u114 114),(R (R (R Z7407 u16 16) u80 80) u108 108),(R u71 Z325 71)⟩,⟨Z1187,Z5002,Z1187,Z1187⟩,⟨Z2069,(R Z5565 u127 127),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6733 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4475,Z7513,(R Z519 u43 43)⟩,⟨Z1554,(R (R Z5114 u84 84) u127 127),Z1554,Z1554⟩,⟨Z2295,(R (R Z5684 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3451,Z6857,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R Z4745 u114 114),(R Z7745 u28 28),(R u71 Z746 71)⟩,⟨Z1751,(R (R Z5244 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2561,(R (R Z5835 u56 56) u120 120),Z2561,Z2561⟩,⟨Z3649,Z6985,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R (R Z7053 u16 16) u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4803 u91 91),(R Z7787 u108 108),(R u65 Z856 65)⟩,⟨(R u107 Z1796 107),Z5275,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2638,Z5958,Z2638,Z2638⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4039 u56 56) u120 120),Z7209,(R Z191 u84 84)⟩,⟨Z1088,Z4927,Z1088,Z1088⟩,⟨Z1943,(R (R Z5488 u91 91) u114 114),Z1943,Z1943⟩,⟨(R u57 Z2941 57),Z6394,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4346 u91 91) u114 114),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5036 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5597 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3302 126),(R (R Z6782 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,Z4570,(R Z7574 u108 108),Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5147 u84 84) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2358 62),Z5725,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7083,(R u65 Z31 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4832 u114 114),Z7825,(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1828,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1828,Z1828⟩,⟨Z2663,Z6047,Z2663,Z2663⟩⟩,⟨⟨Z285,Z4092,(R (R (R Z7303 u16 16) u80 80) u108 108),Z285⟩,⟨Z1124,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z5510,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6518 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4382,(R (R Z7465 u16 16) u80 80),Z436⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5060 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5626 u114 114),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3352,(R Z6802 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z646,(R (R Z4662 u56 56) u120 120),Z7636,Z646⟩,⟨Z1659,(R (R Z5181 u84 84) u114 114),Z1659,Z1659⟩,⟨Z2431,(R Z5752 u127 127),Z2431,Z2431⟩,⟨Z3569,(R (R Z6932 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,Z7107,(R u65 Z64 65)⟩,⟨Z973,Z4866,Z973,Z973⟩,⟨Z1854,(R Z5435 u91 91),Z1854,Z1854⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6146,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4163 u84 84),Z7372,(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z4981,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R (R Z5539 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6666,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4431,Z7490,Z481⟩,⟨(R Z1496 u125 125),(R (R Z5095 u84 84) u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2253,Z5653,Z2253,Z2253⟩,⟨Z3422,(R Z6840 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4706 u127 127),(R Z7695 u28 28),(R (R Z702 u80 80) u110 110)⟩,⟨Z1720,(R (R Z5221 u91 91) u127 127),Z1720,Z1720⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z5782 u127 127),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3614,(R Z6955 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R Z7148 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z4897 u127 127),Z1051,Z1051⟩,⟨Z1899,(R (R Z5458 u91 91) u114 114),Z1899,Z1899⟩,⟨(R u62 Z2789 62),(R (R Z6330 u16 16) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4250 u127 127),(R (R Z7416 u16 16) u80 80),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),Z5007,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2079 u120 120),Z5570,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3182 62),Z6737,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z546,Z4506,Z7520,Z546⟩,⟨Z1560,(R Z5120 u84 84),Z1560,Z1560⟩,⟨Z2316,(R Z5692 u127 127),Z2316,Z2316⟩,⟨Z3458,Z6861,Z3458,Z3458⟩⟩,⟨⟨(R Z754 u80 80),(R Z4750 u127 127),(R (R Z7750 u28 28) u108 108),(R Z754 u80 80)⟩,⟨Z1760,Z5250,Z1760,Z1760⟩,⟨Z2573,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2573,Z2573⟩,⟨Z3668,(R Z6995 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R (R Z7069 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u26 Z869 26),(R (R Z4812 u91 91) u127 127),Z7798,(R u26 Z869 26)⟩,⟨(R u107 Z1805 107),(R (R Z5289 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2644,Z5974,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4047 u127 127),(R Z7251 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z4934 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1953,(R (R Z5493 u91 91) u127 127),Z1953,Z1953⟩,⟨(R u57 Z2945 57),Z6422,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5041 u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2140,(R Z5602 u114 114),Z2140,Z2140⟩,⟨Z3317,(R (R Z6786 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4586 u127 127),(R Z7584 u108 108),Z621⟩,⟨Z1634,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1634,Z1634⟩,⟨(R u62 Z2365 62),(R Z5731 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3530,Z6911,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,Z7087,(R u1 Z36 1)⟩,⟨Z926,(R Z4843 u114 114),(R Z7838 u108 108),Z926⟩,⟨Z1832,(R Z5420 u91 91),Z1832,Z1832⟩,⟨Z2669,Z6074,Z2669,Z2669⟩⟩,⟨⟨Z289,(R Z4100 u114 114),Z7309,Z289⟩,⟨Z1128,Z4967,Z1128,Z1128⟩,⟨(R u7 Z1990 7),(R Z5515 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4399 u114 114),(R (R Z7474 u16 16) u80 80),(R u26 Z452 26)⟩,⟨Z1464,(R Z5066 u84 84),Z1464,Z1464⟩,⟨(R u107 Z2226 107),(R (R Z5635 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3359,Z6811,Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4671 u127 127),(R Z7643 u28 28),Z652⟩,⟨(R u65 Z1689 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2440 107),Z5766,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R (R Z6937 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7114 u108 108),(R u65 Z68 65)⟩,⟨Z980,Z4878,Z980,Z980⟩,⟨Z1863,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1863,Z1863⟩,⟨(R u117 Z2748 117),Z6179,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4182 u84 84),Z7390,(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z4988 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5544,Z2041,Z2041⟩,⟨Z3102,(R Z6698 u108 108),Z3102,Z3102⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4457 u56 56) u120 120),(R Z7497 u108 108),(R Z490 u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5100 u84 84) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2257,(R (R Z5660 u56 56) u120 120),Z2257,Z2257⟩,⟨Z3428,(R (R Z6844 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4724 u56 56) u120 120),(R Z7733 u28 28),(R u7 Z716 7)⟩,⟨Z1729,Z5228,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z5817 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z6972 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z161,Z3886,(R (R Z7173 u16 16) u80 80),Z161⟩,⟨(R u117 Z1058 117),(R Z4908 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),(R Z5465 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6343 u16 16) u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4319 u91 91),(R (R Z7427 u16 16) u80 80),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5013,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,(R (R Z5576 u114 114) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6743,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,Z4527,(R Z7525 u28 28),Z561⟩,⟨Z1574,(R (R Z5126 u84 84) u127 127),Z1574,Z1574⟩,⟨Z2332,(R (R Z5697 u114 114) u127 127),Z2332,Z2332⟩,⟨Z3500,Z6869,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z7761 u28 28),(R u1 Z823 1)⟩,⟨(R Z1764 u114 114),(R Z5257 u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2582 u58 58),(R Z5846 u127 127),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3689,Z7007,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R (R Z7074 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u26 Z879 26),Z4816,Z7806,(R u26 Z879 26)⟩,⟨Z1820,(R Z5297 u127 127),Z1820,Z1820⟩,⟨Z2649,Z5998,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4063 u91 91),(R (R Z7294 u16 16) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R Z4953 u91 91),Z1109,Z1109⟩,⟨Z1963,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z6442,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u91 91),(R (R Z7456 u16 16) u80 80),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5046 u114 114) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2149,(R Z5607 u127 127),Z2149,Z2149⟩,⟨Z3322,(R (R Z6791 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z628,(R Z4627 u114 114),(R Z7595 u28 28),Z628⟩,⟨Z1643,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1643,Z1643⟩,⟨Z2403,Z5736,Z2403,Z2403⟩,⟨Z3545,Z6921,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z7091 u108 108),(R u1 Z40 1)⟩,⟨Z943,(R (R Z4856 u56 56) u120 120),Z7848,Z943⟩,⟨Z1836,(R (R Z5425 u91 91) u114 114),Z1836,Z1836⟩,⟨Z2676,Z6094,Z2676,Z2676⟩⟩,⟨⟨Z293,Z4116,(R Z7322 u28 28),Z293⟩,⟨(R u7 Z1137 7),Z4972,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5520 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6562 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4411 u56 56) u120 120),(R (R Z7478 u16 16) u80 80),(R u26 Z459 26)⟩,⟨(R Z1472 u30 30),(R Z5071 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2233 107),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3378,Z6818,Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4682 u56 56) u114 114) u120 120),Z7661,(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5211 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R (R Z5771 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3591,(R (R Z6941 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3873,Z7123,Z87⟩,⟨Z989,(R (R Z4886 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1868 u108 108),(R Z5446 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u117 Z2761 117),(R (R Z6306 u16 16) u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4203,(R (R (R Z7401 u16 16) u28 28) u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z4996 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R Z5550 u127 127),Z2057,Z2057⟩,⟨(R Z3118 u108 108),Z6720,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z499,Z4462,Z7506,Z499⟩,⟨(R u126 Z1542 126),(R Z5108 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2261,(R (R Z5669 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3441,Z6850,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4730 u127 127),(R (R Z7737 u28 28) u108 108),(R u7 Z723 7)⟩,⟨Z1739,(R Z5234 u127 127),Z1739,Z1739⟩,⟨(R u121 Z2547 121),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z6978 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z165,(R Z3990 u91 91),(R (R Z7193 u16 16) u80 80),Z165⟩,⟨(R u117 Z1067 117),(R (R Z4915 u84 84) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1919,Z1919⟩,⟨(R (R Z2848 u53 53) u56 56),Z6359,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4327 u91 91),(R (R Z7437 u16 16) u80 80),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5018 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z6758,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z575,(R (R Z4543 u56 56) u120 120),Z7533,Z575⟩,⟨Z1582,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5707 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3506,Z6873,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),Z4776,Z7769,(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),(R Z5262 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2613,Z2613⟩,⟨Z3708,Z7026,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z7040,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4782,(R Z7778 u108 108),(R u65 Z851 65)⟩,⟨Z1792,(R Z5271 u114 114),Z1792,Z1792⟩,⟨Z2634,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R Z188 u84 84),Z4022,Z7203,(R Z188 u84 84)⟩,⟨Z1080,(R Z4922 u91 91),Z1080,Z1080⟩,⟨Z1931,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2938 57),Z6378,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4340 u91 91),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5033 u56 56) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2119 121),(R Z5592 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),Z6777,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4564,Z7559,(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5143 u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2351 62),(R (R Z5714 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,(R Z6879 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R (R Z7080 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4825 u127 127),(R Z7813 u108 108),(R (R Z913 u84 84) u114 114)⟩,⟨Z1825,(R (R Z5304 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2659,Z6026,Z2659,Z2659⟩⟩,⟨⟨Z268,Z4079,(R (R Z7300 u16 16) u80 80),Z268⟩,⟨Z1119,(R Z4959 u91 91),Z1119,Z1119⟩,⟨(R Z1975 u110 110),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),Z6506,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R (R Z7462 u16 16) u80 80),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5056 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2161 u58 58),Z5615,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3339,Z6798,Z3339,Z3339⟩⟩,⟨⟨Z638,(R Z4648 u127 127),(R Z7627 u108 108),Z638⟩,⟨(R Z1656 u80 80),(R (R Z5177 u84 84) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2423 u43 43),(R Z5746 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3564,Z6929,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,Z7100,(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4862 u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1848,(R Z5431 u91 91),Z1848,Z1848⟩,⟨Z2700,Z6126,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z302 7),(R Z4142 u84 84),(R Z7353 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z4978 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5532,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6622,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z473,Z4427,(R (R (R Z7485 u16 16) u80 80) u108 108),Z473⟩,⟨Z1487,(R (R Z5091 u84 84) u91 91),Z1487,Z1487⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5650 u56 56) u120 120),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3388,(R Z6835 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z695,(R (R Z4698 u56 56) u120 120),(R Z7689 u28 28),Z695⟩,⟨Z1712,(R Z5217 u91 91),Z1712,Z1712⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5777 u114 114),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3610,Z6950,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R Z7141 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z4892 u114 114),Z1044,Z1044⟩,⟨(R Z1894 u53 53),(R (R Z5453 u91 91) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6322 u16 16) u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4243 u56 56) u120 120),(R (R Z7409 u16 16) u80 80),(R u71 Z326 71)⟩,⟨Z1193,Z5004,Z1193,Z1193⟩,⟨Z2071,(R Z5566 u114 114),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6734,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4494,Z7515,(R u107 Z523 107)⟩,⟨Z1557,(R Z5115 u84 84),Z1557,Z1557⟩,⟨Z2308,(R Z5687 u114 114),Z2308,Z2308⟩,⟨Z3452,Z6858,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),Z4746,(R Z7746 u28 28),(R u71 Z748 71)⟩,⟨Z1753,Z5245,Z1753,Z1753⟩,⟨Z2566,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2566,Z2566⟩,⟨Z3651,(R Z6988 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z7054,(R u1 Z15 1)⟩,⟨Z859,(R Z4806 u91 91),Z7789,Z859⟩,⟨Z1797,(R Z5276 u127 127),Z1797,Z1797⟩,⟨Z2640,Z5962,Z2640,Z2640⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4040 u56 56) u120 120),Z7225,(R Z192 u84 84)⟩,⟨(R Z1097 u30 30),Z4929,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1949,(R Z5489 u91 91),Z1949,Z1949⟩,⟨(R u57 Z2942 57),Z6395,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4347 u91 91) u114 114),(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5037,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2126 121),Z5598,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z602,(R (R Z4578 u56 56) u120 120),(R Z7578 u28 28),Z602⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2360 62),(R Z5726 u114 114),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3525,Z6903,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7084,(R u65 Z32 65)⟩,⟨Z917,(R Z4837 u127 127),(R Z7828 u108 108),Z917⟩,⟨Z1829,(R Z5312 u127 127),Z1829,Z1829⟩,⟨Z2665,Z6050,Z2665,Z2665⟩⟩,⟨⟨Z286,Z4095,(R (R Z7305 u16 16) u80 80),Z286⟩,⟨Z1125,(R Z4964 u91 91),Z1125,Z1125⟩,⟨(R u7 Z1984 7),Z5511,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6526,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4383,(R (R Z7468 u16 16) u80 80),Z440⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5062 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z5629 u56 56) u120 120),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3353,Z6804,Z3353,Z3353⟩⟩,⟨⟨Z647,(R (R Z4663 u56 56) u120 120),Z7637,Z647⟩,⟨(R u1 Z1663 1),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),Z5761,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R (R Z6933 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7110,(R u65 Z65 65)⟩,⟨Z974,(R Z4867 u127 127),Z974,Z974⟩,⟨Z1856,(R Z5436 u91 91),Z1856,Z1856⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6154 u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4167 u84 84) u114 114),Z7375,(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z4983,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z5540,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6674 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4439,(R Z7491 u28 28),Z484⟩,⟨(R Z1497 u125 125),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2254,Z5655,Z2254,Z2254⟩,⟨Z3424,(R Z6841 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4721 u56 56) u120 120),Z7703,(R Z703 u110 110)⟩,⟨Z1723,Z5222,Z1723,Z1723⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z5786 u56 56) u120 120),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3615,Z6957,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,Z7153,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z4901 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z5459 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2790 62),(R (R (R Z6334 u16 16) u80 80) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4251 u127 127),(R (R Z7417 u16 16) u80 80),(R u71 Z330 71)⟩,⟨Z1210,(R (R Z5009 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2080 u120 120),(R Z5571 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3191 62),Z6739,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z548,Z4516,(R Z7522 u28 28),Z548⟩,⟨Z1566,(R (R Z5121 u84 84) u114 114),Z1566,Z1566⟩,⟨Z2318,(R Z5693 u114 114),Z2318,Z2318⟩,⟨Z3477,Z6864,Z3477,Z3477⟩⟩,⟨⟨Z811,(R Z4751 u84 84),(R Z7751 u28 28),Z811⟩,⟨(R Z1761 u114 114),Z5251,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2576,(R Z5841 u114 114),Z2576,Z2576⟩,⟨Z3672,(R (R Z6997 u28 28) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,(R (R Z7070 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u26 Z875 26),Z4813,(R Z7799 u108 108),(R u26 Z875 26)⟩,⟨Z1814,(R Z5292 u114 114),Z1814,Z1814⟩,⟨Z2645,Z5978,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4052 u84 84),Z7259,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1954,(R (R Z5494 u91 91) u114 114),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6426,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z7453 u16 16) u80 80),(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5042 u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2141,Z5603,Z2141,Z2141⟩,⟨Z3318,(R (R Z6787 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z623,(R Z4587 u127 127),Z7586,Z623⟩,⟨Z1637,(R Z5155 u84 84),Z1637,Z1637⟩,⟨(R u62 Z2367 62),(R Z5732 u114 114),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3531,Z6918,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,Z7088,(R u1 Z37 1)⟩,⟨Z938,(R (R Z4846 u56 56) u120 120),(R Z7843 u108 108),Z938⟩,⟨Z1833,(R Z5421 u91 91),Z1833,Z1833⟩,⟨Z2670,Z6078,Z2670,Z2670⟩⟩,⟨⟨Z290,(R (R Z4111 u56 56) u120 120),Z7314,Z290⟩,⟨Z1129,Z4968,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5516,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6542 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z453,(R Z4400 u114 114),(R (R (R Z7475 u16 16) u80 80) u108 108),Z453⟩,⟨(R Z1469 u30 30),(R (R Z5067 u84 84) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2228 107),Z5636,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3372,Z6813,Z3372,Z3372⟩⟩,⟨⟨Z657,(R Z4674 u114 114),(R (R Z7648 u28 28) u108 108),Z657⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),(R Z5767 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3577,(R (R Z6938 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7116,(R u65 Z69 65)⟩,⟨Z982,(R (R Z4880 u56 56) u120 120),Z982,Z982⟩,⟨(R Z1865 u108 108),(R Z5441 u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2755 117),(R (R Z6234 u16 16) u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4187 u84 84) u127 127),(R Z7393 u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2045,(R Z5545 u114 114),Z2045,Z2045⟩,⟨Z3104,(R (R Z6716 u16 16) u80 80),Z3104,Z3104⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4458 u56 56) u120 120),Z7499,(R Z491 u90 90)⟩,⟨(R u126 Z1535 126),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2258,Z5664,Z2258,Z2258⟩,⟨Z3430,(R Z6846 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7734 u28 28),(R u7 Z719 7)⟩,⟨Z1732,(R Z5229 u114 114),Z1732,Z1732⟩,⟨(R u57 Z2521 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,Z6973,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z162,Z3895,(R Z7178 u28 28),Z162⟩,⟨Z1060,(R Z4910 u84 84),Z1060,Z1060⟩,⟨Z1908,(R Z5466 u91 91),Z1908,Z1908⟩,⟨(R u126 Z2818 126),Z6350,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4320 u91 91),(R (R Z7428 u16 16) u80 80),Z334⟩,⟨(R (R Z1231 u84 84) u120 120),Z5014,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5578 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z6744 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4530 u114 114),(R Z7526 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1577,(R Z5127 u84 84),Z1577,Z1577⟩,⟨Z2334,(R (R Z5699 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3501,(R Z6870 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),Z4771,(R (R Z7763 u28 28) u108 108),(R u1 Z825 1)⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R Z2584 u58 58),(R (R Z5850 u56 56) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,Z7010,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R (R Z7075 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u26 Z882 26),Z4818,(R Z7808 u108 108),(R u26 Z882 26)⟩,⟨Z1821,(R Z5298 u114 114),Z1821,Z1821⟩,⟨Z2651,Z6002,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4064 u91 91),(R (R Z7295 u16 16) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z4954 u91 91),Z1110,Z1110⟩,⟨Z1966,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z6450,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4366 u91 91) u127 127),(R (R (R Z7457 u16 16) u80 80) u108 108),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5048 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,Z5609,Z2151,Z2151⟩,⟨Z3323,Z6793,Z3323,Z3323⟩⟩,⟨⟨Z629,(R (R Z4639 u56 56) u120 120),Z7603,Z629⟩,⟨Z1650,(R (R Z5171 u84 84) u127 127),Z1650,Z1650⟩,⟨Z2404,(R Z5737 u127 127),Z2404,Z2404⟩,⟨Z3546,(R Z6922 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,Z7093,(R u1 Z41 1)⟩,⟨Z956,Z4857,(R Z7851 u108 108),Z956⟩,⟨Z1837,(R Z5426 u91 91),Z1837,Z1837⟩,⟨Z2680,Z6114,Z2680,Z2680⟩⟩,⟨⟨Z294,(R Z4118 u127 127),Z7332,Z294⟩,⟨(R u7 Z1139 7),(R Z4973 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),(R Z6563 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4412 u56 56) u120 120),(R (R (R Z7479 u16 16) u80 80) u108 108),(R u26 Z460 26)⟩,⟨Z1479,(R (R Z5072 u84 84) u127 127),Z1479,Z1479⟩,⟨(R u107 Z2234 107),(R Z5641 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3380,Z6823,Z3380,Z3380⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4683 u56 56) u114 114) u120 120),Z7665,(R Z677 u30 30)⟩,⟨(R u65 Z1701 65),(R Z5212 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2475 u64 64),Z5772,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3593,(R (R (R Z6942 u16 16) u80 80) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7124 u108 108),Z88⟩,⟨(R Z992 u28 28),Z4887,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1869 u108 108),(R Z5447 u91 91),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2764 117),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R (R Z7404 u16 16) u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z4999 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5559,Z2058,Z2058⟩,⟨(R Z3120 u108 108),Z6725,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z514,Z4464,(R Z7508 u108 108),Z514⟩,⟨(R u126 Z1546 126),(R (R Z5109 u84 84) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2262,Z5670,Z2262,Z2262⟩,⟨Z3443,Z6851,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4732 u127 127),(R Z7739 u28 28),(R u7 Z725 7)⟩,⟨Z1740,Z5236,Z1740,Z1740⟩,⟨(R u121 Z2548 121),(R Z5826 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z6980,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z166,Z3998,(R (R Z7195 u16 16) u80 80),Z166⟩,⟨Z1070,(R Z4916 u84 84),Z1070,Z1070⟩,⟨Z1924,(R Z5471 u91 91),Z1924,Z1924⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6362 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4330 u91 91),(R (R Z7438 u16 16) u80 80),(R u7 Z340 7)⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z5586 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6760 u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z580,Z4546,Z7537,Z580⟩,⟨(R Z1600 u91 91),(R Z5138 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5709,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3509,(R Z6874 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z843 65),Z4777,Z7771,(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5265 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2614,(R (R Z5856 u114 114) u127 127),Z2614,Z2614⟩,⟨Z3710,(R Z7031 u108 108),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3727,Z7047,(R u1 Z10 1)⟩,⟨(R u65 Z853 65),(R Z4799 u91 91),Z7782,(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),Z5272,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2635,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2635,Z2635⟩⟩,⟨⟨Z189,Z4030,Z7204,Z189⟩,⟨Z1082,Z4923,Z1082,Z1082⟩,⟨Z1937,(R Z5486 u91 91),Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z6379,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4343 u91 91),(R (R (R Z7446 u16 16) u28 28) u80 80),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z5034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5595 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3235 u64 64),(R (R Z6779 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4567 u114 114),(R Z7561 u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2354 62),Z5715,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3521,Z6881,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R (R Z7081 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4827,Z7815,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1826,(R Z5306 u127 127),Z1826,Z1826⟩,⟨Z2660,(R (R Z6042 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z269,Z4080,(R (R Z7301 u16 16) u80 80),Z269⟩,⟨Z1121,(R (R Z4960 u91 91) u114 114),Z1121,Z1121⟩,⟨(R Z1976 u110 110),(R (R Z5508 u91 91) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2957 121),Z6510,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R (R Z7463 u16 16) u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5058 u84 84) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2162 u58 58),(R Z5616 u127 127),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3341,Z6799,Z3341,Z3341⟩⟩,⟨⟨Z641,(R Z4651 u114 114),(R Z7628 u108 108),Z641⟩,⟨(R Z1657 u80 80),(R (R Z5178 u84 84) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2428 107),(R (R Z5750 u56 56) u120 120),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,Z6930,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7102,(R u65 Z62 65)⟩,⟨(R Z969 u91 91),Z4863,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1850,(R Z5432 u91 91),Z1850,Z1850⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6130 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R Z7356 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z4979,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5535,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6626,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z477,Z4429,(R (R Z7486 u16 16) u80 80),Z477⟩,⟨Z1490,(R (R Z5092 u84 84) u91 91),Z1490,Z1490⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3413,Z6837,Z3413,Z3413⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4699 u56 56) u120 120),(R Z7692 u28 28),(R (R Z700 u80 80) u110 110)⟩,⟨Z1713,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1713,Z1713⟩,⟨Z2488,(R (R Z5778 u114 114) u127 127),Z2488,Z2488⟩,⟨Z3611,Z6952,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,Z7145,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z4893 u114 114) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),(R Z5454 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6326 u16 16) u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4244 u56 56) u120 120),(R (R Z7412 u16 16) u80 80),(R u71 Z327 71)⟩,⟨Z1203,Z5005,Z1203,Z1203⟩,⟨Z2074,Z5567,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6735,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4502 u56 56) u120 120),Z7517,(R u107 Z526 107)⟩,⟨Z1558,(R Z5116 u84 84),Z1558,Z1558⟩,⟨Z2310,(R (R Z5690 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3454,(R Z6859 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4748 u56 56) u120 120),(R Z7747 u28 28),(R u71 Z749 71)⟩,⟨Z1756,(R Z5246 u127 127),Z1756,Z1756⟩,⟨Z2567,(R Z5837 u127 127),Z2567,Z2567⟩,⟨Z3663,Z6990,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R Z7064 u108 108),(R u1 Z17 1)⟩,⟨Z864,(R (R Z4807 u91 91) u114 114),(R Z7792 u108 108),Z864⟩,⟨(R u107 Z1799 107),Z5285,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2642,Z5966,Z2642,Z2642⟩⟩,⟨⟨Z194,Z4042,Z7227,Z194⟩,⟨(R Z1101 u30 30),Z4930,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1950,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1950,Z1950⟩,⟨(R u57 Z2943 57),Z6406,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4348 u91 91) u114 114),(R (R (R Z7450 u16 16) u28 28) u80 80),(R Z386 u80 80)⟩,⟨(R u26 Z1296 26),(R (R Z5039 u56 56) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2128 121),Z5600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R (R Z6784 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,(R (R Z4579 u56 56) u120 120),Z7581,Z609⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5151 u84 84) u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2362 62),(R (R Z5729 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3527,Z6905,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R Z7085 u28 28),(R u65 Z33 65)⟩,⟨Z919,Z4839,Z7835,Z919⟩,⟨Z1830,(R Z5418 u91 91),Z1830,Z1830⟩,⟨Z2666,Z6055,Z2666,Z2666⟩⟩,⟨⟨Z287,Z4096,Z7307,Z287⟩,⟨Z1126,(R (R Z4965 u91 91) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z5513,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6530,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u26 Z446 26),Z4391,(R (R Z7469 u16 16) u80 80),(R u26 Z446 26)⟩,⟨Z1447,(R Z5063 u84 84),Z1447,Z1447⟩,⟨(R Z2187 u110 110),Z5630,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,Z6807,Z3355,Z3355⟩⟩,⟨⟨Z649,Z4666,(R Z7639 u108 108),Z649⟩,⟨(R u1 Z1666 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2434 107),(R Z5762 u114 114),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,(R (R Z6934 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7112,(R u65 Z66 65)⟩,⟨Z976,Z4876,Z976,Z976⟩,⟨Z1857,(R (R Z5437 u91 91) u114 114),Z1857,Z1857⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6162,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7383,(R u7 Z313 7)⟩,⟨(R u71 Z1163 71),Z4984,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5541 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6682,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),Z4443,Z7494,(R Z487 u90 90)⟩,⟨(R Z1498 u125 125),(R (R Z5097 u84 84) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2255,Z5656,Z2255,Z2255⟩,⟨Z3425,(R Z6842 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4722 u56 56) u120 120),(R Z7727 u108 108),(R (R Z704 u80 80) u110 110)⟩,⟨Z1724,Z5225,Z1724,Z1724⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3616,Z6959,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7165,Z141⟩,⟨Z1054,(R Z4904 u84 84),Z1054,Z1054⟩,⟨Z1902,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R (R Z6338 u16 16) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4314 u91 91),(R (R (R Z7419 u16 16) u80 80) u108 108),(R u71 Z331 71)⟩,⟨Z1222,Z5010,Z1222,Z1222⟩,⟨(R Z2081 u120 120),(R (R (R Z5574 u56 56) u114 114) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6740,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z550,Z4523,(R Z7523 u28 28),Z550⟩,⟨Z1568,(R Z5122 u84 84),Z1568,Z1568⟩,⟨Z2319,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2319,Z2319⟩,⟨Z3491,(R Z6865 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R Z4754 u84 84),(R Z7752 u28 28),(R u1 Z814 1)⟩,⟨(R Z1762 u114 114),(R (R Z5255 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2579,(R (R Z5842 u114 114) u127 127),Z2579,Z2579⟩,⟨Z3675,(R Z6999 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R (R Z7072 u16 16) u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z877,Z4814,Z7801,Z877⟩,⟨Z1818,(R (R Z5295 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2646,Z5986,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R Z7288 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z4936 u127 127),Z1106,Z1106⟩,⟨Z1957,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6430,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4360 u56 56) u91 91) u120 120),(R (R Z7454 u16 16) u80 80),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5044 u56 56) u114 114) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2143,(R (R Z5605 u56 56) u120 120),Z2143,Z2143⟩,⟨Z3319,(R (R Z6788 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4588 u127 127),(R Z7592 u28 28),Z625⟩,⟨Z1639,(R (R Z5156 u84 84) u127 127),Z1639,Z1639⟩,⟨(R u62 Z2368 62),Z5733,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3533,Z6919,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,Z7089,(R u1 Z38 1)⟩,⟨Z940,Z4847,(R Z7844 u108 108),Z940⟩,⟨Z1834,(R Z5423 u91 91),Z1834,Z1834⟩,⟨Z2674,Z6079,Z2674,Z2674⟩⟩,⟨⟨Z291,(R (R Z4112 u56 56) u120 120),Z7318,Z291⟩,⟨(R u7 Z1132 7),Z4969,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R (R Z5518 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R (R Z6554 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4402,(R (R Z7476 u16 16) u80 80),(R u26 Z456 26)⟩,⟨(R Z1470 u30 30),(R Z5068 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2230 107),(R Z5637 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,(R Z6814 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z659,(R Z4676 u114 114),(R Z7650 u28 28),Z659⟩,⟨(R u65 Z1694 65),(R Z5208 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z5768 u114 114),Z2454,Z2454⟩,⟨Z3579,(R (R Z6939 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7118 u28 28),(R u65 Z70 65)⟩,⟨Z983,(R Z4883 u114 114),Z983,Z983⟩,⟨(R Z1866 u108 108),(R (R Z5442 u91 91) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2757 117),Z6239,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4195 u91 91),(R (R Z7398 u16 16) u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z4990 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R (R Z5548 u56 56) u120 120),Z2052,Z2052⟩,⟨Z3106,Z6717,Z3106,Z3106⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4459 u56 56) u120 120),Z7503,(R Z492 u90 90)⟩,⟨(R u126 Z1536 126),(R Z5102 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2259,Z5665,Z2259,Z2259⟩,⟨Z3433,Z6848,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7735 u28 28),(R u7 Z720 7)⟩,⟨Z1734,(R (R Z5232 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z5821,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,Z6975,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z3931,(R (R Z7188 u16 16) u80 80),Z163⟩,⟨(R u117 Z1062 117),(R Z4911 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),(R (R Z5467 u91 91) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,Z6354,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4322 u91 91),(R (R (R Z7430 u16 16) u80 80) u108 108),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R Z5015 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2091 57),(R Z5580 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3204 126),(R (R Z6749 u16 16) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4532 u114 114),(R (R Z7527 u28 28) u108 108),(R (R Z572 u16 16) u28 28)⟩,⟨Z1579,(R Z5128 u84 84),Z1579,Z1579⟩,⟨Z2336,(R (R Z5705 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3503,Z6871,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),Z4772,(R (R Z7764 u28 28) u108 108),(R u1 Z827 1)⟩,⟨Z1768,Z5260,Z1768,Z1768⟩,⟨(R Z2585 u58 58),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3696,Z7016,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R (R Z7076 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z887,(R Z4820 u114 114),Z7809,Z887⟩,⟨Z1822,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1822,Z1822⟩,⟨Z2655,Z6010,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4067,(R (R (R Z7297 u16 16) u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z4955 u91 91),Z1114,Z1114⟩,⟨(R Z1971 u110 110),(R Z5501 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2952 121),Z6486,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4367 u91 91) u127 127),(R (R Z7458 u16 16) u80 80),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z5049,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2157 u58 58),Z5610,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3326,Z6794,Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z4640 u56 56) u120 120),Z7613,Z631⟩,⟨(R Z1653 u80 80),(R (R Z5172 u84 84) u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2409,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2409,Z2409⟩,⟨Z3547,Z6923,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7096,(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4858 u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1838,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1838,Z1838⟩,⟨Z2681,Z6115,Z2681,Z2681⟩⟩,⟨⟨Z295,(R Z4119 u127 127),(R Z7333 u28 28),Z295⟩,⟨(R u7 Z1141 7),Z4974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5525,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),(R Z6566 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z462,Z4414,(R (R Z7481 u16 16) u80 80),Z462⟩,⟨Z1481,(R (R Z5088 u84 84) u91 91),Z1481,Z1481⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5642 u114 114) u127 127),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3382,(R Z6825 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4684 u56 56) u114 114) u120 120),(R Z7674 u108 108),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1703 65),(R Z5214 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5773 u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3595,(R (R Z6944 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R Z7131 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z994 u28 28),(R Z4888 u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1871,(R (R Z5448 u91 91) u114 114),Z1871,Z1871⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R (R Z6311 u16 16) u28 28) u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R (R Z7405 u16 16) u80 80),(R u71 Z322 71)⟩,⟨Z1177,Z5000,Z1177,Z1177⟩,⟨Z2061,(R (R Z5563 u56 56) u120 120),Z2061,Z2061⟩,⟨(R Z3121 u108 108),(R Z6727 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4467 u127 127),Z7510,(R Z515 u43 43)⟩,⟨(R Z1547 u90 90),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2264 u43 43),(R Z5671 u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3445,(R Z6852 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R Z4736 u91 91),(R Z7741 u28 28),(R u71 Z742 71)⟩,⟨Z1743,(R Z5241 u114 114),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5827 u114 114) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,Z6981,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z178,Z4010,(R (R Z7196 u16 16) u80 80),Z178⟩,⟨Z1076,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨Z1925,(R (R Z5472 u91 91) u127 127),Z1925,Z1925⟩,⟨(R u117 Z2863 117),(R Z6363 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4331 u91 91),(R (R (R Z7440 u16 16) u80 80) u108 108),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5020 u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5588,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,(R (R Z6764 u16 16) u80 80),Z3231,Z3231⟩⟩,⟨⟨Z586,(R Z4551 u127 127),Z7540,Z586⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5140 u84 84),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5710,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3512,Z6875,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z845 65),(R Z4778 u114 114),(R Z7772 u108 108),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),(R Z5267 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2620,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2620,Z2620⟩,⟨Z3712,(R Z7032 u108 108),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37611 ok37611)
