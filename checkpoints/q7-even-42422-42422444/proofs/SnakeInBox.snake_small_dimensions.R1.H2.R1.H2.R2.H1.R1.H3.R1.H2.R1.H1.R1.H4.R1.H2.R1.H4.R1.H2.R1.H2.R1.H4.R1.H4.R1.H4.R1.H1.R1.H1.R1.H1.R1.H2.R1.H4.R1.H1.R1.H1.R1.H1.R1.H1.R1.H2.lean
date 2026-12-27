import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 972852292208951304) (lf 57349)) (node (lf 1035927981061849222) (lf 8486511163792654336024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 9371927874227233570870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 16845832214) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 110510650499205) (lf 1138728) (lf 7010528444612839030810) (lf 110510650499205)) (node (lf 35737416622125) (lf 1026932871938015272) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 1103489671851704356) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 105562176487482) (lf 855785096081817648) (lf 1204243)) (node (lf 69823216705591) (lf 8486421102795223040044) (lf 69823216705591) (lf 69823216705591)) (node (lf 52233044189259) (lf 1144026463994724428) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 1130522266477199422) (lf 3252619) (lf 3252619))) (node (node (lf 120958896783500) (lf 1117015862219309152) (lf 120958896783500) (lf 120958896783500)) (node (lf 125907840344261) (lf 13691076684) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800657) (lf 1103490769484300296) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 855758700152094728) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335429) (lf 3285391) (lf 81369229344788) (lf 1335429)) (node (lf 58827831877675) (lf 12885426216) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 105560230330426) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1103472078994309146) (lf 17114718439) (lf 17114718439))) (node (node (lf 1663115) (lf 11543863340) (lf 108857020432416) (lf 1663115)) (node (lf 1466419) (lf 1144037459110920232) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1144019866924957760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 138001058676774) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295441557) (lf 139647305891898) (lf 1071965575314260038) (lf 14295441557)) (node (lf 1144019871287591070) (lf 9371972904725949218860) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9224371956933029675162) (lf 1008926170412744794) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 1130522267282505802) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 918817891967893528) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 126458870415456) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 999883785980035094) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 1008906378532012072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1026940568519524410) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 1130522264061280282) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 13422911560) (lf 1071957877390688292) (lf 647199)) (node (lf 855785096552530086) (lf 125355869110316) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332287332425) (lf 9371927884122838220872) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105565) (lf 1130514568553513002) (lf 2105565) (lf 2105565))) (node (node (lf 18143619751945) (lf 1144019866924613643) (lf 8781560015069509140550) (lf 18143619751945)) (node (lf 1153027620231151800) (lf 13690830906) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305037) (lf 9371981942711529554020) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 666607513789169672) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 119856968712216) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 134700106694676) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8191120055436793167880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 819738704125280280) (lf 122058139484182) (lf 13221798021)) (node (lf 4228243499) (lf 1026926274868150312) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 136347495776314) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 138002265882656) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 999900283486847014) (lf 7600842271574581133446)) (node (lf 34638576115755) (lf 8043645201829859950636) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 8412670172889455689804) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106302) (lf 134703463465030) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707987) (lf 1026932874287022156) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 12885770304) (lf 15235375299) (lf 15235375299)) (node (lf 15101321423) (lf 1130488177992351752) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 74772159578120) (lf 3326241) (lf 3326241))) (node (node (lf 1026915284114751620) (lf 8265042148516679974936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286921) (lf 9150449851752004452406) (lf 5973286921) (lf 5973286921)) (node (lf 1108016365720617126) (lf 134700107169812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473749) (lf 855758701360300040) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 6125012663782550487052) (lf 548869)) (node (lf 22542605918217) (lf 9371972893730832941080) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 8486529194683838267446) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 138001863180310) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379382255801213173892) (lf 105562176487464) (lf 747687700647411744) (lf 7379382255801213173892)) (node (lf 91880723694654925561987088) (lf 1008922871206674472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632852) (lf 9150566950839874437184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1103492970386636836) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 109960491499578) (lf 891817192172601406) (lf 10403094675)) (node (lf 96114251527134608588390430) (lf 8043735273822407524396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909905947) (lf 8412724220483030745172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 134703328395332) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 1144039659006836836) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 123159530176596) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517664) (lf 137997836746760) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 999873890375434248) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3359091) (lf 101165002129428) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 14630469672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1035937872303685690) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 1103475377529241626) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 864785695783780396) (lf 747687703466000420) (lf 81000834017446539126980612)) (node (lf 100067571941522) (lf 126450951569448) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967054535) (lf 8265060189303468556360) (lf 14967054535) (lf 14967054535)) (node (lf 1040507) (lf 1130514568285077542) (lf 1040507) (lf 1040507))) (node (node (lf 30238247673875) (lf 918839886428602432) (lf 122058139484240) (lf 30238247673875)) (node (lf 35738356162593) (lf 1116987273641803820) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810525) (lf 9371981937213971415130) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 138003608223824) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 1035911484024356888) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 126459138850916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 1130496974353940492) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 7305658325498614562824) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 5368971286) (lf 2483200005)) (node (lf 103915728511141) (lf 1144014369366392872) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 1144034160575987770) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 137999715434528) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 14630838362) (lf 828755801064947750) (lf 1302673)) (node (lf 1107989974287311014) (lf 819749694074175532) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48933972287513) (lf 9150593976835685220424) (lf 48933972287513) (lf 48933972287513)) (node (lf 1810621) (lf 1130525563669954602) (lf 1810621) (lf 1810621))) (node (node (lf 101715094446217) (lf 981894679258415176) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 15301640250) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 9372063008604333998182) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 7305577260705321746440) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 10201415704) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1035927976698921014) (lf 5973286983) (lf 5973286983)) (node (lf 61029808136231) (lf 137998641659924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 792708306576998408) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 900803497418096664) (lf 999903577189629974) (lf 581639)) (node (lf 7449600047) (lf 1144019866924613672) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632368042000) (lf 8043681241621995257920) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 991349) (lf 138003205521440) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 100064886734902) (lf 855775194034716710) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 864785693569187884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564270233) (lf 8265123241897275113548) (lf 14564270233) (lf 14564270233)) (node (lf 17249067233) (lf 16443179088) (lf 17249067233) (lf 17249067233))) (node (node (lf 85232590957989897410068490) (lf 1117004867103031372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 119860189937736) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587355) (lf 1130493675550572552) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 6272586614173472079880) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 9150485864056349065240) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 8412616117599299239990) (lf 119310502109321) (lf 119310502109321)) (node (lf 6913040425) (lf 134700509380630) (lf 6913040425) (lf 6913040425)) (node (lf 3227993) (lf 7305793433487435923464) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 882806691430170636) (lf 548875)) (node (lf 2751782921) (lf 900814488306286632) (lf 2751782921) (lf 2751782921)) (node (lf 981897982156300426) (lf 1144014369366818870) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315497005) (lf 16844980246) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 123154362794024) (lf 792724797103849504) (lf 1138699)) (node (lf 106114751783085) (lf 1144030862041055272) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 9371954901322555981888) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1103500666968145956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 119856096297018) (lf 999903583229689918) (lf 14161240211)) (node (lf 140200686117047) (lf 9150539918246993887276) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608357357961242) (lf 8486529211176512684116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1144040758518464614) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 136353669906516) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709958095064) (lf 1130525561388253192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391803) (lf 828752500516749320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3408249) (lf 999880487445200916) (lf 1597579)) (node (lf 94569476931722) (lf 868392) (lf 94569476931722) (lf 94569476931722)) (node (lf 120960038027404) (lf 981896874993221690) (lf 120960038027404) (lf 120960038027404)) (node (lf 17181819056) (lf 138001058578458) (lf 17181819056) (lf 17181819056))) (node (node (lf 112711552868493) (lf 1008900883859898412) (lf 828759099465662500) (lf 112711552868493)) (node (lf 65425170161703) (lf 139646433312808) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577716423) (lf 8265096218100487585864) (lf 16577716423) (lf 16577716423)) (node (lf 2089211) (lf 1130525563401519142) (lf 2089211) (lf 2089211))) (node (node (lf 10256632915856606773254) (lf 1026926277217255488) (lf 7969876249829001691198) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 109963377180726) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321749) (lf 1026943867457142880) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 1130534363252768862) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919787536) (lf 7379472332187444281368) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503794375) (lf 15435907174) (lf 15503794375) (lf 15503794375)) (node (lf 6778806341) (lf 1130512367516958732) (lf 6778806341) (lf 6778806341)) (node (lf 3227973) (lf 8191102041038283653128) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 882795691481792534) (lf 10000343173)) (node (lf 846771849111306380) (lf 125351036928040) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 1117015860944044090) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 138000118136864) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 15301927012) (lf 828759099599880230) (lf 1433739)) (node (lf 136901614297241) (lf 819749697295401004) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769369) (lf 9150611991234194735176) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 1130514568956166192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101165338624136) (lf 1035937874786959432) (lf 101165338624136) (lf 101165338624136)) (node (lf 13356277955) (lf 17046683706) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 138003608412254) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 74768938352648) (lf 3277083) (lf 3277083))) (node (node (lf 10773096719422698307588) (lf 8486322012608304431128) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416069) (lf 7379562420672666271798) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941383) (lf 1130494775867523092) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 909828288926007304) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 999907975236206614) (lf 1122313)) (node (lf 16040468655) (lf 1026930672914726952) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 9371846814931498893376) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 1130494776941264932) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 918834388870463542) (lf 8781559997477323096102) (lf 5435957257)) (node (lf 1548461) (lf 7822320301741961707564) (lf 1548461) (lf 1548461)) (node (lf 123709622493337) (lf 1008918473831350348) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249018049) (lf 134705074077790) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 1117009264881107028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115943860034904068) (lf 13422641224) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114587343) (lf 1130496974085505032) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 7453178234893030866952) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 9371864807339775852568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 8486421108292781178934) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121000009) (lf 134701180551190) (lf 8121000009) (lf 8121000009)) (node (lf 3440987) (lf 8781532959386884407304) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 855760900383555596) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 1116987273641295912) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 981890277923356730) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 138003608223766) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 614411) (lf 136348502523944) (lf 104465953177632) (lf 614411)) (node (lf 12953460909) (lf 1144034160575987752) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1035933474525855808) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 1130534359360454692) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10268876947) (lf 126453166161978) (lf 972885284000301124) (lf 10268876947)) (node (lf 140200551833759) (lf 1008900881645305900) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 9150621005030519259220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 1103500669249847366) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 139647305891946) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 126458467762266) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589652184) (lf 137998104707084) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211583) (lf 738665111048454152) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 999900282278887444) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 864791188308672552) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465227) (lf 1117004865827602490) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 1130512368456482842) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 1105978) (lf 7453277329477995986980) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 112161729380396) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254427451590) (lf 9150539933640156676168) (lf 135254427451590) (lf 135254427451590)) (node (lf 2105595) (lf 138001058709546) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 105560230330375) (lf 8191246189211708604484) (lf 48929945346069)) (node (lf 106115557171377) (lf 126456051843126) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853205) (lf 9371981940512506298464) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 6272523563778688778248) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 105563317338136) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 17046683754) (lf 1646665) (lf 1646665)) (node (lf 134155788370116) (lf 1103500665357533196) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211591) (lf 7231889363602151653384) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 136348770959367) (lf 101166881308694) (lf 11074117765)) (node (lf 3288719399) (lf 139646432919592) (lf 3288719399) (lf 3288719399)) (node (lf 1071978770998051014) (lf 1144039658134208570) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023603) (lf 134702925594656) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 15436177510) (lf 891813892429758502) (lf 1695879)) (node (lf 1116998273120780440) (lf 1008900880973905964) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272277) (lf 1117002666804592712) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 1130534360165761072) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118759605084296) (lf 1117002668079775816) (lf 118759605084296) (lf 118759605084296)) (node (lf 13624729795) (lf 119859653066816) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668928030) (lf 1130484879457419272) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 855758700152012808) (lf 3211553) (lf 3211553))) (node (node (lf 94569074278532) (lf 864774698452910104) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899512329) (lf 8265006136212335362102) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720846534) (lf 1130507970007253012) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342673) (lf 1071957875511640072) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279532273688) (lf 7010510430214329516058) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 1144024264971190312) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 918839884214009920) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 134702523777060) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 100064887128118) (lf 972878685991010346) (lf 9731940489)) (node (lf 69823350956091) (lf 9150485875051465343020) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622395033) (lf 1026932872340865100) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162371) (lf 1130512370872401982) (lf 3162371) (lf 3162371))) (node (node (lf 14832279693) (lf 1117012563684425818) (lf 14832279693) (lf 14832279693)) (node (lf 117111747289283) (lf 119860458373196) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051153) (lf 1103486371437723656) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391789) (lf 747672307484590088) (lf 3391789) (lf 3391789))) (node (node (lf 127005875298467) (lf 9371900836136794882072) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 8486457137089800208438) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843396739112) (lf 134701583253526) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3244383) (lf 8191246156226359771144) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 999873890375827464) (lf 90117)) (node (lf 1035927981531652230) (lf 1008889886529028120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 8412724203990356328502) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 134702925594646) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 110511187370117) (lf 100064618266664) (lf 855785094605422618) (lf 110511187370117)) (node (lf 35737416622121) (lf 1035940071326973992) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 9371900858127027437632) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 1130511269615927332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 105557411708939) (lf 972878686393663536) (lf 1543675923)) (node (lf 69823216705583) (lf 918828889097732140) (lf 69823216705583) (lf 69823216705583)) (node (lf 52233044189211) (lf 9372062994310682837068) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 990895282450497676) (lf 1035953267949748324) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 112713432342661) (lf 136353133035596) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332555735073) (lf 1130512367248523272) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244337) (lf 891787497707929608) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3309935) (lf 972858889278242836) (lf 1597573)) (node (lf 58827831894059) (lf 13422362664) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 1116998268757737530) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 1130493676758532122) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 819749699509993516) (lf 6494001601647080685604) (lf 1155085)) (node (lf 3959873587) (lf 1035953265466703912) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 9372062987713613070400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812229816) (lf 1130507971215212582) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108257235077) (lf 900825483422728199) (lf 111063023091786) (lf 117108257235077)) (node (lf 9371810785588483047582) (lf 1035922479409578028) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 1130525565817438282) (lf 3260685) (lf 3260685))) (node (node (lf 122058542669978) (lf 954846689523728408) (lf 122058542669978) (lf 122058542669978)) (node (lf 98531217785703672605851654) (lf 15033253984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 828753600028393480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 91262015504406) (lf 1409392645)) (node (lf 97318390292645) (lf 1035927976698888232) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1035947767908483130) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130525562596212762) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 13691347020) (lf 7969849213937586257956) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 11543593004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 8412724213885960978504) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105533) (lf 138000118448170) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233365) (lf 918844284206678088) (lf 972886377069412422) (lf 48930482233365)) (node (lf 1153027620231151792) (lf 14227767354) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843421) (lf 1117018059967381604) (lf 1843421) (lf 1843421)) (node (lf 3227927) (lf 6124985639985762959368) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 981884780365168694) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 137998641578004) (lf 7449927751) (lf 7449927751)) (node (lf 3195211) (lf 828759097586614280) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 83571943882776) (lf 130854232637462) (lf 73735)) (node (lf 7449468971) (lf 1035933474257109032) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 139646433312826) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 16442327072) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 17046757502) (lf 1071957877524906022) (lf 1187857)) (node (lf 34638576050203) (lf 8265006130714777223212) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 8486457149184428113996) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099733975230) (lf 138001998348358) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404224882845061103626) (lf 1035940073810214988) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8338874188302428700867) (lf 136352327729216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 134699301470216) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 972852292208476168) (lf 3195173) (lf 3195173))) (node (node (lf 125355869642884) (lf 8412616101106624823320) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125765) (lf 7527172402059630149686) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870067985174806694) (lf 137998642053140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7969849198544423469064) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 6493992581253686394892) (lf 155655)) (node (lf 2751782949) (lf 1143997876692402200) (lf 2751782949) (lf 2751782949)) (node (lf 120410282221763) (lf 1026920777712959542) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 138001997414422) (lf 7315742765) (lf 7315742765))) (node (node (lf 900799099506311300) (lf 109960223064104) (lf 792723697592205344) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 1026937269984591912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 9371927879724791709760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089207) (lf 1130514568150859812) (lf 2089207) (lf 2089207))) (node (node (lf 12013707411) (lf 112159514787898) (lf 909831590682116158) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 8265096202707324796972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909840411) (lf 8486511196778003169364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 138001863278660) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 126453166194790) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 125358553464916) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738332016672) (lf 1103500665089097736) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424567) (lf 1071931485487104008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3424627) (lf 891794094777696276) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 15033172008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 109958276907066) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712428351662) (lf 1130496975293464602) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887797121270329483274) (lf 900814492534374444) (lf 8191102056431446442020) (lf 9887797121270329483274)) (node (lf 1499191) (lf 1117019159478976552) (lf 1499191) (lf 1499191)) (node (lf 16577716441) (lf 918844282260521032) (lf 16577716441) (lf 16577716441)) (node (lf 1007723) (lf 137999850012710) (lf 1007723) (lf 1007723))) (node (node (lf 84022336846697872777953286) (lf 954868683447631936) (lf 130854232637520) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 1144008871808679980) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1144034160576118874) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 138004682096720) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808763408) (lf 83569997578264) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512067) (lf 15301689444) (lf 13490512067) (lf 13490512067)) (node (lf 15504007331) (lf 134702523580428) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 7453232278088559411208) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 118753161642006) (lf 4630683653)) (node (lf 97318390243469) (lf 105557411708968) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1026943867054456890) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 134701314785312) (lf 2056437) (lf 2056437))) (node (node (lf 1433745) (lf 14630871130) (lf 7010528451209908797478) (lf 1433745)) (node (lf 1107989974220161190) (lf 7084369473998944649260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 9371954905720602493000) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058959936684220) (lf 1130534359763107882) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 119307280490633) (lf 1008916276754251848) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 15435874362) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1144050653250650218) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 666607517010395144) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 136349643374616) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 100062672142390) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 1103472078591655956) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 8191147077034557440008) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 918817895927611416) (lf 891820483057057814) (lf 1122439)) (node (lf 11879702699) (lf 918844280247222312) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 138003608223776) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 864791193073483830) (lf 8191210143922015158310) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 9150449846254446313516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711884953) (lf 9150566957436944203852) (lf 16711884953) (lf 16711884953)) (node (lf 17249067201) (lf 16845832272) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579283) (lf 981901276328181844) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 123158724870216) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070879) (lf 1103473177297993736) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 7010456377123196321800) (lf 3227943) (lf 3227943))) (node (node (lf 56628540153895) (lf 9371846792941266337816) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 9371846809433940754486) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121016393) (lf 137999044263958) (lf 8121016393) (lf 8121016393)) (node (lf 3342681) (lf 7453367386077380771848) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 909828289194442764) (lf 286739)) (node (lf 26940786647049) (lf 918828887084204072) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 9372062982216054931510) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 134704670638102) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 125353654517800) (lf 101166210138144) (lf 106507)) (node (lf 11879702701) (lf 1008926169741606952) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 8486529200181396406336) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023607) (lf 1103503965503078436) (lf 2023607) (lf 2023607))) (node (node (lf 945853788618653843) (lf 123154631229498) (lf 1071961177267748926) (lf 945853788618653843)) (node (lf 140200686117039) (lf 8265123224305089069100) (lf 140200686117039) (lf 140200686117039)) (node (lf 104576584816600607743361050) (lf 1026937270387376212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 1130514570432561222) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 136348502524010) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 139652204838996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 1103512759717183496) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440955) (lf 7010501413119470108680) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3424633) (lf 828753600833699860) (lf 1335443)) (node (lf 95668988559498) (lf 16643981352) (lf 95668988559498) (lf 95668988559498)) (node (lf 990904631520952460) (lf 1008918473160097850) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1949872) (lf 1103486372645683226) (lf 1949872) (lf 1949872))) (node (node (lf 11610988677) (lf 94567328989228) (lf 7010555471708161441828) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 1144050653250650152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568621060294) (lf 8412670170690432434248) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2056411) (lf 1130534359494672422) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 1026926277485690944) (lf 891817185193279550) (lf 1253401)) (node (lf 106115691421881) (lf 116560447045686) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321741) (lf 9150612004428334268512) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 630578716099051528) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 7822194189957278826520) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 136354877866086) (lf 15503777987) (lf 15503777987)) (node (lf 6778560549) (lf 1103492968776024076) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 8781397851398063046664) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 101166210138134) (lf 11074084997)) (node (lf 846773498580074636) (lf 126450682773544) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 1144037459110920250) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 138000520839200) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 15301959780) (lf 8191147093527231856678) (lf 1695883)) (node (lf 136902151184537) (lf 9371765739143089799212) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 9371972920119112007752) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902529118) (lf 138000521101360) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118757524668552) (lf 109960223342664) (lf 118757524668552) (lf 118757524668552)) (node (lf 13624713411) (lf 109964048269376) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 1103458883646619656) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 747672307484508168) (lf 3293467) (lf 3293467))) (node (node (lf 88255274378863047984037892) (lf 83569997725720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 1103475377126588436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 101164197216264) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666230281) (lf 1026904286984699928) (lf 6493992588950267789338) (lf 22541666230281)) (node (lf 11745452199) (lf 1035937872303685672) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8043699256020504772672) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 1103475378200330276) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 981884783653765174) (lf 7453277332776530870314) (lf 3288604689)) (node (lf 1564735) (lf 8412616112101741101100) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 9150593979034708475980) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105569) (lf 138003608961118) (lf 2105569) (lf 2105569))) (node (node (lf 10403094669) (lf 1117009265149542484) (lf 10403094669) (lf 10403094669)) (node (lf 112713432342723) (lf 136352864600136) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587295) (lf 1130500272620437512) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 693629114774667272) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120682653817520134) (lf 8265096191712208519192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760746303624) (lf 9150503894947532996662) (lf 118760746303624) (lf 118760746303624)) (node (lf 8120999977) (lf 137999715434518) (lf 8120999977) (lf 8120999977)) (node (lf 3490139) (lf 7453376393276635529224) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 81366008119316) (lf 1106053)) (node (lf 1400875) (lf 1144008871808172072) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1008911876090232890) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291503) (lf 138004682096662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155211) (lf 136348770959400) (lf 118759604551712) (lf 1155211)) (node (lf 11879686289) (lf 1026943867054456872) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 9150620994035402981440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 1130496976098770982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108257235091) (lf 9329000506) (lf 108863999836230) (lf 117108257235091)) (node (lf 864796144030826654) (lf 9150593961442522431532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 9371981933915436531796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 1130525565549002822) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144050654123114616) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 14630600794) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 1130488178260787212) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8191093033839028895752) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1071957876316946452) (lf 872488965)) (node (lf 24741897609229) (lf 918834384642424872) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1117009263874179130) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 1130514567479771162) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 1138746) (lf 855785095276511268) (lf 647185)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830153926) (lf 9371900862525073948744) (lf 135254830153926) (lf 135254830153926)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 972885277557784644) (lf 18143619768329)) (node (lf 141300197695665) (lf 12214681654) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853197) (lf 1117015860944126048) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 7010393326728413020168) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 109961363914776) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 139654620758136) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155788370084) (lf 1103503963892465676) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227975) (lf 7305676339897124077576) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 83571943735320) (lf 104465953177622) (lf 13221601413)) (node (lf 4228259887) (lf 900825483422728232) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 126450951569466) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056419) (lf 138001460477984) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 1106026) (lf 909828290939273254) (lf 1433759)) (node (lf 136351858475160) (lf 1035922479140782124) (lf 136351858475160) (lf 136351858475160)) (node (lf 14564368585) (lf 9372062992111659581512) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 134702926594110) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269787) (lf 1144024265575612488) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 123158187999296) (lf 14161600707) (lf 14161600707)) (node (lf 12913288357382577569822) (lf 134699301388296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 882780298318888968) (lf 3244321) (lf 3244321))) (node (node (lf 125355869642914) (lf 7527172385566955733016) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973352521) (lf 8412580088802280210486) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365720846502) (lf 1103490770289606676) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 7231979435594699227144) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 1143997877296545816) (lf 7305658335394219212826) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 954875276826345512) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 9150503900445091135552) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 138001058660388) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 999900283755282474) (lf 11879456909)) (node (lf 35738356211759) (lf 9371846803936382615596) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903761928345) (lf 9150611993433217990732) (lf 136903761928345) (lf 136903761928345)) (node (lf 3187075) (lf 1130514569895690302) (lf 3187075) (lf 3187075))) (node (node (lf 103364428988556) (lf 1144034161180262490) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840311491) (lf 123158993305676) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 1130507969201946632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 765686706262507528) (lf 3457325) (lf 3457325))) (node (node (lf 127005875364007) (lf 981868288764755992) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 9371900852629469298742) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 138000118136854) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 8781541966586139164680) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8191327221019652587528) (lf 155653)) (node (lf 8486322024707295297670) (lf 9150593950447406153752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8486511180285328752694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 138001460477974) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 110511187435657) (lf 3892641799) (lf 7453340374375221149722) (lf 110511187435657)) (node (lf 35737416605737) (lf 1117004865827602472) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 8265123235300205346880) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040055) (lf 1103490771363348516) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 105562444922938) (lf 891809488611885104) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 9150503889449974857772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 51133398212635) (lf 8265123246295321624660) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 120958896734348) (lf 1117018060974129252) (lf 120958896734348) (lf 120958896734348)) (node (lf 125908377215173) (lf 139651667968076) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 1130514566271811592) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260721) (lf 74772159660040) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1138823) (lf 3342703) (lf 999880487445118996) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 13690830888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 1144019866924613690) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1103473178505953306) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 94561892663303) (lf 828753601907441700) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 1117018059967332392) (lf 12282388643) (lf 12282388643)) (node (lf 14967054547) (lf 7822338331533634011208) (lf 14967054547) (lf 14967054547)) (node (lf 1121531563521802424) (lf 1130511269750145062) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408773) (lf 900825487650652224) (lf 972888582535184458) (lf 14295408773)) (node (lf 1144019320927797406) (lf 9150620983040286703660) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224362949183415074970) (lf 9371954915616207143002) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 1130534361910591562) (lf 3293453) (lf 3293453))) (node (node (lf 53328528793625) (lf 1008889885857480728) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736542807803314182) (lf 136354475212896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 1103473177566429196) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 7010510420318724866056) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 12348293142) (lf 2483134469)) (node (lf 97318390292621) (lf 100062672109608) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 119853881704506) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1130534358689366042) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 14228185172) (lf 8191327236412815376420) (lf 1187979)) (node (lf 1107989974287311026) (lf 136350985551916) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332287332377) (lf 8486511190180933402696) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 1103500667370799146) (lf 2007261) (lf 2007261))) (node (node (lf 48929945329673) (lf 918844284475113544) (lf 999907975236288582) (lf 48929945329673)) (node (lf 1153027620231119024) (lf 14630469690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 1144039658134257764) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 828743704423596040) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 125354526933016) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1008906378532044854) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 1130488178797658132) (lf 7449927719) (lf 7449927719)) (node (lf 3293515) (lf 7010555456314998652936) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 864774695634010119) (lf 909831583300042774) (lf 188423)) (node (lf 4228243495) (lf 105560230330408) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 1144050653250650170) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 16844980256) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 17046790270) (lf 7305766428382346068006) (lf 1140957193)) (node (lf 32439015923739) (lf 8412580083304722071596) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272217) (lf 9150539935839179931724) (lf 15101272217) (lf 15101272217)) (node (lf 17249067257) (lf 134703731900490) (lf 17249067257) (lf 17249067257))) (node (node (lf 10404368998033136959498) (lf 112159515033676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 139650862661696) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 137997836353544) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 999873890375352328) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 8486403077401597247512) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8043681236124437119030) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121016421) (lf 1103500665894404116) (lf 8121016421) (lf 8121016421)) (node (lf 3539285) (lf 8191210127429340741640) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 828753600296828940) (lf 155659)) (node (lf 26940786663433) (lf 11543085096) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 9371972910223507357750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 134703730999318) (lf 7315693645) (lf 7315693645))) (node (node (lf 900803497552822404) (lf 109960491499560) (lf 101166075904032) (lf 900803497552822404)) (node (lf 11215908654132681342992) (lf 1035944469373550632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 8486511185782886891584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783927) (lf 134701180911652) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 116557561364538) (lf 104465953325118) (lf 14161191059)) (node (lf 106115691372719) (lf 8412670155297269645356) (lf 106115691372719) (lf 106115691372719)) (node (lf 50033349713947) (lf 9150593983432754987092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 1103500669115629636) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 126458065109076) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944727638820388896) (lf 1130522262853320712) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522871) (lf 6125057697579801018376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3252619) (lf 81369229426708) (lf 1204363)) (node (lf 783720904639398026) (lf 15301640232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960038027460) (lf 1117002666804314170) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248936113) (lf 1130500273828397082) (lf 17248936113) (lf 17248936113))) (node (node (lf 11611021453) (lf 954857688331354156) (lf 8781397866791225835556) (lf 11611021453)) (node (lf 34638307680295) (lf 1144040757645852712) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577667271) (lf 9150503904843137646664) (lf 16577667271) (lf 16577667271)) (node (lf 1007707) (lf 1103500667102363686) (lf 1007707) (lf 1007707))) (node (node (lf 10256524826167014998022) (lf 981890281211904064) (lf 999917876880851032) (lf 10256524826167014998022)) (node (lf 175926223028256) (lf 9372062976718496792620) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241869909) (lf 9372063002007264231514) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 1103503968992739416) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884619280) (lf 94568200896536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893181639) (lf 136354743648356) (lf 13893181639) (lf 13893181639)) (node (lf 1035953273856082082) (lf 1130507969470382092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 747672310303211528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 122052099178518) (lf 4630814725)) (node (lf 846773498580123812) (lf 109955995090984) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 1035951066443415610) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 137999849668640) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 15033491552) (lf 7453250308979743342630) (lf 1695889)) (node (lf 106115288719513) (lf 7379517379178834346028) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769417) (lf 8486529204579442917448) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 1130507971886301232) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007061) (lf 1026930675263766600) (lf 119309428007061) (lf 119309428007061)) (node (lf 5033730115) (lf 868410) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 137997837049864) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 7969660047360073564168) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 1116992771199549494) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526567) (lf 1130493676355878932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 855785093397463048) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 954846692946640920) (lf 107757508788246) (lf 1368199)) (node (lf 11879702695) (lf 954873077803057192) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8412616123096857378880) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 138004682096672) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 864791188308672523) (lf 7453376409769309945894) (lf 2214731785)) (node (lf 12953559213) (lf 9371810775139363586092) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 9371927886321861476428) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105593) (lf 134704671424600) (lf 2105593) (lf 2105593))) (node (node (lf 14698143899) (lf 1008922873824018516) (lf 14698143899) (lf 14698143899)) (node (lf 55531042086981) (lf 125357748158536) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612367) (lf 1130494775062216712) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 7231817306008113594376) (lf 3260711) (lf 3260711))) (node (node (lf 56628540203047) (lf 8412634115505134338072) (lf 56628540203047) (lf 56628540203047)) (node (lf 972888033719779464) (lf 8265060179407863906358) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121016361) (lf 16441933846) (lf 8121016361) (lf 8121016361)) (node (lf 3359067) (lf 882780299124572168) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 101164465651724) (lf 548883)) (node (lf 3288670245) (lf 1008900880973791272) (lf 3288670245) (lf 3288670245)) (node (lf 981897982089117834) (lf 900825483422728250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 138003205521430) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 221195) (lf 126453166161960) (lf 855775192826560544) (lf 221195)) (node (lf 12953460911) (lf 1035947767908483112) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 1026926275271098432) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 125351036928007) (lf 909834889216999492) (lf 1220629)) (node (lf 140200686117023) (lf 9150566939844758159404) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610379350219) (lf 9150611997831264501844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 134703462613062) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 136348770959466) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 123159932829786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589668572) (lf 1130534357481406472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473723) (lf 7231862342004387381256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8191102047635353419796) (lf 1597587)) (node (lf 1417261) (lf 17046683688) (lf 1417261) (lf 1417261)) (node (lf 120960037978252) (lf 1035940071326974010) (lf 120960037978252) (lf 120960037978252)) (node (lf 17181819056) (lf 1130507970409906202) (lf 17181819056) (lf 17181819056))) (node (node (lf 13758472325) (lf 1116987274916986924) (lf 7231916400593078714404) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 11543199788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060287918278) (lf 8486457146985404858440) (lf 122060287918278) (lf 122060287918278)) (node (lf 893021) (lf 1130500274902138922) (lf 893021) (lf 893021))) (node (node (lf 18143619768341) (lf 1035933476472012864) (lf 891820483728162884) (lf 18143619768341)) (node (lf 106115691389105) (lf 123157516910646) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 9371972933313251541088) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 5682227753418909384712) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 100065759117336) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 139653412798566) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 134699570298892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 828755799051681800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 91264834125846) (lf 13221568645)) (node (lf 1433647) (lf 7114014760) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1035953265466703930) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 16443179040) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 15436144742) (lf 855785095410728998) (lf 1302663)) (node (lf 105565532897432) (lf 864785690750566444) (lf 105565532897432) (lf 105565532897432)) (node (lf 12691792317210304249880) (lf 9150620998433449492552) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 1130522265537675312) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118759605084308) (lf 109960491778120) (lf 118759605084308) (lf 118759605084308)) (node (lf 14161584323) (lf 112163071557696) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 1130480481410842632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 765686706262425608) (lf 3326235) (lf 3326235))) (node (node (lf 125905692565667) (lf 1143997876692008984) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 7822284278442500816950) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1130496974890811412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 972878683709308936) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40134926082057) (lf 1035911486239457304) (lf 6272640667264605274138) (lf 40134926082057)) (node (lf 12819226795) (lf 109958276907048) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 8265060184905422045248) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1130496975964553252) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 855785095679164458) (lf 5436088337)) (node (lf 35738356244535) (lf 8486403088396713525292) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311307448473) (lf 9371954907919625748556) (lf 119311307448473) (lf 119311307448473)) (node (lf 2105537) (lf 134706147819630) (lf 2105537) (lf 2105537))) (node (node (lf 12684845197) (lf 1008926172627337306) (lf 12684845197) (lf 12684845197)) (node (lf 117111478853827) (lf 139651399532616) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918371161129118) (lf 134702523547656) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 8191047997842755108872) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120685952419553286) (lf 8486457120597125791768) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760746287240) (lf 9371864823832450269238) (lf 118760746287240) (lf 118760746287240)) (node (lf 6778593321) (lf 134701314785302) (lf 6778593321) (lf 6778593321)) (node (lf 3162463) (lf 891787498379329544) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 101165002047508) (lf 1138821)) (node (lf 58827026571307) (lf 12214255656) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 1026926274868150330) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 134700509429786) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 139647305891880) (lf 891820483057057824) (lf 1269899)) (node (lf 12953460881) (lf 1035951066443415592) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 9371981922920320254016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956054201) (lf 1130500274633703462) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14295408787) (lf 136348770959418) (lf 972886383511928902) (lf 14295408787)) (node (lf 1144019871287656622) (lf 1026915280154820652) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 120410684874907) (lf 1117009263874359380) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 1130534361642156102) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 10200875032) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 136354072559706) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 134699569905676) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8781388844198808289288) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 891794095449096212) (lf 1409359877)) (node (lf 26941055082509) (lf 954863182198259752) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1144030862041055290) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 137999044706330) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 12886040640) (lf 101166076264484) (lf 385035)) (node (lf 135802102669479) (lf 119858310889516) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 981894677043822664) (lf 135254830104774) (lf 135254830104774)) (node (lf 2056381) (lf 1130511270018580522) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233367) (lf 1116998270033264704) (lf 8191327254005001420868) (lf 48930482233367)) (node (lf 869299194305118384) (lf 136351656640566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810651) (lf 9372063005305799114848) (lf 1810651) (lf 1810651)) (node (lf 3326229) (lf 7305541231908302716936) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 112160387203096) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 900819985864540214) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099004218327990436) (lf 1130525561656688652) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 7453250292487068925960) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 111063023042582) (lf 11074183301)) (node (lf 7449485359) (lf 981890277923356712) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1117019159478976570) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056403) (lf 134703328296992) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 1138794) (lf 101166210482214) (lf 1695903)) (node (lf 1116998273120780440) (lf 94565114003500) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711885013) (lf 8043735291414593568844) (lf 16711885013) (lf 16711885013)) (node (lf 140203773386943) (lf 138001461477438) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50029859659795) (lf 954875280517398604) (lf 50029859659795) (lf 50029859659795)) (node (lf 15235342531) (lf 125357211287616) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 137997836271624) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 891787497707847688) (lf 3277089) (lf 3277089))) (node (node (lf 1026915284114751620) (lf 7822320290746845429784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 8486367065097252634678) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 1130512368053829652) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391829) (lf 7305766411889671651336) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 94567328481320) (lf 7453232287984164061210) (lf 79791760605869319544422404)) (node (lf 16040583343) (lf 981896874993221672) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 9371864829330008408128) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 1103486373316771876) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 1116992772475125814) (lf 1071957877793341482) (lf 11879456905)) (node (lf 69823350956087) (lf 8265060173910305767468) (lf 69823350956087) (lf 69823350956087)) (node (lf 9150593986187708924056) (lf 1035940071595622476) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3195139) (lf 138001460625470) (lf 3195139) (lf 3195139))) (node (node (lf 120956615032972) (lf 1026943869403299936) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377182403) (lf 125358016593996) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 1103489669972656136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 792708304429383688) (lf 3522861) (lf 3522861))) (node (node (lf 819750800901554310) (lf 9371927857734559154200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 981884781439172662) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 138000520839190) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 909801896888844296) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 8781623031379431981064) (lf 286725)) (node (lf 26940786663461) (lf 8486529178191163850776) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 9371954895824997842998) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742821) (lf 134703328296982) (lf 7315742821) (lf 7315742821))) (node (node (lf 684626317392527492) (lf 9328607272) (lf 8191210137324945391642) (lf 684626317392527492)) (node (lf 35737416572945) (lf 1144026463994478632) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 8486484164185122619456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 1130512369127571492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 109960223064122) (lf 882809992917844030) (lf 1812127763)) (node (lf 96114251527134608856825886) (lf 9371864818334892130348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909905995) (lf 8412697198885266473044) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 1130512371275055172) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 119860995244116) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 134699301863432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 972852292208558088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3482023) (lf 747678904554356756) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 14227767336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 981894675969933370) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 1130494776270176282) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797105876965343236) (lf 94567328596012) (lf 7231871364596804927524) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 1144039658134208552) (lf 12282388627) (lf 12282388627)) (node (lf 14564352199) (lf 8043699260418551283784) (lf 14564352199) (lf 14564352199)) (node (lf 2056315) (lf 1130512369261789222) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 900825487919087680) (lf 118759604551760) (lf 954846693886673028)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 9224371956382669815962) (lf 1035947768177016922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 134704670638160) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293657) (lf 1026904284635398168) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 139653010145376) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 1130494775330652172) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 7231871349203642138632) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 108856349032470) (lf 4630618117)) (node (lf 95119232770189) (lf 1116992771199516712) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1117012562409111610) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 134701180551200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187975) (lf 14228217940) (lf 8781623046772594769956) (lf 1187975)) (node (lf 1107986675685277862) (lf 139649520484396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426865737) (lf 1008916274808094792) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 1130522265135022122) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233353) (lf 954873081225707592) (lf 8191327255104513048646) (lf 48930482233353)) (node (lf 1153027620096901296) (lf 15033172026) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1810645) (lf 1117019159479009382) (lf 1810645) (lf 1810645)) (node (lf 3293463) (lf 7231790284410349322248) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 126454038577176) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1026920777309962294) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 134700106776596) (lf 6912794663) (lf 6912794663)) (node (lf 3342667) (lf 7305703361494888349704) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 864774700399067160) (lf 104458973855766) (lf 319495)) (node (lf 7449468967) (lf 1116998268757737512) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 7822320312737077985344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 134704670638112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 100064618299446) (lf 7453340380972290916390) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 8486367059599694495788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885001) (lf 9371900864724097204300) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 138002266783818) (lf 2105599) (lf 2105599))) (node (node (lf 10404369013426501148682) (lf 1117004866834595916) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412161093) (lf 116561655005256) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1103472077786349576) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 6125012661583527231496) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546787) (lf 900803495471939608) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502125705) (lf 8265042165009354391606) (lf 119310502125705) (lf 119310502125705)) (node (lf 6913040457) (lf 1130525562193559572) (lf 6913040457) (lf 6913040457)) (node (lf 3178841) (lf 8781505937789120135176) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 855785093665898508) (lf 286731)) (node (lf 3288670247) (lf 819749693805658152) (lf 3288670247) (lf 3288670247)) (node (lf 927853687049044106) (lf 9371981917422762115126) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 138002265882646) (lf 7315693613) (lf 7315693613))) (node (node (lf 900803498022609030) (lf 112159514787880) (lf 882795691481792544) (lf 900803498022609030)) (node (lf 11215908654132681310224) (lf 1117009263874179112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 9150593972437638709312) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 137999715794980) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 119855827861562) (lf 972881985465417790) (lf 12013756563)) (node (lf 106115691372703) (lf 954857686116761644) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608357357961290) (lf 9371954912317672259668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 1130525565414785092) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 14227947604) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942040) (lf 1103503963624030216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 6493992579054663139336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3375481) (lf 972858889278324756) (lf 1335435)) (node (lf 95669055742090) (lf 15435874344) (lf 95669055742090) (lf 95669055742090)) (node (lf 112713499443340) (lf 1144024264971190330) (lf 112713499443340) (lf 112713499443340)) (node (lf 2097390) (lf 134702523695130) (lf 2097390) (lf 2097390))) (node (node (lf 13758505101) (lf 981879286095626284) (lf 6494019616045590200356) (lf 13758505101)) (node (lf 34638307581975) (lf 136347495776296) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 8043735289215570313288) (lf 14967005383) (lf 14967005383)) (node (lf 1007675) (lf 1130522264866586662) (lf 1007675) (lf 1007675))) (node (node (lf 10256632915856673923078) (lf 1008911878976176192) (lf 1071975470918910040) (lf 10256632915856673923078)) (node (lf 1441187619047604256) (lf 12214288438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869901) (lf 8486529217773582450784) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 1130534362850115672) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516225552) (lf 774702702684110872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486189767) (lf 139653278580836) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 1103489670241091596) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7969741112153366380552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 792723697592205334) (lf 9463472261)) (node (lf 846773498580123788) (lf 123151745237032) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972619) (lf 123152416636986) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 134701583253536) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 15033524320) (lf 8191120071929467584550) (lf 1302667)) (node (lf 136902151184567) (lf 8412535047308448284716) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 1026930673317609544) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975096895) (lf 1130512369932877872) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 119309428007049) (lf 1035937874518523976) (lf 119309428007049) (lf 119309428007049)) (node (lf 5033746499) (lf 16643981370) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 138002266234954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 8191020976244990836744) (lf 3244315) (lf 3244315))) (node (node (lf 55528357437477) (lf 819738698957897752) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 1144014369366425654) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 1103473178103300116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 891813890416492552) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 981868290710913048) (lf 108857020432406) (lf 1630343)) (node (lf 12819243183) (lf 1008916274136809512) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 9150485886046581620800) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 1103473179177041956) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 891803991053746214) (lf 3288473609)) (node (lf 1581245) (lf 7527172396562072010796) (lf 1581245) (lf 1581245)) (node (lf 136904298930389) (lf 8486511192379956658252) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018081) (lf 138003206307928) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 1008922874092453972) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 126457259802696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612319) (lf 1103475376321282056) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 7305604282303086018568) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 8486421091800106762264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514207752328) (lf 8412634131997808754742) (lf 110514207752328) (lf 110514207752328)) (node (lf 6912811049) (lf 16844587030) (lf 6912811049) (lf 6912811049)) (node (lf 3391835) (lf 7969876220142187741192) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3342697) (lf 972878683977744396) (lf 548899)) (node (lf 2751766537) (lf 1035922479140667432) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 954868679756480570) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 134705073340438) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 352267) (lf 9329000488) (lf 91264834125856) (lf 352267)) (node (lf 106114751766673) (lf 119853881704488) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 9371972915721065496640) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147481) (lf 1103512761596231716) (lf 8121147481) (lf 8121147481))) (node (node (lf 10182981044251920580612) (lf 125353654517818) (lf 107764488208452) (lf 10182981044251920580612)) (node (lf 140200551833775) (lf 8412724198492798189612) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245066955) (lf 9371972926716181774420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 138001997496390) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 139646433312779) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 125358956118106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668568) (lf 134699569823756) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522875) (lf 7305649318299359805448) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3506553) (lf 855785094202769428) (lf 1597603)) (node (lf 26941055131661) (lf 100059450884136) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 112157300195386) (lf 1695823) (lf 1695823)) (node (lf 2097328) (lf 1130511268944838682) (lf 2097328) (lf 2097328))) (node (node (lf 13758734477) (lf 12214919222) (lf 7305703376888051138596) (lf 13758734477)) (node (lf 105015777091763) (lf 105564659515436) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830153938) (lf 954873079279550536) (lf 135254830153938) (lf 135254830153938)) (node (lf 1711434936395595868) (lf 134702523826218) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13745439023113) (lf 1035933476740448320) (lf 7969885260326791331908) (lf 13745439023113)) (node (lf 141300197744825) (lf 125356540198966) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305051) (lf 9150621011627589025888) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 6124949611188743929864) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 10201022488) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 16643981418) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909316706469) (lf 137998105182220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 7010528434717234380808) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 999890383049900054) (lf 10000375941)) (node (lf 3288719403) (lf 136347495383080) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 125351439925306) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 16845832224) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 15435874315) (lf 882806693175001126) (lf 1433735)) (node (lf 136352328261814) (lf 900814488306401324) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987383320) (lf 9371981927318366765128) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902398014) (lf 1130525564072607792) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972878684850651272) (lf 1117002667811340360) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15235326147) (lf 116561118134336) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664121374) (lf 1103463281693196296) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 101164196741128) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565637) (lf 7379562404179991855128) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8043645207327418089526) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 134702523645972) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293521) (lf 999900281473581064) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79790579942186610048679940) (lf 83571944275992) (lf 828753601236353050) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 1117002666804314152) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 8486421113790339317824) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 1130500274499485732) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 1035927979182309430) (lf 909828291207708714) (lf 5436219409)) (node (lf 35738356244527) (lf 900814490588217388) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930377) (lf 8486529206778466173004) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 1130511271360757822) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684796045) (lf 1117012563415990362) (lf 12684796045) (lf 12684796045)) (node (lf 125907571876035) (lf 116561923440716) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 738665108095631368) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120685952352403462) (lf 9150539907251877609496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8412670160794827784246) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 137999849668630) (lf 8120770601) (lf 8120770601)) (node (lf 3211615) (lf 7969885227341442498568) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 891794094777614356) (lf 1204357)) (node (lf 58826892337187) (lf 475176) (lf 58826892337187) (lf 58826892337187)) (node (lf 59928551710789) (lf 1035933474257109050) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 137999044313114) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1400971) (lf 11543830572) (lf 107757508788256) (lf 1400971)) (node (lf 864788446912544912) (lf 1117015860944044072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 1116998268758081600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315284696) (lf 134702523793446) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268876933) (lf 139647037456442) (lf 999907981276201030) (lf 10268876933)) (node (lf 1144019871287656606) (lf 9150611975841031946284) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956933029675210) (lf 9372062998708729348180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 138002265931850) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 83566776352792) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 125359358771296) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 137998104789004) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 6272640657369000624136) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 855768595756695574) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 981884780365135912) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 1008926169741606970) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 1103500666297057306) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 13422878792) (lf 999900283352629284) (lf 385055)) (node (lf 105015642841255) (lf 123156845821996) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 9150566955237920948296) (lf 1777753) (lf 1777753)) (node (lf 2105589) (lf 1130512369530224682) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346057) (lf 1144019867529101376) (lf 8781623064364780814404) (lf 48929945346057)) (node (lf 9445602264933595545776) (lf 13422362682) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305045) (lf 9150621013826612281444) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 630578719991365640) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 116558433779736) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 918834384642457654) (lf 4899528773) (lf 4899528773)) (node (lf 134155788124324) (lf 1103512759985618956) (lf 134155788124324) (lf 134155788124324)) (node (lf 3293511) (lf 765686708812726280) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 10201686040) (lf 118759604551702) (lf 13221666949)) (node (lf 3154468903) (lf 1008911876090232872) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 1144040757645852730) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 138001997414432) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 16644104312) (lf 972878685722574886) (lf 1695919)) (node (lf 136352328261784) (lf 1144008871808286764) (lf 136352328261784) (lf 136352328261784)) (node (lf 14564368537) (lf 8265096220299510841420) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 134703329247300) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50031738740763) (lf 981896878281670732) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 126456722931776) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 1103466580228128776) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293473) (lf 909801896485765128) (lf 3293473) (lf 3293473))) (node (node (lf 125355399856260) (lf 8043681219631762702360) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416009) (lf 864791191127326774) (lf 5436416009) (lf 5436416009)) (node (lf 1108012517094375590) (lf 1130514567077117972) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424597) (lf 7453340364479616499720) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869320014209030) (lf 1105960) (lf 8191102050933888303130) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 1008918473160097832) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8265096213702441074752) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 1130507971080994852) (lf 8523800631) (lf 8523800631))) (node (node (lf 96766755176584) (lf 1144014369970962486) (lf 7453340383171314171946) (lf 96766755176584)) (node (lf 34638576148527) (lf 8412634126500250615852) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 1117004865827848268) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1103500668712976446) (lf 3227907) (lf 3227907))) (node (node (lf 120958896783508) (lf 1035951068658057312) (lf 120958896783508) (lf 120958896783508)) (node (lf 117111747322053) (lf 126457528238156) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 1130511267736879112) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 101164196823048) (lf 3178801) (lf 3178801))) (node (node (lf 1035923583015338118) (lf 8412724187497681911832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 9150566945342316298294) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 16443179030) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342687) (lf 8191264170624869285896) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p37570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf45e552f79df6111478252f3813a4bca97ac19d06494bce118822f0066036c8f452f1807600f46d681731bb14bbe151830105d14bb609d81371b912136427884d23b14bae71585fd1c7547d606491f4a2e745cc6b052e988ae15d2973c34f00314afe2238443257d4b962ea84bca5c7042491552e18376076296dc6b125b54b7e13f92dd8d7218da96dc325059a0c8296cce610316383a96bd2b11bd606246f752d59ca2062c6fd52d390761dc2968c27f24d94b3e07c80868e031acc760919f1d7d1bee033825d01861cb4380876b0e521bec3bf92cea4c7027c13a822f046608d40d99262a59f1ac490882ab063a0c9c147528581864a1490852cd8eb64b2e4168714a5931acc6c2919f1b054836033820d24194b1e1559280a58b019409652c3827606aa960c6b3088a112495fcea9233e3a9a940c06525014ae6080810725714af607b80c2a577213c3c752b9a456389a95bc0dd06494ad6359919f1e2d4ace07980ef1ac94ac60c581911c3d483601e8076a2bf3aa42e48f12905320f438f470fa41a0a2a323c6470d6e457c41446d78e1e1b5a957c6690e1e47623b4c769255b20f43b95285a50a1daa955c067252d4aa60c480c3014e4a9e394883b0e394a9602d80b8a547013c02881828e0f1f0406187070e651c163b3876f0df61c1438887bf24f94a8639680c2a53f030c394872d0df61c0438887bb24fb49f403d529d81860e8c396929b905a1eea94cc1b304654a5e0dc81f0a52b0d3c1d45293806608ca948d19f1e354a3e04380511ba94a3603b800502554a2e043805100a63732944c051010d4a0e94180c2a50f20b43a15285905a1cb2941c72f232204aa940c0c30e5a1c043a18130a4ff06440ca8e18a4fb00241d1527b8bfa383a93cc095012e38aa93bc83b0e7d48ce0329232a4eb019401f80ed027649ce03b920b8186482c388527184f249be03682bb03f91d464108750a3e71af435c86b1019247ca936c6b90c693a0e7418d6907823a1a935c1c3046549a619381aaa4cf1ac419a926585760c72931c25900ce1ac4061920f0e5a0c9c380831d0ed60aac0f75221a4421d9a930c1910255497e13c82c6a4bb1bec39f812ca4b720ec3b3525980d6021a92bc83d0e9949562858164a4a704cc0d552518d7a093c129809f04ea493e0de8232a49b20ec3db524b887601a40ca924981861cb438087bb0741491e3a69245907a1caa921c6fb24831d5c0d6522f820e019491751f58d7a1ae435891f4a47f1ac419080e1064e10dc91ec1ab018648ee9058756a4731af435c86b1063a0c941378346a46f197c329806d058e481291ac0c9053d48ce0839231818648be396922d8e021d0c096522b833a47a2914c745244f20843b65225825601dc911c73f244320ec388521f8eb21cde41e8736a43b0aec19241e3813e078a8c4c0a12311486e382876ea433467c25e5217809e021a90ac8511037210c40d52138ede030c382873083c709d411741db83b600840f15211837207ba907c289241b030c3bf920b90761ca2904c6b3088e110c903cf1d233e3c92902c6b101aa035c1925203a3f23a62900c4e5096d47fe0a4817ea3fb1ac48fdc0c901960c928fcc1bb03f90236035808ca3ef01b413c81bb03fd47d606580fd23e70d1c19051f1804647be01b81d8a3db19f48f5c6d50e1f2134387883f907e1ada8f4c6b323cf02740b851e58cba194c1db8453096d0c7e35c862e863b0c7c06d831ca3c71ac413e862b23c3037419051df8dce1884370478d8ce60dfc2a2849a8e1b1c343c641c78ce6137435141c5838a071c33351af85de15248d7470b89121f8c34c870b106d477636e862ea3b702bc21a51d98cee47128dcd1b90f1d1c2641987090f4e0caa8ebc69323ab19bc376869ea3a719bc16886ed0d4547460e08038a39f1c3c3d151cd8cfe1b5a8e5c1a706591e1e4278786a393161c3ee88431005471e339846f09be151c090849ca38b1aa436b51c38a8e1b2a8e0c6690d3146fe29d86caa37b1bc48db482b9056191a3efc8350fbd46ee3ed87ed909e1fb28dcc84f105d46de337869ea36b1c243c582b4a3670a7414a80e0a36300cc01a85aca35f02bc0c051678cb619348b351ad85de1b2a402c587106620d440251ab8ce216e28d4c6e50d41469e33f82fd0565469600f80350729468e04f81bd04ea08b28d0c06b01fa021a25dc3590975467e050844d06b210528ced19d20020f147fb519d87b60f247fa519b851646663b3883b0efd1a9634286a4a32f01bc34783b6a32b04b48c9c7bd232320843a2518f81a6036401c518d8d6e203c41a8844838306fc0e08666a31702846c89189889e10528c3c6850d3d4616317863704e2460e22b80e0a3031504218517f8caa198425b517d887211923fac83b0fe945ee2a0843498c71ac4631517980d603f404551778f6e45d641d87ce89770284226840c896b12ec32b84b4a2e736142858d90a2e31adc195884110861e928b7c67b09a21a628b6c54922d70bc436551698cba193c8b3c2ef22cb152436551638a5e1ab41fc860922c3143c35b87ed22bf213c41f480d908620328aec23f22b71adc3bd8827108d45662a086caa2af1ab429783f90a2545562958510a2a720bc8a8c84f1099453e33086570bbe176413d81fca29b19a433d8698a29711cc23a8038a2931abc15182f505cd) (ReplayFast.packedGroup 6 0x49a676682af1bf9473e0c38df31bde49a48e7535984be06e404b86b10e5e1db406181f70b82185c31592091e614bd6358826f25e94d5e0838191012e0b8c157816314064a1c3a752458032030c92286fc9cef39dc75a924f813e493a9aac2710c554cde0de9336a6a7105476847b1905a1ec29a8c1bd049d4d3e3d087c0a69b026c122822ea54f4a9c061534b80b2091c0de81d8a6931cac061534785c6491e061924702c545d6061846722ea1ca29a2c2710c5d4d0e0768e4ca683040c6fb533f9d6a0b8c76652658d62499299ec09f262d4cee4ec8330a67303ec14f5337813e090c1184d8d826e363299ac2bb06854cce14c824ea4e306ec9385331820e4cbe09d9200a65b0b8c0b1532b80c603940528079263f4b2c3904a03820e04aa4fdc2e30449265e358875e906701b491c475f833a1a66137832080e7197c3298a310f261dc44fd821900e60b2c0ce930d04223a72039ca310f26280c3b889fb263e1d7c03880730a9a0b3410c92f903be192c32d85b90cee19a404e806d0bee20cc34c84bf02a6042401c837716e120ce41988350f4e265a992c2f916994b6e311831e93f727ec3b88df3264a02743c982ab1462018c03886bd0cbe194c039875f0a9a392409980ed03164b6c165931704a205cc6e6803d020604ac39f883b0e2217dc03c52db8d7a067496d827504de0932992c9fb0ee21e4c5188071264a01cc2a682cd26560aec0ce92db1ce209bc1068e76a657197c32982cb1cfe4bfc9948e77050a2d82994c6bd0d7609b414f80c901f64c9e8f4810903094c963b8879325f2076498fc65f0ca600cc0dd922b05954c1e1428330a5f31af435d805d00b20612935c6230c5d27ee10b8a30932f2d345b0879f85f20caa3afc7710f2601c4039854d05a22eda2a6c65f0ca6054497182c480e7018c3b8809d0f260aac51886b30cbe194c35889fb064e4be406d8187033a067c165926b139201cc9838d2b132e4c7c09d8e051c3237ec13083090f3e1ff4398875f018615340d7531f80c6396c7358e5104c20c243cf93198ffa1cc4061843d0886111c95a8e60a60f06740cf80dd01b6194c358865d260e396c73586d125f639b2983c19d033e037406d86530d62197409d8e051c321b4470d92fba5ca18aa97cc7711b8a2722976c8510f23210c3c8520180c603b40c581ab02563856943875a9b8b47a408492ed1b8636360a08dee93f71dc43c98a31139201c404e86bd0c961acc32f865b0ca638546c682191b8a050409d8dc325f227ec6fe4dc580e238546c6809d0d7a192c359865f0cb6194c7298def026e372497189fb82e60424165817104da0324935829f04a206ec02e81df024e125c2dc4771a5ba4c646e287930d761acc32f86530d621ae432e877100d6014407e808b010e05240a582c5263e0c3c4fd8e4309720eb490049fb8ca6197498347719ac21dc497d89faa6471eec1d149fb8ee21e4c32f86531bd60b141668e1f027627224e9c29903b11dc63b889fb13a637ac09d8e1ea6431f6498ec7a10e4d27ee4fd80630f260aac358826f1c3e0c8498e80ed030e37ac09d80791c831c4441d873f025d27ee3b893191b8a28c4358807513a609bc19081a11c8638c40a689fb05bd274e98c8dc50f26197c3298e3513a6053416249d38d62274a3b8ce4107c21dc298fc6530d6219741378321034212da98ec03b007e366c98dce23256303ec125829e8ee3018c98c8dc50f260aac518864b0ca61ae410b82110d3e38c47118e2700ba06ec15d82df03b237ac71a8133046a092c12192b11c3e366c715927901da00ec13080790e2220ec39f87710256004c11353198d7a1aec08a817e93b34c0c3d349d39416274c17c89d8a62f070c1398232a62b053c25b531384da07f2988c6b71062210c420530f83564c2e916875aa613194c32e84bc9cd3013c0c24e159c2a37bc0a38d5c9c2b04fc09e8d649b1b3854734813b1b194a2e32e84b68f272cec5a687930d620c045dc52898d7a1ae40a48340a4db032406a92888e1719a423684cb0a5a1c2a91cc26d23f11e4e3c98b4ca39f1af435d80db019249b414f51a78d620cd418e479396761e4c5b091a71dba48e40ce8e30a34f1ac49848335239e469a900c5990ae9473e984920523fa473c0e68a03033a068470f8deb1c86480416d89fb026a04ec9458d60a4031acc329865d24014c268e78a030d66194c32e8e051c6a4c247668e5b261a067c781930b24032e6c2a7920117454c2e98582daa61b0274359930d02e14c2e0e680d50192067c78189fb261604ec9458d7aa61b1af435d8033003e042493681d8a6131af435c827f068549b612581848fdf210c3f751cf9406473c5db86a7261247349368850a6131acc5cd86530cba152c2a793091745473e8e78a30a4db210c3c892eea39f192c32d85f30b762eaa8d3c32504fa49b2501c6b117711e4e3588b3b17721a9c15182e90f2620d43c58a31239e083c8d349fb8a961acc32986b10cba282c4fd854f2612280a985c1351cb54c2627184b6a60f152c25b530584fe184c3185303906a20ca980d2cf03094be66f592e31b851f7642187dc98c708cc75d4c11864e304497c8c62a5ff1ac456e8b2b05f22ba297ecc111841315e2f28c56a5f70cd47184c118d62304417a8301194130463588c1105f22f7a8e7d2ef0f1f0cac8e7878ea5f3)) (q (ReplayFast.packedGroup 6 0x4bec765471f83ea4cf4728813b0e3d36360fa819d030e018c9018de71b1a04ec72d8dc904c200ec061872910761c7405282350476370c72451cf84c2095c7664de7833e06740c380dd01b6018c32986b10cba480c38f80c304c2098c97d8f048e3f0bec0fa818700c61c7c3964dc99b3e05cc6e44dc383764be40ec471f905a1d0c09743a5a67a0bec0fa819f033a061c06480db00c63c0c7358ec901da04ec04b8261074a030c394872d107620b438e87570e86473c0958327065200140818ed71bce0a7c0b98235014a36f21d2c19f0d664824791919f1e3610ec79442fb83ea02f40cf819d030e037406d80d5019e018c35982ab05f63ac47818e6b267a03b409d8ec9012e09846e18e95007e1c7c93a80770e2220ec3db92091e46467c20a8f1b006e0d241a982051e1e17041e083a4a413037406d86b10882111478d8f31179f1754315471f85f6067c15580bd1d62370c10b8e9485f707d405e819d030e037406d80cf00c61acc5e793431d46393409d920924fa4afc74d92f3046608d401b81bd082a39c4754809905f620f438f80a51b4e4d3474e832904b6084c90742fb8e561d6406182fb03554afe05e927d241207d4726813b033a3a8c9a1818700c6025c13080c30e5220ec388807907be3aaa93ec03b007a369c0b98dd0a4131acc95f4bcf81ba036c3588bcf23f3112c21e8447241218ac2ea8f16979f07d40ce8063179e1edc41d871123f200fc93e93191cb549f68fc803f179e1edc41d8711267a07d4031927d1ca24c66076813b042e01da94cc2691d9549f65e787bb105a1cb40c38063012e0984061920381da03c473251f9979e1eec416872d055606740c380631b8649f473f8e49012e098407680c2979f0aac06d80d5179e480c8fc80dd019e018c03886b31d16467c20a8e8706920d4c74183a0a4fb4cf46e18e74a4072f3c99e82ab03ea06740c380dd01b6035406786b303fa00dc20a8e611df63b0404b826124052f3e99e82ab03ea056c039819d030e02645e785fd1d7639441348dc31cea480e10b92749b87036c06a91f8979f0aac06d80d500c62f3c6e1927d0b824a5490185d523f23a1a901c2ab01b60354901527d81ba036c06a86b1040a18ac0dd8e989b87026499e81f5033a061c06e80db0d6249f43158099267a018c2e092950baa3be472f8dc31d7d49f67828e6d1d96370e1309274979f036c06a806303fa080c0dd85c1252a2f3c10b8e98979f175410b8e8683eb067c70c935b033a381405e8df7267a37ec1308def01da061c031809701861cc43fe88230e5a20b43dd872910761c440ad807301ba036c06a80cf0d662f3c6e18e1b0bfa383c20a803703ea17040ff4dc381ba036c03186b10c5617542e08e0b079a49f25e7c19f1c324d6c0ce8e05017a37dc99e8dfb04c237bc076818700c6025c06187310ffa208c394883b0f9e036c06a82171be606ec0ff85c103ea386c2ea8e0b1c220f34476c57f08cd07d6368861e817b056c039819f033a061c06e80db00c6197c32986b103ca0b2c05e81f51bde381470c80ed04ca4d6c476935f1b86030c6cc87290e5a00ec41d882d0e3a1dac72082091be64cdc6fd81b903ee170431580a51c3608843688bce9c83036c067921103de4a646fd48ed833a07d470282651bde03b405e865f0ca6079416580630d7a1ae41a18dfd041a0ca4476936283eb01c40fa8e4101da4acc7294e4183ea02f40ad8073033e061c06e80db00c6390410682091ca639dc9ac88212585390605e819f030e018c7208265244a363409d8dc91cd605cc6cf809326de4c643b7536f81b6033c90881ef26d74a64728522580c64a343fe876f03de004c003922483eb02f40cf818701b6033c03182111c8209949b581f51cd604ec94687fd0ede48440f792991d914a3603187190e8e4a329b5c2111c82099405e818701b6018c07680e51b3e05cc9a68dc91ca204dc0819211245204aa0fac2111c82099405e818701ba036c03186b126d62084397876d03de07d400785c1018618ac9b6c44b24114dae1088e41017a067432f865303ca0b2c358936b2586292405e819d0cbe194c0f282cb033e037406d86bb0cb61ac435c86d10a9e39b431585df1cca16541ef83b117cd4dae10880bd033a197c32981e505961acc51f4e41817a06740c3806325e2396c076813b1c8201da9b4c6b30d6230049b3c2f917854d96730919f1cbd4b0e3a281872477018c09d812ea39f061c9614903a6b220843ae81aa817b240c10880bc9283030c91d81b09207067403186bd0d621ae46f78e0501da09948e7834324d20834194936312060c044a053639bde06747028329033e38649ad818726c3030c394883b0efe0a3a8e7c19f1c324d6c0ce8e0504ca37bc076818701ba036c06780630d664d7c061872910761c746e18d990076029c20b84111c1e10747084dc3833e38649ad819d1c0a09946f780ed030e018c06d935f01861ca441d87570e2205cc6e1803d028201dc10491cea6bf025c0498dfb269a36629adc6b30886111c707919f1c1502f60ce80db00c60abc9788e5b01da04ec03b87110e2620ec41e87290e7e1c7c9ad80bd04b2097c7668ebb25e64d3411a80a51b594d6e0ce8e5b0276061c031935b26bb3764081812ca6b7067472d80ed033e3c0c0c3806302e636b404980c3088610f422392b51df5) (q (ReplayFast.packedGroup 6 0x1acc32d86530d620a246fd81b905c60c1c11586191c3618ac2ef8e11233e10e47074289817a37ac04a8def01da036c067822f269a08d46e18d9883eb0254132818701ba036c06786b31c821dbc3b587fd105a1cc43cd80c3060a0b8c6fd8233006e105470784391c21079e359844508924d920f1c1e703ea0a240f181e71cb51d4e133806301de4d8237dc25901ba036c358862b0b8207c48cc828e83c7079c53e8e6b0ea607d405e8e1f0422379c37d825904be394c728829903c51bee05e8e1f012a061c06e80db019e018c3588e57066a394c07786fb1cda18ac2e0828f0f0620b43b581f1252e4daa37dce530896498c37d8e508ea7079c05e8c8b14fa1d4c70f4a7d8342396a3a9c1f50422036c0f38c8b1cd60c9c0fa80dd019e1aec359865f0ca6379c1658e710ea6096412f92691d7608cc9a680371b5a105477e84311df610742858a7c9d07495477d475398c6041c0318e8303e21dbc3fe87bf1d323bec28587529d33037406786b3233e105477c8349088e0ea2741c0dd01b61ac42e0862b0b8a3c123a9c095030e1d4c0b24e7198c6041c0c380631ce21d1c0f74e7181ba036c06786bb0d66096412f8ecd1d7608cc9a680371b5a105477e84311df6107451d4de7820e07d40f380db00c61aec35986b1063a0aac6f38e610a1639c412c825f1ca639449a68d9f1cca10c420e8a7c9ce3018c083818726de1d1e3b787fd0e8e04c26f3c18701ba036c06786b3082a00dc11981311ca21d1412f92272421322e0fa81e7051302f41448e1e92071ac452486ff85f228da144c2af04ca0a22112c1b905c608d41124289820e061c03181310e8a20843b6821126dd07d60f38e4c83e71acc358936905ea0bf462441e98d661ac45eb8c8b060230620f3c1f50512079c96e81e90556469c75041e983ea0a240f392b9265d079e0d0813b01da02f40c380dd019e018c35981f31206379c3ad875d105a208437f87150e861cbc7388077041a07a40f38e2d1dae025408380c30032110c1a493529ce304ec0c38063000a04b26f3c13b01da061c0d54d8d820e04b2481c1f30556068409d80ed017a061c03191a71c623bcc08389031cf6379c3c24903817a38c404a813b01da061c03193371d7248bc12f80c3087a110c22392b51dcd07ce0d0813b01da02f40c380dd01b6018c1d2933100e607cc7168e23266e240c715478580c6082401f8076851307d409d80bd051236343c28e349b1b061c1448d8d027603b413282112449363614480bd03ea04ec7138785820e480217fc2e306090a260fa8d8d1d463a0c6d380bd1c4e07d409d80ed030e036c0678063035637443ae82ff05c6208474d8785046608bc9a681bd046a3a74738821305113a0e05e8e27012a07d409d80ed030e036c0678063035637443ae82e310423a6c3918e77845e08d46e14dd1820e02546e44d8d817a04ec076818700c60abc71a8107261d07d619381f51b1a374273ac0bd1c6a041c09d80ed030e018c03c8de7a4ba1c42631c0db019e06cc0dc8c629b1b02f435882ab063a0abc71a8107027603b40c380631b1a4c2c0d64d8d817a1ac4155831d055e38d408381a30276061c031812d0e7e20ec3888d8d1bce3c042548ef9078e3bf26f3c5851df9363635e86bb017a060435882ab063a0abc71a81a30a9604ec076806300f201fc01f820d1b1a49a26e8c3270d6207d4155831d027602f40c380631c4e3a8c04a810705ea37260b1874fa45a1d3a6e1c03b014907ce09d80ed017a061c06e80db00c61ac410481b5244a4a3413387fd1c8a1dbc0f943a5827603b41068259244907ce0f982fb8b8218aa17bcecb266e3a620fac327017a1af435d818103ea0bec04a86bd0d7602f40c080630276061c17d8a030e7e20ec388874510421db41d28209041a1d0c416874f020e036c17b816502c6142c6c68e771dae086c0d0933e9b1b036c9a692b11d2a39d40d093571cfd0e9609d80ed030e037406d80630d62489403b825904be099c003803f1cee07cc9a685c10c563b2a17dc13b01da02f40c380db05f6489412c825f1c5a4d3471542fb817a036c106820907490bde09d818700c60bdc4108745025d0bde09d80ed0e2e0bec17b43a5a63638b217dc76d0e5e1af435d80bd030203b40c380dd01b6033c03186b300820bec8cf8411085202dc7838f0b045e10ec75e825f01850bee01f800701b63a2c1d2820d05f50e9606e80db00c61ac40f985c10c560c7a17bc6bd0d7602f40c0817f01b6018c038807700f2083410482f71d160bee9588ed085ef015c06e80cf0d66467c208841508523a0c05b91ee83eb1af435d80bd030204ec076818701ba033c03186b31c4e02540838a030e7e1d143a1883b104220b4388872f0e9e058c0b281f51d52467c20884291d4e3aac75283c7008201e20fac095030e197c329850b1d6206841658ea318220bdc1fd80c2817b061c06e80db019e1acc0ce819f017a07d417d83a526863a8c7588e4d24fa4afc74d92f3046608d401b84151d5202646c683291d3a4b0c9a688211b4e1c8c0524d8d827649f49a181ab24021d749a088211ba21c8c0b9871f814a369a1d2c19f01ba036c358933d074a36348fc871e9b1b1acc329865d012e026490c8ec08e3f4cf40cf819d030e018c6c68ebb1ca203b46e1871f0185370e99e80dd01b6194c358865d04d2) (ReplayFast.packedGroup 6 0xac92552279d06142c0b080bd0d62489477d827d064a0c841558327265e3982741c50b0d660b8c9138029004a00ac06b80d904663a0a931cf29012a10e49318ec904be4a12931cf29087202540ad86bd0d76498c76b934d030149ee04a82e31d92027c98b827724ea08cc7588f23036606f41328e95041200fc79480630d6203c421c828f01861704395862b107a115437e92e71e35492e05e80af01c1489e285815f012a0b8c9259227013e4c5c13b8233036606f492a9275813e09dc11980370d66114420a525580c61ac47898f1f1d523a2c22a80f1087a0994104862b0b820a3a925c2e302be3822917c2771d8548062ef862a9c13111c2858095017a1aec3598dd1014211442088415006e0d241a984351c123c14761827704653c1604a8e6d81e20f1c9254e0984aa096c070823301f63ad26e8c0631cc23b0478f80ed013e4c5c13b8233078e3aa40de82651d1629f60618209007e079e39692cb00f5078e5e78f16817b480c0f180bd01ba036c3598a7d03ce38e48cf8bcf24011d3e70d8f05020e0b8c0b441e783ce29f405e81e3267a49e40c380dd01b6018c35986b1245e06848ba92750e9e467c6e892550e9a20f439580c324ba4bdc1718c49188a382430c8e6ca4ab05940b3810705c638126e8c0db01ba078c53e81a122ea02f499e9279030e018c92a8dd1018549d606d80dd03c648bc5e7874e8e671ccc06152259c32142c70741e794fa078c0c380dd01b61acc91781a122ea489493a874f233e2f3c97b82e324ba38240f3525d9c3611147074e0980c638223a7c1a114fa02f40f1933d24f2061c0318e5f1c164974083813b0e9d49d699e8ebf179e49528bad17504c2098c77c8bcf1e0945d699e8ebb1d7e2f3c8ba5225a45e068453e80bd03c64cf493c818701ba036c03186b301861cac41e874d0ee649748cf8bcf1ba248940b18013020e08ac93d8e1aa44b48bc6e8872d105a1d0c0d0818702c20b8c9128e5a9ba31cb441687430e5220ec3ab81a103c64cf475d8dd11ca149767058ebf1df2041c99641e783ce39b292ac701088a3b2a917c31f25ba078c05e81a324ce29f406e80db179e3b8a903c6b3240d48b63598ef91e06467c2858efaa44f1c042858ec8a44b482470252138da2156a907c13702594826031813b025948060f1933d017a47e60399199a5d639128cac5fd0809374605e81e3267a38ac0c380631bf604ec5018dd105ea06aa8bac26125313ae635e86bb0301363615581fc94fb0c7c0f1933d017a061c0318a7d088e10ec7948ec31c7a06847328efd1c220b8c7044a7d9b1a018c06e818703c64cf405e927901b61ac431585c114fa0f34728826101861ccc9a78eb89b1b018c06e818703c64cf405e927901b61ac431585c114fa0f3475c87bb0f7a20b4410872d0e8a030c1308e2b1bf604ec6c64eb980c60e9a74cc6b30fa61f6441687a10f761ccc1d180c306920d3c1308e83882a3b0273ad2791c5638f41308e718afe45d253ed2dd03c602f453e8e3524ce38c253ec0dd0d62036c31585c1017a078c99e9279030e033c03186b3079a39c453e8e751dfa381408383a70f6e1ee441d883d0f9e1d34231841708223a0a73ad2dd03c6499c72b4a7d94fa39aa738c3cd01ba1ac406d862b0b82061c0318e710342381409d81071cea46541d14e75801239d2738c3cd01ba1ac406d862b0b82061c74c81071ce13a6696e81e3017a068c9338e009ce3018c09d812d23260e9a5e7c6b1179d390613082e3002a005c0b483fd0455382609d8dd09bcf08641e68d9980c64a7a383c707074d322e8cf8f22952708ac3cdc01302c51e0e09d8a028ea71ca40614725a39e096c75d46fb88863c7a30bc3c708cd0c16182826704d23a8a182ceb304ca3c12158d2911e450ab611a828a8513172475541f585620ab432341e383c602f46f581f51c32033c06e86b301b60a246fd8233006e1054707850b1bee06f46f982090d761ae46f78e110b2a15fc549428fa42607c2144c1e303ea38649ad8df7051e02f46f58095030e037406d80630d62097c1828e1b0c56170410881f10ede1ff43988288860b078c6fb825f03ea38649ad80bd1bd602540c38063060a383c28585fd1bde03b4061872b107a1d343e18405060f00540b24305817a37ac04a818701ba033c03186b3233e1054705834906a6172470483c107461eec416872d0513030c0768dee83eb078c6fb821103c637dc14780bd1bd602540d08e0504ca37bc076865f0ca60b2c0c380dd01b6018c359865b0d6207d460881f30512386c31585c103e2177c708876f233e1ff470787310872030a144c28f017a37ac04a826501da061c03182890ede1ff439880c307f610fc22492b51c1d0a2613286b103de0bd417e8a5883eb078c6fb828f017a37ac04a81a11c0a09946f780ed0cbe194c165818701ba036c03186b30d6207d40f885c1060a18ac6fe8e1b0b92382c8cf8e0f088a030c394872b107620f438e8773051237ec17185fd04550c1614780bd1bd602546f780ed1c0a061c03186bd0d7209fc1a192fd0df6386c30b8752851f036c06781b3037208cc6fd41f580c6078c0d08e05017a37ac6fb8def01da07d4132876710761dfc182828f24d10c160f18def01da02f46f580951bee06847028265030e018c3b787fd0e62030c3b5882d0f361dd439280dd01b6)))) (q (q (ReplayFast.packedGroup 6 0x140c1d485c10c563caa281c4571e550ab6031871e8517064c0ae8095055a0fdc145850324ea3544903843f25693546224843b1e55140e1fb870108763b0a145c6b3089e028420a8353069200dc8cf82f300c6354498b927504660c1413580c30e521cb441d882d0e221eec2818da305163a9a6d1c06307420ea41e085c91d49354635986b1017a113c2ba8577014210541a983490822105c1fb87011d7a35441e087b710761f3c2308ec2855b3b2c156843f088a3c7a156cecb04d2064c0ae809500c6030c396882d0f761d0c156933d1d82368c75f8dfb020e12a4096813f1d8d368e99e834f1aa3018c761871f878e0e82156cecb04d2064c788871f1b4605740c98269012a018c061872d105a1d0c156877f80c63a9c6fb8107095204b409f8eae855b027c134806301861cb441687430e5220ec3bf82f31b86035c14584a91d0608346a882ad04613546396882d0ed61ca441d871100c600dc0d981bd03e207bc2e082af23ca37cc1dc8d509d07018c9348ed51bfa04fc097428b813e1cb4416876b0e5220ec3bf826900c63b3c106828b046a08c40d981ef055e382a145c2690515370e04f80bd0d761acc35886b9045e08d46e1872910761dfc1348ecf041a0a2a6d1c269012a064c03180c30e5a20b43b587bb073e368c754915f1da208340f880170751368e04a806301861cb441687bb069e368c1d083c71d55368e1a7806301861cb441687bb1d051c7e04f809500c6030c0ae80bd04d64cdc76b822f046608d40d9871f1b46489e35d86b30d621ae46e1c4531e1e15d26d1c72910761c7404a8e871b6200fc052471f812a018c061872910761c746d1803f0e3e018c2e48209051d368e394883b0e3a02546e18da29e2309a404a8193244e3a6a765c15d1e223c94765917788723caa765cecb013e4c5c75982f3060a064c04a8f051c350bde396882d0ed63b2c04f93171d660bcc182806305ee08240da81ef055e386a788c193012a02f435986b108ae15d42bb8f11267a09ec5e78ebf24fa45dc3db83cd10761f3c2338ec2a4fb48bc789926388723c5a917c44108763c7a74ec25b04ca3a72788c0bd1e224b72913cf051bf545de358845700c637441a783a9074217041e3922f0c553c4635986b108ae15d435d865b0ca61ae4138862b0bbe3c3e25485989e0b041c76cc2af25013b5e135934c9d0717241d44e6d9dfa379e9338eea9aa300fc03d4783866a3b8a387ce830829140e0318eb31e3a3b64788820d00820f0403d4239882e118a114c03b0151057618f86b30a060574050919f08a2104420a8f1b082e0d241a98f0f00820f04794809500c603c421d822904aa09c413d827d1dae3ac4781820d0326079a114c43b01e21ac431585c108c645dc6a741f581de11046f3415d8a063c8c282850d1aa239b404a80630d4e3ca4078843902ba0954138827b04fa09dc76b8eb11e063b2410681b90326030c395872d107a20b43b9876b0e1e08ac90882390bfe07d20aec5031e5205741148ec924fe1ac431585c10a063c8c21c80f1012a02f40318e091e060c943c18a7d1e362f3c758825f03723a56108828e94fb10e4031834f14f93826358862b0b8210e4078809500c60984061872b0e5a20f4416874d0ee61eec3b58e411a9e3c6c5e7927d1d61353e0318a7d878e0e8a114c0bd0d7a027c1178233005206f4070829b015a094a0aec5031e463ca406980cd08aa3c6c1a783c714fa3c0c0ae8ec924fe02f43588321078e140c79180f11cda0254031822904ae3b5c19a8ef2845310e411447838556018c3de88210e8a39ac3c1922482bb02f4358832505563ca4078809500c64c5c1198eb1036606f474a8209007e01ec388883b0df200640ae926294fb140c22a8f1b078e0334069843901e239b404a8063032629f476482610453030c394872b107620f43e7877308c6105c1fc8419083a08a47878dbd046a4a9253ec063262e08cc75881bd04ca29f474a450981de111c2e38de68a07489c13e825501be034428586b30a0648b477d8efd082a0d247824503a44e09ec138825501be034428185090a160654736809500c61acc7048d4f233e104420a841706920d4c9468eab1da63c5c785820d01de111c02083c103cf079c061528d832a025403180f1087a3c140618f070e520f4c925c83b0f9e118a6a7c0630d4e353c78f8ed11d5203c421e81b9041a030c14787290e561cb441d883d105a1dfc3b9876b051608ac0f7860b0b4207d2704d22704ee035c28581951c11489e05e86bb0d661ae494692270142492a913c6b1251a39b4913850b017a1aec35c8efb1e3e0c8496e92370b2a39842bf8912a46f46cc19a9236a51b194c32e928588aa12f2913c0bd0d761acc35c922701421144925c411082a00ac9425227a44e098428581951cda025403192251e3e041c078843d248d489e2858195012a1acc913924b014211440158414a50b03841a9843501f618da93ec211252d49ee21e8063078e0e9a92ac0150741492e2858195012a489c93a8e099c121c02913cf1f1d8210f404f9317046637440d981bd24a939b60af81611cda489c13e927b1e05489e70c80bd0d6249ec781832506420aac193932f1cd53a0e01580e09cdb3a0c04a86b3244e028422884150692492c12a827d1dfa39b4916524ba44e0284359845108221aec20a8353086a) (ReplayFast.packedGroup 6 0x1acc21e843905610c1e0c98e410f82057404a80bd00c64a7c18280c30e5e20843fd897b060e3ac475986d10aae15fc72643078d66467c04a819300c6030c395883d0f8605743588307198233b41718c491b7a064c04a815d0e5620f43a6874e99db1cbc41087fb0e5620f43e1819302ba025467682f6998302540c9806301861cbc41087fb0e5620f43a6815d002a05a41718df324fe0bda183c72b107a1d340c9815d012a0c1c7838cc09b7b46549174cc18d66467c037872f10421fec395883d0f86064c0ae8095017a1ac417b8dbd0da2155c660857b254a1c0476383ff07c6106475e497b8d661ac478d8f1d0da231244bd82e31d7e4a961359280a53f057405e86b30d620a2c138862b00de1704940929f1d360f7c17183b1184d4a7e0c9809504ca4a661ef929184224a3603180c30e5220ec388807b000e0a3a940c09f045e49a614d80e09c831f047208ef908aa0c7a917c6d11e4533b635d86b30d6236f4368855708ba0ffc67687011dae10c26decf231d920ffc76b841d1b7939063e0806302ba390421b809503260c14061922f0e5e20843fd9269032610dc6f9927fa4263862934c193086e3ac49098eb2a45f1cac41e874d0326057404a915f85ee3c1e1718166860f1cac41e874d0326057404a83069c83064c21b80df01a6025422884551e263a9c13280c30e521cac41d883d0e3a1d343b987c3044a0ffc0048e411b633afc76b822f1b6208d4054422584ca03340698095082e106420e8f071b623b5c02d8ebf044a02e2792c193012a018c0048e4100f63afc10493371d0d1f0604a8063073e10ec1e387c105160c148af8f03032a3c928afc39f0f820a2c18283c70876025403181931e4b030c396882d0f7637461cf83a1074e0d241a7917d22be3c923e0c7c11e063a8c0ca831f0876057404a806308a23bec1a78dd10b8e29f26e8c7b90f7620f441687c30e5a0ffc061841d04be369e6d68ed71d751f0621d809500c6064c3e0830501861cb441687bb0e5620f43a68193078e10ec0ae809500c60c1c1d047c188a2064c06f80d3078e10ec04a8063245e030c13082651ba23a6c1a78ed7045e0e846d382350f82107498e8228a45f018c395872d107a20b43a687bb074239b60c9815d012a00541a7816905c637420aed20302b9368e070822b813606020aec22b1b4639b40ae8783863e02f435886b904f62f3c77c83210f0618da0aec15d063d3c2e77c84a91c0a3c040838191027e48c20aec15d1b464b74782c0bd152539b673692dc9aa309ec6a84e6d84563c147858e6ca403056c96b4f0b9e0a09b405e86b302ba1ac46d185750aee018c1e3831f1aa310ec358862b0b823c2a144c449073e018c1448349069e45f48af8d51074d45f63598f2f81421052144c44900c60a241d44f0b9d9e0e9a782c39f1b463b56145831e9d9f1edc765c83b1d5f1f3c2334e95878e018c1a783a09b93185461a4da382ba308622b831e8e2b114c78b422ba40608aa37cc06d04da0382156cdb71dae3b0a145c65b0ca61ac46d1422b82ba02f435986b10456113c2ba82ad05161be460892dc8df30284359815d089e10541a9919f1e0e1ac405e85750aee104420b8ea70df22a4c76792b5041a010403183d300f61c5441687d308d11be6359919f07ee481c21f8f1685170ab4359815d0d6202f4115844f0aea0a2c35c844908763cac37c8c110c6d1be605086b3089e10541a98349017a2a4c04a80631d563b4c78581b9041a01041e0807b0e2220ec37c8019020e3842156c6b302ba1ac405e822b089e15d42bb80a1082a0d4c1a48411082e467c14582610326025403180c30e521cb441d882d0f9e1eec1568f07256a0f4c2304c1181421acc20a83530056104413680e101f645ea156c063055a0e841e08f0a84570a2c171819302ba0254031822b245e304478984a91c1e3c84083813f1b912f3e13d8bce98230574145822b245e10dc171844508720fec6088f2b04f6078a608c0bd086e0bcc32f865318222a4c70d8eb3055e0b2c5e54c1185e61af432f86530d720b2c608834318412a4e32d86530d6209c431592270bbd185e96681b084570a2c130819302ba025403180c30e561cb441e882d0e9a1dcc3a1861704562a4c7898e0f020e12a4096813f1e4108ae30b828b04c202540c9806301861cb441687430e5220ec3e7815d0e3e3a54752877f045637cc7074ea58d661ac405e85750aee3a0c96e4e9580c63c7470d84a9020e04b409f8f2e9d0709b40f183df08cd08ae359815d0d6202f438f85750aee0a2c13080950326018c061872d105a1d0c395883d0ee61ca441d87cf05c61dfc0dc822b07f237cc8be8e109be7064c04a8f049b87018c358862b0b823a5238fc45308ae3c7230bc28b04c202540c9806301861cb441687bb0e5620f43b9874d05c6185c5498d510e3e0e826a8c3c71e3d1c7e3a680950e3d2a4e1718261032602542fe8a928e3f00540b146178d7218dc1458261012a064c03180c30e5220ec3e7815d017a1acc3588d5104da1c7c79284570aea3c7c2bb86168e3f0a2c13080950326018c061872d105a1eec395883d0ee61d340ae8e41055a1c7a6a8c39f02ba196c32986b11aa23c9422b8da384e248026a8c28b04c202540c9806301861cb441687bb0e5620f43b9874d02ba3904156871f04e23caa38fc0630d62)) (q (ReplayFast.packedGroup 6 0x1f3c20892991d511046901815d00e60fe41ef846285ef1ac4138920307fa18ac2e082ad04c2025c0ae80630d660e7c21d83c7051625d418180c305ee1ca4396883b105a1f3c3dd927b08c6390c7918417013a10421fec15d08ae0c0c22a8451086e036406982ad04c2025c05e80630d66030c396882d0e860ff43c187011c7a05c470881010212483c6f1478382ba02f403186b31c7205c47058033020204246ee813702560aac989470182ba02f403186b305ee38ec0b88e0f020204249078dde87fb0ab404b826108ae0c0c21b806301861cac41e86fd08aa114406983fd0e023aac6138f1e87fb025c0ae8073017a018c3598e391d4e3c4c0b881b907fa04040848019007a3772380c15d08ae0c0c228843701a602f435982f71c763aa40b88e0f02023b62156c27102ba02f435e86bb0d660ab4380933d1d8638ac3c1809d02e204243e086f917fb03ec0c247c182ba38ac6fd86b3013a02f40b881091baa04dc01e807300c6114422a8bfd0f82310e1fe8225878e089403c4c11a49a1c42380c2ad04e202f43588c11051618ac037839f0b824a043808ec31d36026421c826507be489c181929098230ab413880d308a2115c22a8c110f822ff41818265184d0ab607280f10559309e04c843700c6030c396882d0f76171c94a47c182ba02f43598e390f823afa608c15d017a1acc71387c11d352ff60ae80bd0d6638ec76087c1a52605c217bc15d00e60fe417b4303832e066c70c42f781320f1c03181f38186492c39441679d824cdc745415d82ce03bc0788ed302ba059c07682f682bb02f40ae816701de039407881f30d66196c32986b11da63bf479582ad05c60c0c6228c491e5217f430a8f1f1886467c22787c10bc5243e92b87b883e7059c07880e501de038c0ae80bd0d663b4c77e8db7055a09c4171809b121e1dfc07041e983e607a237dc2e3055e2f0a0b3c16725b90896388883b0f6e0e820b3c0bd044a09b40b384370f061bec3c184370882111c3e0c6b30d623ca478f8c110ae91e0e21b86b30d6210ec21f84390562481c2ba8bcf18223c4a0b3d20102cd1bee0f1831e86071acc35882e30da231220b3c303044a379c1818225267a057403180951dfa059c7614303a4021f04112830305e61e0c18182250f821bec18f926712ea3bca37dc39f0ca619742a584bc86071f04112826d012a018c181917501861ca441d87cf0df60c7c5e78ea51e351bee04a80630f820894136830322ea030c394883b0f9e0c7c3e08225179e3a0c2bf8e5e86071f04181831f078e0e7c112826d267a25d437d8f0292eb0f1c05e80630d661ac42ba85771aa11bee0ae80710d663b2470482e317fa3c8a181c31f078e089499e815d012a018c37d83031cb51c5620e895e8607152c1818e708df7089413687c10d6218ac2e0933d0a960f1c1cf815d012a018c03886bb0d661ae42ca89750e2a394406182e30df62ff64888c27082210541b983ee92eb1acc2bf88ed12ea3a624bdce1503611f063bf831e82cf0b8c13080c30e5620f43a6816686071aec35c857f0b2a0c0a3bfc45508ae4c2238ace5b04c23942181c6b30d6230fc6928d2104460c0c75d46fb8e5a20b43dd872b107a1d3453e8d4f1cda3bea112c0bd0cbe194c3588225060f09bc1908325060b0cd416342f7817a1ac41378321066a395a144c25f242108961128efd044a057405e86b30cbe194c3588289086e0bdc54983051e2e467c165925d1e564b041578c010c322ff2182c4491e550bde21b86b305ee4db47988449088a322c4bd42f7886e1acc145919f0df63ca2144c193044a025405e806305ee0c1c549830501861cb441687bb0e863cac144877f05ee089418380bd15260c146f98e108a07051c0d6430782ba1acc32d86530d62034c06f845308ae113c28187151d563c7c2f185c91a4e310c69485fd05f23c446438299045d0bde0c9809500c6089417b87c1060a030c39788210ff60c1c794819302ba484a3e0c0bd051609c403792811d563b0c13281b91b850bde0c9822502ba025403186b30d62034c06f82f7060a030c394883b0e3a3ca479586d118920b8c7618e7705590c1e0c9809500c6030c395883d0e9a05748af42f78326089404a806308a2115478f8eab1e2e0d3c13280c30e5a20b43dd85c7075108961838225086e10ec21f84391e0a481a112c225060e025405e80630d661ac461085751e0a15dc1828f0b078e3b3c17b474f8f72155e41e87c2844b0c1c05e8225086e10ec21f84391526481a112c307017a1aec35986b10d7208942ba8a93060a3c3c2ab471f813e09ac0704557817a2a4c04a819300c6030c396882d0f760bdc7538df31c15100e050841085ef018c1e38dd0844b064c183809500c6114c22b844f060a030c396882d0f7608947538e951d51089604a819300c6030c395883d0f861dcc394883b0e3a113c22980df01a6057417b83c70e3e3c4c112840307fe17f40048db085ef02540c9806301861cac41e87c30ee61d34394883b0e22115c229844f02ba0bdc78982251e4a0ffa17bc0950326018c061872d105a1eec395883d0e9a057417b82e324aa05a217bc0950326018c061872d105a1eec17b8f110b924cdc6cc8a7d04123a2a183c0950f82390415883071e063a8c77c819500de0c7c05e86b104e218ac94085c11d760f7c12f92908563) (q (ReplayFast.packedGroup 6 0x245607e89038d7a1aec478d1ff242d2296220926285ff09840c980c305fe1cb47328e5f105a0d3c1e29322910b01a44428915114a073c74342ff84c203f40c9806d01861ca4397883b10421d5c3ce82ff05564c4c0109253010d1e0e07e8747267a01b47288ec324fa3afc07a83c500d20d3c1d187b710761f3c23384630b0a10747638da9029e485a3bfc0731ae208946c48d8304c210e4034834f0ee30f1494e476f81861cbc41087fb0aa91d9e18f816726121d1e22a8bce8e7701b402991a1059a48e2398c06b00a6022a380c6b10e020be45fa450d8a1a141432347158e5e030a0b3c16725b91bee21c92bc882310e406180f701ea394a0b3c411019e036c0c381671c6a38ec713809900ce099437d83071c8a4cdc76b822f088a388c6cd8235008a1c542a680eb1c791c5620e8e3c8df7389c13280671c7602640c380dd01b6033c358862b1c7a170421c8715266e3b5c1198e231b3606cc10586fa8e2b38ec71e843901b60374358862b0b82026471381870e2a03d470f47159c5606e4132806701861cb4416876b03ee0abc6f546fb81d60a3a0b3c31f02ce3a8c77d80731af61bec20880c901b6035406786bb0c96196c77e871504364cdc76b82331b4e39fc2dd843100421074105808b15020f942d98ef68e2b059c77d8efd0872104406d80dd0d6218ac2e08ea318c6019c0398d7b0df602540c380bd05ee0a3c1058e7f00a60ec48bc450180ce4d5a0b3c31f0822061c06e80db019e197c32986b10c56170438a8ea90596383c15785011d82059c117820b0532240c51c4501855e041c13280670372140238ac6bd0d761b3c32f86530596104437d8095030e02f475c871505c61cc46fb8eab1c9a0194083843901ea491a398c0db01ba1ac431580c901aa01cc39882af1aba013c1d8808a8e6306e403380db01ba1ac431585c1030e1aec359870117962f0c0fb842d07f61dbc02d87fd0e62030c11283e522f11c567618e511d3637ec21c80f51be51c063598bcb17860fe45df46fb8822037476a46cf9dae0602208c31f08221dfc04f826b046600a4940454da54e02a2208c411063d14063a381f6882b053c25c44118cbe194c16580730d7609c420a87711c6a38ec6b08e271bd638f403580fd055e0ff422a80e10136104438042e18d9e0b842804415882a0ff4037839f08aa489c138865f0ca60b2c35d86b30a9a03f4070809b08621bec77d922d1dfa1c546d646fb8d660b8c47489111236242c91283f9055e3aa22a6c65f0ca60b2c03986b31ada35746bd91730df51056138865f0ca60b2c03986bb0d6635c475d8ec11d3637ec03580fd055e0ff422a80e1013623e4479841188620fe447843fd8ca619740ae84bc860f46643b843039e3e03d473042f79dfa03d472d422580e6359407a8d88817b02f4130825f1d4502f61fe8eba80e725d41128073017a09e435883210d721af419282bb068d01ce549822512ea02f43588279064a0aac190832705ee3084039421d90421cea039c6b3013a02f40b8810100e6087499781991cd508766f7818f1c31057622b828a80e74b74112807302ba02f413c8303043a0bda181c0bd044a265c0aec073014202f4359815d02e200d420a821d88a20c7a0aec073060e05747138e2d04b21d9c18f4073a40608944ba80bd0d6209e419282bb267a1e0c96e86b30822027405e817102020894358832505560c84193815d00e601c46e2854d0606088c10e8299135d104611280bd0d620c840ae8073082238ac12b8223043a38b43bf92370532229a3c1c22512ea02f43588279064a0aec19086bd0d722a4c1a386b3013a02f40b88101006608943588279064a0aac1908327267a01b403182f71b8a0c0c0668437012e48fc06187831bdd2a4e1128975017a265e3588279064a0aec0ae8e30860b265c18292f492eb4b74183c225017a197c32986b1060d1f0621b8441179e3be23c1c0630e5a20b43a18d8d02551d9e359919f02ba02f4031845124ea45f401a835323d238dc7168e391c4e38ac02083c101de083403d871110761d9c2e392968a0f11148bb41ab865206aa156c2ad1c35140628385010c8d089611292dc8e4b473c3928eb48df30d3c92442f78d7a1aec35982f6882305748fc43039bf64cbc7284225844a0c7a156c5fd1bf508960ae80bd0d7a1aec359827124060ab471a8efd013a05c40138109056205747028e350d66027405e81710212376409b92f100c610dc22884551df63be41a78224855b09c40ae80bd0d7a1aec359877f08221dfc156815d0e020c0c3c1815d017a01b45e786f9236638e414d93288f071dfc15680bd0cbe194c145806f23660b2c0f44303a4060e7c21d83c7051625d418147018d761acc04e809b0142366c21887151c750c0e0ae8303267a01b490180bd00c61be48d9829b2652390c73a8e1e87fb099474d42ada40609c40ae80bd0d7a1aec35982ad1c6a3bf404e8171004e0424158815d1c0a38d4359809d017a05c40848dd9026e4bc40398063086e114422a8efb18863be2156d20304e2057405e86bd0d761acc1fe82ad082338f417bc09d02e2009c08482b197fa0382156d20307fa057405e86bd0d761acc17b82ad179e38e404e81710df204245fe42ad8d66480c1fe828b233e0bdc35882710c5617041568261012e02f40318a9306060ac406187291076) (ReplayFast.packedGroup 6 0x9ec28340c38e8a208439780c2855b026405e933d0e4a1ae435e83431bde37f419482ad0d3e110492e87471c150ab699e80691272382c3a382ac846f01cc6b992b31aba35940cb8329046e3564081813500e63574032930e846f01cc6b88d731a9a1af435986a70d6205cc0848d55049e47a411b92ff15c2067c5768ad50bf617fc1708d9083d302f40b3807303d238146bd8efb1d9a0c241fd814f1e02396c6ec81351d4609640c5876708233bf407980990df61614921872883d3059c3b380bd00e607a46c28ea91da24b647308e0f06120abc079832907f6377c17b8133029e1cfc790883b0eae06c42c28f1e83d3059c05e865f0ca60b2c35c86bd068607a418483fb029e192c2dc40c3813210440618ed301e6399234fcdef1bfa0634079832924790fee2a6806b0d7a1aec98043098212052493691e883d307a40ad879307f6026474e876700e635cc9598d5d1aca065c19480c30e5220ec3ab925305a90bde0818135025502f605e816706123bec76e8e0500e635ec2a6806d01fa021c0a48dd90206053c780808b0772396c0c580651dfa0bdc21c85850d3e4c4c019831f23d21d1c06e8d511df11a7e0998065055604ac765873e861302f4136933d00da059c0ad86bd0cbe194c35c830906820b14994879324724c4c10182510d3e008401985c102e603ec967808b23d205541dc80dd030e067c1f38ee702b61e4c0f4809d01320fec39580651cae3bac7718ef301ea3a64476472b813a38446f78e191c1603d447680691d310c2605e806d02ce056c329865d06121e4c9898021006647a4064819f0d3e4c54043469f817a4cf40b380731b0a35c434f85fd1b290c2635c862f0612153405e806d01fa021c0a7865d0ca61d1c25c4701806a0e6a184c0bd02ce01cc6c2869f1b2a01cc99e8d710bfa11141308d5d00ca35940c6809904da362411280c30e5620f43b987c306124ca411a8227002e06dc2008d69083a4ac46aa43098e5e20843ce872b107a1bf413080731aba01946b2818d01320aac04e86b3064e0c243688d91033e489c0b8930d1b0604040848d69069e35640db804900311a7e0398d65031a0264136933d00da027435986b10e8e1dfc2e0862b03fe0374019817085f701cc6bb40bd85f63bec0398d7b0a9a03f403586bd0d76021c05e8ed7030a052476e40bd80e635ec2a6806b01fa021c04c8e5b1c0a062c3b380bd1dfa0bdc21c80c30e5a20b43a18edd0266062c0398d7b02924d721fec3fd03d10bee17d831e8a9b014435e86bb1cd10c1e21680b885f709c40b3865f0ca60b2c18380fd00d6056c3c9809d0d7a1aec17d8ed7046610c40108087030a4a240a481e91dce0ff61fc8e010d3e153217dc27102ce197c32982cb060e03f403586bd0d720bec1fe8341053e09440b9804f259e0554274808a8d3f0abc750454d8e022f4a1fec3070c96194c35c854d029e0ff42dcc69f05ad0ff618380fd00d6027435d85b9009e022c14c80b9085a0f941fe45b98d760c1c2a681490d7a06122a6c0fd00d61af435d8087242e01440c242fb82ce197c32982cb060e03f413880bd05f6025c0ad87930d7a1ae402991a122f204cc1dc85b906820a7c95882351dce265c0f4876707f60fe4700819701861d343948005107615343e784631b6d16e618380532342194c35c814f0b7246dc16b476780ca019c6fb474d81861ca4396883b105a1f3c3a1846302560abc75545b980a645e4325865b261a037414583e5053216e40ed42fb80d63b0474d8e5125aa37ec761809900ce0abc21c80f501861cb441687430ed60bec0958133026a4a3a17dc0670d62040400991e903ee037417d430782b61e4c04e80730d661ac46b68d851aca357403382650132063415781e31b2a11142fe8d7125e64cdc76b826b046608d46b48d550066039c022854d23d20fe40cf8c010da236420f1c09900ce01cc1388d89044a10e4061872d105a1dac0f181f7036606e41198d7083c709c403986b10b8218ac22a85c71b05059e0f18e3b02ce4cf418387471c720d3c220827b1c6a38ac13092791c7a0f1470f80690d62063407a80c30e521cb441d882d0f9e1eec1d185c10c56115c4768e428e770f9c2ec4707806e0e6a181c1bb03bd078e96e81e3063d0bfe1d884b883c71d9c0b3826d00da01cc35884570e8e18ac2e081e31af63bec72d87c11dfa0bdc77c80fd00d20d3c1e283a30f6e20ec3e7846708c6161420c8f010e763bda0f1c16704da1ac43b384570c5617043a3933d24f2064c0f18ec11e3e0c0c789826100d210ec1e2870683c7064c0b3826d0d621d9c22b862b0b821d1c99e92790efe03f445282ff053e08d43c182610f361d340f18e651cbe03ac1a783c51b3e0e8c95887b91c9220f40db877313f5078e13082350e8e229407e826d0d6218ac2e0806d01ea039c4ba81e3110a013c1a781b7011627ec1dc8777269e0e8a3a6c2350e992216747824b1b6d1e6e3a3806500d2382a3a6c2e304c222940c980c30e5620f43a687730f3627ea3c1c8a5267a01b47288ec31d7e03d41e28069069e0e8c3db883b0f9e119c231858508323b1c75e873b80aa0fa404542ff82ce1d1c452933d24f21ac4136876708ae18ac2e081930efe01b435e864b0cb61ae4193834105321cec2dd878305c6221417f8915132f25d473280eb1b3d25d607a80e71b6d))))) (q (q (q (ReplayFast.packedGroup 6 0x1e32622c58508c1310e1a583a0984f0bc41284c218b820eda600c1ad014e20a43ac4bfd906a0e625fac27d23052f4e39c8720979f1cdc08b4bcb8846029a570c3e901192a5e2c281ac866f0cdc16f484390861c42549c3510729280e01b839693f71c5c3a581ac935f00241d049979c2a4b1249cc0f5127125d62428116927316143a992409207052492c464792060c6a172c2e50c8d20ae415807e922b11541a883b6920709f436f48f18d161b7a476c191020e4b12452c043014922161c091aa909f0bbc0bf46db84fa1b6c190484b8dba09f41914849a31a16d2423c38122ce46aa422c28924521cb2421d2770fe521061a88398907b1c8494392c490771adc3d5832c906b0d5c1aa8666905b01dc911872c90571c4493b92c4904f014492c48258e861edc2c348238f421d0a3b6c829014904c63b691910261208609d872c8f331a4c16542c9a55a1e62160c2c10cb20b2240fc107026120660ca9232851f019c14746d78d521b5a40bc0e7255107d604c81f48a130964284470580d21c12408c09713f5203e21e88ec9013110c94a48078d524aba3ffc09326551ff603791e48ff719bc8c346a58cde1a9217bc18b05ed1fce0c59208874b062c1d247eb8876353a114c09304511fa635792ee8fc701cc8b947d980ba07623e6c6a923991f2e06591f28f931acc8c5407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa302c6ab0c09180e35586028c031aac300450f8d5a143a2dac66b0b69058e04a816283df019c0f740a9812602a2113c097044d059604a816482d302540b443a380d20e8a052c0930149100604c8400874301a41d043a980d20ea21d3c069074d07de03381f683e3019c0f8413180ca04c2097c065025d04ae032812a87ff02641ff40a78126029a055c09301551236336848c891719b424544898cda1222202c09908091b4e35486d285cf1abc17345138d5a144a288c6ad0a211f1e356915485d71abc17542e98d5e0ba2243c66d090d1b5635486d48db31aa436c428b8cde0a2a3e1c83510551e2e41a878a8f8320d4407473f90861cfa3ddc8430f911de642187788f5b20b43f44739905a1ce23a9c83b0ea51eae3d687aa8f2f1eb43cb477d8f5a1df23dbc809100d1ed640487f28f5f20243f147a190121f323cec827103d1e6e41387ca8f27209c4084783909e20623bfc7a110491dee3d088168ee71e843ff476b8f421faa3b3c7a10fb11d963d087b48ec71ff4411475d8ffa1d923a6c8210ff51d2e410875c8dfb20f437e4747907a1eba3a2c83d0ec51ade42586b68e87212435b473f90821ada39dc8470d6d1c0e42286b680331c0c00c46fd8dfa0062397c27504650a2603382888e5b041c03292608e5703e402792588e5301b498941c78d0a071a392c6b123bd1bee33791a8881b028420640b9813602e22ddc6710b7507f603681fc881f028420744138142104a102c06d04090806036820083ff01b40ff420380da080a119c09f046508b604f822c845f027c1174231813e08c2370c6b10dc11b7e35886de8dc71ac4371449d8ce61272290c6b30a41148e35985228a4b1acc292451f8d66147a1dbc06f076d02260358088811f01ac04745bf8ce216fa2dec6710b79128e33984a2893f19cc24f449b8ce6126a250c6730941022e035808a8d4319bc35046a38cde1a8a293c6b30a4d02f61fb80bc8d9f01cc96446a78d06475234fc05322f1192e0398d908bff01cc6c445fb80e636122dcc0731b0515360398d7e8a0f01cc6b9441180e635c21fec0731ad90fee0398d68868b01cc6b2433f80e6357219ec0731ab10c260398d60860f01cc6bd4305904e1dea170c0ef24190ab6379863682fb0bb4126417b82fa1b240bd428b89ce461a0d5c0f3035508de0c98067055e280a0f4c57508ee14920f1c3450d860cf20b8d0db055e417205ec0870cbe194c1828087017a469c17d8eb9009e48148fe808b063e013c043826f0d620c9406e80cf063a47f435d828b07ca0a6418340bd817a194c32f82c682cf1e843e3412d80a6468205ec08704de1ac419a83210192035435e86bb017a23c475c40bd855602f4043826f0d620cd419081a100e635b48b98eb900e61acc54b92b1041635a205ec6bd0d761b3c05e40c390761d2a05ec08704de1ac419a832125ae033c05e8eb9010e09bc35883350642032406a8902817b01cc6b68d7104be17f40f18d94810f030c77380c31dba059c05e80c305f605c42a6806b02b6197c32982c50f261ae435e833f013a1aec1fe933d03d247a406d80c9033e07f404381bb049a02e40c2814b025907a62a6806b0cb6194c019810903fa08041fd8155019609ec39d808a82e3059c2a6806b01861aec0b880c90116021c11b817303d2055211bc6bb086105c60b3854d00d6030c04e86bd0d761acc0b88109030a0fec0aa80f9011607a61f4842c8187059c03981e9018635ec18483fb029e3c047028e5b1bb204d405e8ecd1df6062c032933d0e4a1042061c0bd02ce01cc0618d851da2398418480f30652383c6ef810300e636141fd813300ca398496c930e818702f40f4933d0d721af41a18167046e0c241fd814f0186067c096c6532515030e0b380bd0d721af41a1933d0e4a08dc1fd8133055a065c032809d0d761acc0b88185020203e417080c302590b86036843701c2) (ReplayFast.packedGroup 6 0x22c682c90d1055e4402456c8ad230e247433488e9114e41a444391671226455445888310e7e1aac48d48b18a6214ac4868f23122122b68b388b109124104050809f230e22d48ad8f2312f222b44b48d9f132922b62a288aca2b7456c050809b118d1c963448724a31b14c4336918b85460c0478151778dea18c28adc4891162461c45a88af12e62604357809f22ee1bd444d89950c6e088413f915b047e082c864515b8a6219b48ad46058c1218128c3c48923071bc48bdc6850d4145e629e8522a2ef03448b9c02f03f9417629e8f00a03f3ae42c448b1a08222c445049658a824172458d16712ca22c26cfc22107f243da3d7c7af090d25962a388ad85de22b2463c549086122c606980d1019e009404d809d05de06040bd8d9f0a5214f408a88c6915f18444b248a389d212da244d01f11c2122470488a2915b19cc6fb48a3914619ec177916722e622c445685310986470441887dd013602740c0817b0a7a045479488ae9167182445951758136007404f802f03be0942785c4ed093538261768f0a8913407c4708e0911d2221c1779167122645548b98831091224328b9c09b013a151c0c1812105b5459e1778efc89131f7417790690cd214c4261873f0136027435686411222122429e915f822a060a8aad14d0bee12fc26189090bda243448c846f210f1a3c17f50698c16246a726c53f1c99382680f8e0911c14176050809b0861410606880cf01421ac41928086a07f13642cc4df38a6219a426187430e061ebc6f949658c162592704c2ef01a6034406780250136027416d8efd02f606046cf8115024214a429e88c78d5e19a446788c3118e232c3088e08a03f0b4c1778d5c9e630fe42874f2b898a3ca623684889e47028404e85391e453c9629987028c0b167c11083f90c09357604d802d003a02746ae817a9e4711c42924f218136027c1284f1f8dd61b8a78ecd8504a11e563ce87949e371e743014f178b46199a789c2511e23007401781de9b8b37143014f0b8136027c9994f078142027423b85690a4d3c16450860b11b93c0e3578ed4856b19ec15a470da36a214a15ac2b523821c3441c45118a9e1442780c0a1013a11dc2924229807601e498f82289dfb026c04e854303013bee3e188529df30bb414c83469c13130c2368e090e053bde72984868d471a1427586f10d453bce13981c303fd3bae1ec82170b6629c2773c26d1da13b8e02d80b89db32a2c53d836914d93b5e354860b0c2a47b276ac60b044220fc95d82e69da707240e586669da306ec0ff440588820d3c1d4874f08093b3e09f812e9d9b03ec12280b89d9719f436a496180a60222426c84d105d25362cf85b4928725344a1836b12c125361b6836712993b263349311229935ee6bd83a09d8f01bc25a4ec388aa1b7a608c43b078e30441d34ec1807610740534ebf80ba049a0b1c191020e058a75ec26f06353aee137829e9d731edc3a14975809625d275ac09f04ea0382759c27903f93ac639c81169d57043c8f3856906391db63b687129d5301949184ea7a4ae058a752c06100713a8e2d486910ccd3a7622485c3074539862268e609d37408c81284a9203d3a660ce82750635186626c84e10729154e2a986190da53a56180914d22a64712747c549016e0612745c26f06493a1e0f590d49d071edc42a4e7f8fbe214a73bc53f093539d63438e6d8dda1a82735d1ab06ca121a732c4710935397e3378e5e9cc30d641db439d816e094a1c9c39300460e7272fc6ed0d95396e02d84291caf0d4c1ca4e538f5e1d0a728c53908e21272726c46f09b21272724c2f905d5390e34984bc9c830e14237849e9c7b1bcc2cc4e378e761e743024e358cc216ec8d5806106aa0e52718c46f093938b61c585bc9c471bcc3654e1f8d260b1270dc54b0a41386634984df096d38561c291aa9c23169c01c4e0f8d8618ba705c547093538263ef84889c0b182c3024e018cee47026fec381086937ee13a83209bef1bd43654df3a606122431d91c09bdf04942504deb8b4e169401c4de788ee14826f1c29324d1144e29685129bbf18a40704ddd93b20cb26ecc4d90b253756090849c9ba31a2c3714dc58f3a1cea6e1c14d02fd13ce27991d49b7b09dc6dbc1bd045936c698891c09b5b1fc46d4d3032381144e2368512801f019c3df929b24364a8400781f09b4f026422287529b47007c0ec4d9f8a9246bc1778da29b3714ec292430b85c60c2a6ccc4031e5e0d4c8bd4d9580ba077a6c8cd95032236426cacd95207e06648434d95832e064c0cd90409b2306540c990689b1b0e8c608cc1100f50296021806501ce029417b8d89a4ee1c726c2c67103bd360e02080ef04320f6403d4d7f8a8606126bdcc1100f135de2b384770a3d165e27c85918b2e1b042c84d738cce070401c85a503c135c623b85370aba147a6b6c0eb008e108c05445d18b9617443334d698a9202e21aec5630b1d0d6e1ae835b0ccd08de04b8261268d07be1578237245207ba6b2c2af02060a24914812a82e305c48854d61906a0e526aec1270a8e06026acc46f0935355631386de8f0b06d43c2922103dd35461f380889a9f10f43a94d4d86721b2a694c03b07a6108c03c8d27a63e029a692c3dd00f21c6c3b384669a4318b43654ced81fa240e0288902998309c414f4c8b8a8a1b2a643c1a117e9318e26d8c4988de)) (q (ReplayFast.packedGroup 6 0x492e43c85eb10e9492626684c1099e25c4090887890e70f3422d806f2079178643c85f110e517762f086550bb948fe22d83cd00de446a22dc06f00d60f1422d923d87be3f3a8dfc51b085205ea8dec6710d95410e347923888bf19dc369445b87be0f14037806b08b616147c1445b878a01ac0378ff92086116c22f8ff7237a04cc0a68f491f0601ac0378f5d0316040c0368fa901ae0354754826704ca09647fd8fdd1f8e1b7419a8320a08701ac0378099012a3fcc7b7851b208546f603783c500d63e0c1dc813100de0f140358ff709fa3d7422e83d11fd224c47a4813510f221ac2f8838b10e5460e05b84349263053424b84fc8d131a2449850718e9e0ffa82bd25702c9411e1a783fea087035401391e6a0571a2c6c1464b81b2035403586b10d6615d43254bd38dea46b20aec0a717a6045a098cf430262057427384dd205540d6037806b078a3f3a814c06f00d640a2815c13300de01ac013801b024e22fc1ef83391ef604d4814c3c51e9136362988588800f005c0038d8c9ef701bc03583c51eb90ce6037806b078a3e0a0aecf4309d63d0c4e9869d02620ce40ae887108ba18dc43584dd01ae031c14f80270036049c74749d38dda45ea19ccf4309d60ce47a1415d9e86274c8c182d302ba0ce6273886882bb460c16989d310e21bc4098866f00de01b47bd845d0c6e18bc435833902ba4592813c417073517e603585f8a04314ac36b501d8e2249341d049d39e863e3c27389d29f1f1a1c1678d9e93a71bc409888bf22f60f14099806f00da01ac1ef8fa910fe082c1078f9713a63f1a7bdc06f00d63d6e1e283df1ff13d5e34291bc9e8f01bc25c496d9e8e360c4b64f4790e221a46c184c110d9224606c80d500de22442ba413182623d0e34291d49d371a146c1c06f08de12e24b6c96d099213144a5496d92da133c4a3497f8de20a2a448c4770971216e7ea813d1ead17e62c585f91e8a01ac3bdc1351ead17e62c5806b1efd162e2c5813b028240722c5d029026e4112098d23d10b6139c81a889109ba12ac037806d0262162c0a08137208e415c821458b90b648f4273903509561374448813311de04c425f869505de01bc036897f2056409c91f83cd128e252c298858b1006202c49285c70bf21f743d5877b091a0cc438d8d8292ff04cc74d9020826304cc477806f00da01ac015801b02623d047a18f490b8e0bbc81083bf1e8e0e6491c8935034e25fa098c2ef01ae0354037806d00d600a47ad8f791f063d442e3810305e208b41908f7b1f02097c0dc8197055e04c40fb4f5b826601bc036806b0056006c81081351ea63d742e383bf1eb60e6491c88d492873d8409a8f4a91df009c00d81269123036406a85750d661374255866f1cda1a7447791bf026601bc036802b00360e5483888912142427c84b8f8f0b8e251c4a7923912852246099806f02762244810507180de01ac7c28ff51fda0efc81048ef859e23bc43f503589ba139c91e90350266009c00d81271e9e41c409b813b20613d3e0358f651e9e3e22838c06f20e2415e1e6821111153d3e09a8f4ea06b04cc036806b004e006c7d89057026e049c81a523d89d62172854c2fd0f9a0cac82ac7ab10ad3a3e1788e8ea043252c43481a712493a6e09d8141079a3a6a7e4c13b028240827c7c3d9213d24c6037806d0c42178242dc85b10fd22461e6906e90b71bec275924310b60b3c340889111df01b4035801b005242a40ef81d9247223bc7d6820f05323f22477c06d00ea23bc4a781eb20aa04ec91e48918d023e3a42dc68110b648f449888911f1f21a47c7924780de01b41e6821121dd3e3e037806d00d63fd47d685c70bea21d491c8872912301bc036806b034e252c03a8ff511223eb2498c92510ce01d4037806d00d63fd44988fac92fb083c7c749318b8e17d449a9239126122462e385f512fe48e44be485b80de01ac42d8891111622240d38f85079a4282921c6e505153df67bc820f1ef947fe10882192121227e8ff889ea48314f4365523f80da01ac81382111e8148f6036806b1f0a084484b49d3803600a44e982d4a15301b4035923d1f3342a41088f98a47b01b4035820b042e3eb237dc6810df542c61068209216148e6037806d246f168c2ef523380da0c441604f1d8d8e3c72911c7170f7a0f1c1d0800900f11c16911812e83e31c140f85231821e042c0bf522f86960ef41d04e0b9c16049a916c04f01f20222570c05515c1489e8c783b6a44b11541db4d558dce3552910c0cd01961b74315521b8852485e1a9840ca4271a3437045198a32479a908c1c503f91f16200861d0ec61f120b4c50b02d1207e0c8881ea41f11e41b086669aef146c25d44098a7610246bb477f81f2022a3bbc2270eee1dfc30e520da40e199a904c4e10b1d481e2288361081d48162b186e91bb1480e39d879d0c0148060ad82e8a3ff23440e7887ea3fb188434486dea3f311bc8f9c6930ccd47b6028808ca3cb1a4c45191cea3bf150c2ca4f1f8d1a0c4478f51cf88ee147c73084bc8907190c24185b4a39b06040bf8057017146d62d191aa9caf16ec8d580611cad46be34984b2a35314ac2a7850ea3430bc405b824ea3330ddc1c480388e03007c38051958c1e073c1428240a30f0bf4196515ba192436c2fe90e2a2ab168c834c3b10bbd416670488aca0831a0c6cfc6f10d41) (q (ReplayFast.packedGroup 6 0x2f2e0758bca86bb1ba41ae4d2981d634a2408c2611021203e07a880e901301a440447ff80761ffa722c53f1e1538ee21c928e9c73067c8354e2b8a92460a713c6f51df12536303894c90970bf43e647cb8342212a17bc06505ed1f2607d87ca80e701cc3e448d7812a1acc04c8e3b233e38e404b8e2b267a389c93a8e450cb6194c46b51378052035c119802701aa47a493c806b067e0c24083806f0b7200ac35980d91e5e17ec220913700da0ff412c86b10322021c95992c7064945be334916ea4931bac95c4519833e146274dc4dd1d3547f6372924891671844459477f8dce47f2351c04f0efd172616986a2800f172400352c389b63562960c45704ee038246bc5c90bc6235a95fc6a90e754af60dd81fca5730c4490952b589d212d2957c033003e077a955c1bb04014aa600883a083e3198c2ef4007800e07c2953c45703421b742ba52a58ad2379a94fc36d1299467634885a30bb140a68ce83cd20514a7634982c6a5330db41b58a6aa4fb00ec93e4519822214625fac06b01f22fd294bc3dd0b0a119a94ac4710a414a4e3338835252316ac01c528f869a10641ff527d81ca1db403b41a5953a06944d4506b889e146c2ba4ffd8a860bc47114f7b8d1e176279fc26d03fd3ae694d83a090e321c403784c310f212d42a581309ad3031c00d8d688bc315240c2420d841a49f40358f7b1ec1116e2a384a085c314b42368486841b0b84106806b0bc2116c09b8f84932f0cd431b45e1841a04d422dc5e110b90ce6369915323810b8610682e1026a116c07a818b132d0b8619c82e0907b04547264339878e0ce22f0c2e1041a49f42f083c51079300675c858c907b04cc081806d00d63ff47d68f8508820d3c0c592c50e924d3c2e383a88bc341ac2f083b90056006c41e84df072920f6835927d02660834081806b082e10a479f8c011f0a062c41e4c01841a010c93e813301d60ce40c5845b18013cfe93e82e100d60f1479f483d907a498a945c64f0c9212f2944c2b70ccd49ee0c5927aa50307642de527f8a9210ca4cbc1ad0316040c4cb506ba0d649f61e682e08bc31784170527b81e63aa2923c6e70d95446e3db87a8a20b105c1ca50ef831641be08192c4a057063c0d64f5d83324b126a6ce5107292f3e2a38d4c89330f6424c42e185c23d7403783df21410b865e78f5d041a0504037806d205643bc837910502060b825e7cbcf20570f7c7ae445b8aee116a5e7cf5d041a01bc036911b21de41bc0818bcf064e0cd4815932e979f0454037906f02060504076803d0772035c063802b00360a7c74783d9248e44d403b83950e2612045e748438a8e0e52170c84305c149a629d84309ebb01bc035820d1f0649a47fa857700d601bc7ae818b020604d496292870eb603d40d6526980d601bc7ae820d1f06062c0818135258a4a1c3ad8ff501ea06b422dc57f08b5499e04b81b90df9498e02180e7014d49862a38e3082bb010c073815ca4bb1984250509d8a8a353623784a0841b08346a6906b80de01ac81ac8731fd20f447fa4ff780de01b47a5c68f0bbd21ce1e288729a9b0f646a64f498276498211ec68f097902a611e80a89a9b0f34106806f09330f7c89a420d89320834013801b213a3fdc7a483cd1e950cee19d8d4c9e9701ac7a54ff7878a3d26037806b1fee3d22232c7330ece11927fbc49920d60832477c2212291192e03786610caa12f224cc06b0932192c1e68fd28c9712641e39034893301bc88d806b00de48f2106c4990a963b1a077c0ef041a09643a98ea90e22001403b45e180de01ac1e6919c89330ee432585e111de3fdc379925d078e0f041e58599093244ea930c9fb00ed49764778ff700de40a292ac25f25551e1610487849fef23bc2f0864b077201bc035925d1fee3fd41e792551fd1497603583b924ba40041dd92551fdd497603583b907860ef47f692558de6166424cc02b003612642a08394a4a70c6c7ee4e7788de39da924c681236d44de03592490a0d3f3e09e818b036123be32591371f9e23ba925c027003619cc093524981b201b4035802b22fa48fe05e85fa9f9f01ac1e283bf1fda41ac7e948efa26e1784325806b00de3f3c0a688eea26f192c0379137029a0f7c8a1c3cd223544de32585e111df1364477506b892e41aa84ec497029a049a835c14d11dd40f67fb913707a6450a2f0c5e1119940ae1579132a0530f7c1f091428c97192c037806b1e933d241ef903c931b20c43ee848c8c970f3432549718d0a138c37791b68c9701ac8148f4a8bc301ac2bb845b0bc2192c7a5400d8f7a4a6c8c892a1001a4b12325c9710aee192c09885e1077201bc035909d1b023f3c7fb814d09fa12545e982de92e315dc09885e101b20354037806d00d612fc26684c120d625c44c684b52056360c2ba86931ca223ec84e8fa903d6226284ec5e12139451e2d185baa273198432a84b8a13b116c098806b213a4924800509d80d6116c7e983b9026224c4439c3bf1fd9205e04a88168bc321cc91f845b0bc2492a835c4cd098225c43478d828bc301bc1dc813107c20f641e6909d228e24c40a6913920d612ac09d92390bc1451e03791470d121a3c448509d80de4272925c873247e116c1dc806f079a0f841ec924b213b450c098806f12624272925c3d9077204c4037925312620534835813b2495494e1f0806f2285) (ReplayFast.packedGroup 6 0x60aa02c53d1cbd500e1b38ef6a80346648d553ff80c24ff68f78394a7f7152472f53f9839a09025bbc5330a622dda9fbc6a90d56352a9fac73f10a21b629f9c4770ccd4fc6227840e9e2f168c78b53ef8c4e18ba9eec27b03f9455e1d883f29e2f0ec47bd4ce98a961b8a66ecce919b92c9e23683f90fc313041b3845d090e10943cd87e0900b20148e04ab995724f7456147c788da1f1a57dcafb0bd62c9a682c46d22ad337e01080370729337666f85330a56337266fccdf0a5e3412695c6711e2d32966528533196133c61fc8dac96331aac695451188da144257ecb190c12182c57e4b1999e2184458c4cb5996a17ac2f68a6c90d317e4106815110d1348e69189e8a7db130c26384cb13c132d665a85f715194fae33d867917f14fa62d381d8a7cf01740c152d58a9202d496a4d23898a13246644cbb9a1e133465d4c7f8a6214b46914a5f94be31fa933c285065532365b98bb30bde28ca633cc6716e62e942608b9098cf319c93384cd16cd319e5b584c71711297e2668c6693ef297c2f68c8c93d328144f484c113ed4f961068868a5eb14c497a53e38cee19ec33c8c0ea7c32ee42a78b9aa7bf1ab43558b9a8c9703542ba864aa7bb18445c04b798a6614ac5bc53db813a026c0c153d9907e1fb48ab52478ce2491a9ebc38b1a030d4c2074b079a0218243058b069a032cac3088d00a7ab134426691c713d533fe67f86090c162c1267fcb290c2233fa27ac547024213d425153c98a8e11bc9e453d383820762695c6a90d5a34aa9e8c6ad27494f3e2d185bca79b0d4c209531d88de4c729e5c4dd0d4d4c7626e931ca793137424d53c784da18c2675cceb0a5e14ac6794ceb9a4614cc6754bff97fe322417e8d2ca78b1a442d58666a7872dec2978b94a783151405a838d08694efe37a91de990b19a46d84c7588ba161a639cc7318ea14bc6424c738a5614cc6394a5b8be2296a51dc5f314754ef6347929295cb181c572539781be4e5a9ddc4510c654ee63489292a76f018402e84a0a76b18940fe53b3850a45c290ac61519f2485476553b18806104c22892d725014ebe37a862e96172c242958b0aa377183c39f48138a5a46ea3d7c7af1025476e2a491daa3770db48dd47bf8ec61efa9d6cbb10bda28c29d5c60d06da3bda9d4c4c106d6121a9d3c6150cfa1b4a9d2c46d1ded4e8e2968531172933a629685350a6233a2572c60b15c94d969a29364a7431144317539f8a82163a9cec6590cc617629cdc5350d561e829ccc6330bba16ac3945397819a0a7c31953958c0e182c560539389862e82708c5bf0b760e3c7085391839e289a9c7c6131c6d4d169a28636a6ab4d5431b538d8d220b1a983c7ab260d4e2e27587faa7132d4c2fb8a20a70f198c8d5538588ee46ba78bc6931e2d3bde3368ef6a7071a4c25b53818d26228a9bfcbbb0c2a2eca9b8c68f076212ca5b2d37116c94df62fa8a2e9e574a0479551d58c2618ba27bc4f723a93cae9b7840e9c6f09fc31947a186da182433687430e0638dc3d087c1084e08ec795537b8e761e7467c53798dda18ba9bbd1470bba18cc8ce8832a6eb07348a353738c0e4dca940c03700464a029b7c0df019a4dba67cc5a10c2a180255cc60b0c122ae258ec27f0c6d2c0e58e860f0c1a2c0a58ecb1d0c2233e29b9c60b0c122bfa9b7c29f26dd4a061b0835325014dc630a8b5ea6df114431a4e539ca61232988d31117714db62f98a30889b0d64226840ea6d728bc51a8a310c2a3b2a9b4c3eb00aa0fca9b2c4510c55480e355859f0c0e480a9b1c5a326c31a3c333535b8d624d6a9afc5f70bd62a8a9aec11d00714d6e34586669bdf15141c68deea6b319a43358bac9ba31b9c6e84ddd85ea37729abc6e518a5256e106895aa6a708344ab534d841a24929a3c2fd1bb9254e1068952a68719a446f531781b6037498b515fa3ce457a9a0c19d0641446e88d8330a67f00d40118126a6770e047155333a6764702998c4b30cc23dea996c5f315614cae16f8e78a65319fc17e86d4a6470d84797531f8de618ba98ec68509654c6e797931986c20d4c8d541cb839606f42dd5317846600dc7974dad8cee130c6d6930ca62b11ec01c5313870246d2988c2fd1675483e9078f2ea61f168c34185d8a61b11b48d4530b88f6199a8ddc46d2376144a984c4bf096946ee8dd8486a603198425e52ff88f6390a97ec66102254bee23d8112993301840ef4a65993e32642f68a64a5f3008c0ef52f78de6165297ac4c309194bce01480d704654bc614b8252909b21348e052ef80c210d21c1c38308691e9e6d487a69bbb37748a652eb87020fba973d03720761b4481c52d98cd219b45c852d7853245da96ac38f08694b3e10688bea59313042618cd0928f08344a352c78cd638da95cc2770c61314e34086e2989b313430a8c52a53f4bb436a4e378d56181c2cf8e36a52f1aa4947c6771b6149e635786ab169949d616b8eeca4cf13042618b72a4471aa43558bb8a3f3130c26289ca9e9344dc5e947c581da3d22222c4450f893a5633f8e94846f064c11b51e581e24a5a8c1c0f1244541ae23b91e48a0703b42814c1181e23042755c1a11d550c2e130830a9acb065c6b241ef84ca07ba795c607253d2fd604d8bf492db12fc4b640a9808a02a2033c06724cd21ce1e688729e1714b47954169832a05a277cc67323f1)))) (q (q (ReplayFast.packedGroup 6 0x21a4a4582df0d46026c3198613244a52246128c112902317401c92ff063a529c0bf8da9116205c404b84431496416c81b90d51f9a42640328199026a03ba525c2fd0602292a62ec20d1115309613d81fe9823438488f91291fae40e4108941490d30bec04d84ab0cce48c44348038884f19c4178804904962f7c12381d5016e38d42134bdf8de6388c3188bbfa3c6021a4eecbbf13ba13446584bbf8996130c4f048558cee505a213c05b072a0d441b286a30c6618dc30986b910aa40a463384268a13115c0f480db0c55109e35180a316ea109c2a591af063a4aac16b90df21f23f54881911d221e025c0cd8508884f1aa419c87bb084e332242ac61300b60e541a891a50d4612fca4488552916390c18e92ab05ae0aa441a8675177e2f7c8e08c7b179a440486a910b1f9a416c8848099033214225efccdd105e4544a509486977f444419c8bcd18f5215635484bf0c260d94051854b06721eec2138cc91a6e17bc54f47bb8da61b6433e8c5d05f2326a213c85110aa1eec3db8b830a662efc2c3842708ba182466c43398cee0ce25dfc8550f6e4544299858708ba106c65c866d107d273e61294851945210e31d8486906f169c2dd404985e21a8c33894b10092388c3e2c2df05f506962a384710a4a05cc72840499a460a4c12294af06fa52c402d80b710861a8c04d846f139e125c41b82df0b7619542d381ff097a0edc06e832129124b9c5ef8ce7177e1b4485d90d521323f3482d80490b8a082c0d2857f0f892efe87190c11fb2418c8898bbf21f92f7e87090bf21f63f5c8309111177f082c2c58d64939f16ec32a85a71b06529241bc54b295e348c14994b100b602dc42186a3097e125c25484ab05be16ec33185a703fe0b1c18e903b2912273c41b8a6517be18541808c1e906f20dc5e649cfa21242ec88690d5206e3f342e1820b0092304241bc677238220bc41b91510f6e212c8ec82f9139e2efc5e28bbd034e14cc648503ba1c643048908fd9225640ec10594158b8e00f46084d2380b602dc421863297c3308c1808be0994344342c29098992311742c649e99a4627a4a0a8d0c98fb17b44a74c259946309463e8c91194219a435785330c1236c2976c2f9238a4bb417554b1a38e52be02d80b7189f0e542d285ba97bf2f7c30a8bdc96cb2d945b04c4d989a313a6e4cdc9186d339e89586d122192c9e298853319cd084e3048b26840f084c1038fa2a53f471c72d484385e219c4527824d0c5a16ec32d85a510861b2a527c2770397072c119499f94ae267c2688a4e9b5311ec0ad8a21097a19d4a50929f10a636a452b54ad82d604640bd54ab8d2611ec1538666a95329a464e85ef18e1528636a94a10da5529e51f854f148152962a3914b0072047424e4c7b99ba31ec6474d498bd6288a665ccbb1566336c2f78d4899772dd42fb8a34931b47044c68cb49913332c6448cbaa9474a9c3cc4c39987230eaa50d32905f22f142a78bc2987330e41b38c2ca93f02dc463549d85f22d1aa4dcfd524fa405a94fc2f9253e0baaa4cc4c31781297e52f8c6f190213046474a5f94be131c2618c6a9997336c68f84c11a79322626384c3199531ee6448c7aa92f0be41734fc3a1a242c47e14c1780be049a5eacc1706022f525e6c2fd05f22f32a4acc3b188e30e462894091859524e17c82e725da1b62644cc890a9e323aa48c2f9120d523e085810d0ccd37f62a48dfca903520486882111f8552368f3817aa91714f428f548997762ed447dc5ed14690d8e23c836291eb22242f68934910723d444185ed11f531ee63d8c8919025024637548796b62d4c5ac8b5516ae153ca0454858cf23272711c5431c45520e23f8520a903083c10c8fa2a84f02b41274af185e202b414b824e880f10c46cc8407231126ce5b884d3284d26c64d984c7099626c24d9caf109a626caa3fc68f0bb551f61f9936924b122ae10688aaa8f7032c0648322a8f30b7c16354778b3e1802387c4510e1d51d617e832a8e131c248a6546786da519aa39c4f91c7951c62b1877ea6e714b49b9546f89c21662a36c2d50d4151ae2708e3ca8d320a405544f78d0613daa33c36b1959519637491dea8c7151c24e54618dea0d0a90cd40f2431517e37a91b3068d4f66355852f27b151763478667252316a4948545b86fe10b24d2c4cb134951662f98aa0a8af2724a2ad1c7171d213633b884ca8a71f042da545189b638c250dc5f31435513e1d883ea9b3711dc6cd544d8ef21e92594c60f0c0e2ca2a25d32108c1512637386e2a88f1b9c310862ea88b1b9c37052138dce484aa21c5f3147951062f285f315392c3e3078607161d50fe37694328f431aac3d0543d816a1782387c0a10e1d50ee16a86faa873137471854378dda1a0ca1ac2d10d4150ce342943189ba46da3d0c3f90f4150be2988b0a95cf1854573542d8b3e180a683c5310a56341a5c3c5310a562e1aa15c1cf13393c6e39d859f1e3550a60108033024d509e8e389c8a6e70dac9e84b03a6e62c0aa12c4b70972114c2ba542382fe0604a10c057024d507e13d9210a83b46aca0dc06103b1506627d91fca82f47048a986d4a82b133c65c44c989922daaa09c669252d4c1e0d393070d6d5046376828aa81f113c201540d88f2199aa05c7370f71407e0d3901ea8130d9c22e84c12393472417047f18fe21f7c170540780b6) (q (ReplayFast.packedGroup 6 0x44ba584c47f02de2b6457ad3f10a492b6629e948b0a42103c0b7918e942301244a9c5a52355252e5b28338917f4dfc5db4869a7c2153c30a8b9883eb26c450841a58bda2bd2024c049228e0694379894b049618da0d2c049228e016c04d867110d208d40fa81a500b622fc1ca80af10d208d402491470ce207640148033037e06ec56c829f0c6618dc30986b91cb6016c1b2809b0d1e4ef4235847716322c245c88c6712a52c2665d8c670ef319dc700882f22a21b5417982cb088a1de245fc869046a01248a3805b23dd21a6024914700b6026c33881f5117e21a40d2c54707160df477180c70192033407d94a50c6e00cc0df86b90d864f5c0d291e702fe12449de486983ea22fc02485a3228e016c33881d9006e0e540578ad9053e21a256cd1470376168c312947e90d3016c0ec81bb06ca1a8c31986370c261ae4592846b0cae177c2578477165a2b6450c820710d12b66633867723820ce4418882f0fba45445848ad90da92cb665d8b2c964b016c0ec81bf006600a404d93bc917f01248a3805b0d46026c0ea8b2506fa52940379029117d2c9602480b700b60e5471a8a6586a20a82247ccb919b232b45ef8cbe85431a3c25c41f58092451c02d809b0ce207d41c5848f05423b8c06380fb0c6e1ae40ec8033037e4ef2150c1f5091e0df4024805b0541297634884270ccd292e5e68be08543451c12586370d72168c0ea82f10ce2151c04d8ff70d1e00e4918866683eb01242d191470d1e07d412580fb053e189413685da83eb012434785a31fee451c02d809b0ce207d40ec8637006606fc0dd86b91ae6129c2ef41f59cb601248a3868f0b463fdc27e84bf0b82016c351809b0ce20bc405b80ad03aa0e548d28e3506a217642ef86130c4a188c0fe80e108ea18dc96e8187033e06842a5856b0d824ef46e182a119ba0904a4a8bbb18f6524c17c910122163f34884825703e9090619c8cba8093012411a82410de6252e31b93452671241e17c8bbc8ef319dc8e08339106220bc2a587dd22a22c6c36a8bd505c231a42fb8a5c888b19dc8e08339105e152c8a88b1b29410906024823504820e2c77180fb182218ca202c5f70bda30a2120c049046a016c1b286a30ce2396c120827f01f602e414f841706f6035c06d80df04aa09ac138826d04de0edc91f877903b206fc20283b71cb6319c222879905ad10160df8033097e32c43cc8d371632479c16b8ccb120e10144a58bff18fe11b44a74405a1ea420c88590d522124444889850b0bfa171420249078cee32d48e0883110721f743d582e1120e27dc5328bd7231a3062483c32b28ea4d9a3bcc6a3013616ec70886630caa0b2c16b87792271111689790f9223a44941a785c30bfa11123bccb2509f9090602482350c66016c72d8c1101720dec31b86c30d82241c6658c9b18ce08d402d81cd182202e41bd92250c26396c1b286a3149640a41208cc919b232e46378cd5185a14c433688aa84831aa405186690cee0ce48e0854b10621de43ee8cb505c2090439f84870c1611aca458cbc84831ad4298824118d60a145374a4b846a016c0ec81bb037e396c5df86130d4619c46588ce71a460b5ca408a4a9a4713f43cc929d04fa4d046e14ce786ca1a8c33b91c1106220bc3ee91510daa0bcc3cc82d7294232d4a4082e114b932c669b8b1a993748945df809b1935292e5478a9f148e295c8c68aae9473292452c82f514d11bfe52586ff147103be0778f912162429257dc4712915254e63f894f9dee182c5db494b99020be461d494785c22a62492c0cb01920c82483c94712b64d0c1068925120e253c4a589530a6222ae17c8ed68a332d3c1108bb68093016c35186710092146407d80b9053e10a41c5837b01ae037c138826d04de48fc7078e23115526c657d85f7196122ae1db86a30ce226c40ec81bf1a4640a43cc82d7115634dc6b28ce7225135961e2923c9a6f129425581c09a472bd450885ed15f126c6351809b0b763844331865505960b5c45589b1164b04640a84ae78d264c2a4d8c4fd13622b9a28cc0490c6618dc35c85191cb610a490385bb00b607640df81bb0d462c9477c82d729022844658c5eb142d2c9657c8afb964a17bc50c48ab95f62cb228cc049115618dc37986c10d7218cc02d86a30136304405c838b06f6146465892ab05ae52045064cb18c66489431b86f30d821ae464dc5bb1c22198432a84bd0a13142422b819f02de15d228cc8ab0c26016c1b28671193616ec0ec8037037e489428c8b1b0d26199c235930919962b1433b8cb523820ce441887dd16120b8458945198a12146434981c09937016c04d86610cc616942d3922500723094721850902de528a648c66927c636c2213c2a5084d2b9e897910f15ce0be456d4add8d26509425c80dd076d2b6e56d861515b92b9e5738ae895c7040c9974ad995b20be45714b09a85e153c2438b089823032c066862a963711dca4549b1936227a2103cb1b0a9e2c52077c2071f850126024824b01de396c9dd93d697bf18249e84475872a0d447214427854e00e2077c0490b6e092c0ea82f100b6026c338842706fa03bc23a914b231e035c458c62b0c6503be5ef80ee90d321a486982191f6121a610782111f9503be2a3805b0d46026c8e382df05f603bca52849d01aa0364763817303d103be8e382df0a8e016c35184bf092e) (ReplayFast.packedGroup 6 0x1cfc4288c65104638d4103948b0a9622fc3dd420795b64b6463d8c39173a2e9417c820696a31b0c0c24b2785f2499a56dcadb1a1a14cc6724adb8a6214d46794823a502104c0cd8c6f27e21e0467347e188ba14c43f084250c82208a3bcccd9226117865938d0f0a6a33d219ec0a1067907d62f08bcb009207d43bc8c650862451c63291b5071e076401789970f92256c5a8477995b607d62f0819b03ea46d48a385a318ca0e3c4cb81d903763314a3f861306ca1a3c3bc4cc5a28e31948da838f03b200bc01489970f922d463388cd713631acc66241f58bc2336c0fa8b1b0bc207d40cd8e61271211dc72189b11c0220bc8a8885526522d42673ce3529164eec6374cdb8a960ce44d8c6130c6507d633b85e11796012466b84310bc22f2c024863719ba1b0c0fa80db01ba22c20fac1f50b7e46ac3e485a723ce4f9c0ec41f586ca46948af898c834b26c40d281f499af4a049dd8f2e997f1acc65f4ac985fa0be45644cc985f20ba265ac6d121892ed60a482de96a30be465a49cf818a034414f494b8b4a395a2f0c19b0f022f2c0248671129617848da914706f60e3c3e4899703b200a40178cc9086117864a58bcb009210c42f089cf238219e466b85f71559273e2f083f71062206c5a88bb517722b1c2d082211c0917860cd8b11139e252c13f8bcb0092178266cd13d0da244fa65aca370bda2f222f0ccb51c0220e43d588310fba10d470783650bc2045497a949d0655273e4a5819b179601249a689cf0862451c8da838f03b200bc4cb87c906f61e043388cc99e5e45f4662c4772779273e0cd94a903362c444a58bcb1c1e066c70088310fba01242f08435022a0d9465a92f516b5252e0cd878118522f2c0248c6518de2c444a58e351c1e06040c28109022a479ca45854b139e2b6e5ba85f70bd62ab24e7c6a91c0219dc19c882f196a45448e282f91b922b6c62686111be5252e0cd8c6516221e046378c291796012471a8e0f139e06040c2810923ce522c2a5894a997f109c6584cbd82de520a658c47723e532b636593270301326e0f4852298df4a04207478181be1e02632d1b527fe451a623ce3902f52f2e5e58c64987333fc61d8c3927a2311a632c6c10c6d30b665a84c3098e33142f68a6e947f380465a8831105e1f748a882e126522f942fb8a3e9853036c91a4bcb833615242a386c1179618bc58893ff2369304e4928eba9797066c36091470c5e2c466088cc08f03033414f419b8dea0bbc02486710336151c3658b110dea151c3c04b15a5023cba3ecc04717951e0633882ef0d96196c28087d90b79066e37a82ef009219c40cd87810d961f64588c29924a20d0a57cc411037a08c23ecc2ef0302061461487d8932f198c0df941c8f03066c37a82ef0092265c14c81d50f02093a508c19d23cd265e2a4819b0f92265c75f811f03b200dc2d383952355265e29e854903361bd4024817b0f92479c06e819f01b638d4317862b236a1a3c030839506a212f23e4c0331b4519f603091aa83371bd417780490ce2066c365865b0b7a140689b8181030a0274614810925c6017c043833d86a600e2033cd1f00ce34f20cdc049275e451c2a4853d0dea16ec2df86370b4a469414a83950c56037402f948c80e701cc8178f4d0276408a039c0731ec605048254073826a04dc7c340679a96336c68182131a59012602486f50ce20bbc03385470d961acc32d80731c5a4ec402486f50ce20bbc2a386cb010e196c2de805b1c5a066c71387c90171066e02486f50ce20bbc2a386cb0d460cf2039c0490dea19c417780670a8e1b2c35182fb132e1bd433882ef0a8e1b2c9a58411012e1acc183808704c20fdc9d886cf0bfe105c05b838b00d210ec940854d00e60eec0cd822503e5081e67f82070a9e525436b863d0cfa3b546a340678092019c28085490b7e016c62747fd8dea0a6412687818e5e0d0a103cb05162a2c441038af88bf7146456245018dea0bbc35186710d96196c17d85bd1cb60cf6043833502f34b7c283406780920bbc351867100ce150c71181791421089e2fe822680cf016402486f50d46019c0bc8549072a00dc14681d882f3396c37a82ef0ce21b2c17d8997010d019e9a580490dea0bbc3518671236a019c0bc81730d96197432982fb08220cf427e8ebf006a1ff425c433d8d66194c32e830902660b340a692ab067e0ff42809425096e06841834067a36a012437a86a300ce1524609828d853218da033d34b00b21bd417783270ce21b2c359854d05f6104419e804b185a076411a80b705324ec428380870bf6095c938834d07fa05fc959922b051a04040338780985b0bbc0bf8c29806e00cc35991e72456037460cd17d010d0d7e1af840c9827016405c80fb182245da57cd40915f12ffe2ae92f697c34a7470f8bdf84f207fa5ebc27d0c552f0e933936a96cb114c1db464b82d6044a024cb6500b2192c02481d90b4e46aa434c86917492f0663282f518252efe17c832c8f8f0bf43688bc317821f1c5e24b2d958a499c519464b809219c4178864b1c46284632d91aa8c972cb42d38a11016602dc04d864b16124b3c01c464b816e2cb450885a7016601248da809b16ca092c31b86c10a132ef420986550cb6198432584bd0a1218ca325d18f0c9600e25ded2250c652d9602485be961314f45844b2d809246aa592d12d0da2))) (q (ReplayFast.packedGroup 6 0xd560c181a505e201241aa87a393621cc60c2818102123afa1aac19b03060b7c0d282f100921b0429e854309fa0d540eb81d5011a1e8c4b68ee70e621f1c61689e88f8f449486f90171faa4464210821107b229aa398c413080600d475f87308f470d540ea82f1234a305c398896d0526267a398c0dd2919060e0c18c8c880f2f04651435585e226c20c1c355034a0bc402489b303ae0754441824f013e4bcc11980df030649fc8d586610cc61694991803902de1e8a0c1c355136606940ea804905e2220c127823301961cc413a92f31de6027c338840703ae1524099823503360d941bd8bbd0072046423d818312620b040ad816f0f8e253a441c3550a92012421a8049033606941aa89b30ce20bc420381d503ae0dec44144078a921394203488386ca3b9c34f82930a9204cc17882351162527c050818102b64d04160894f27121f1c0b7803912b60bf444147c7985a4f8c8e0883127121fbc6658a3f05f21f1a458c2d7030222c44a5809d00de109a4a5c8b10cca24c2284d337046609dc31944458de6388c6bf8181195a1acc08c8a1101ba100c043435586aa069417880490ce2111437984e50b26159465644458092066c0d2835505e226c40ea81d7026608d422291ab0cc619542d28509049e0a4c34f8ee711620b1c18e894f12963c04584803912b64d3410694909297337466589f7290d22c616b88b10301142604f933725e600e45848508888b066c02481a506aa38d417889b103aa075c09982350ce20d948d285b7072a395c1a8894b049e0a4c34f8ee7247e24c4616844503024d0416093e305523584255948b02a2337408a898c92630b5c34984b9126206124a5d337149e18ca23ac477007205bc08c92310225111634f8ee71faa526c10890de86ab0d540cd85430a7a14a436081a505e208d402489b303ae07546659487129625b434f8ee708ea11149c3929c888b4754616844488eb04cc1ca8e3506a211d418e894f13ef0bf417c8b2e929714f44a58412936706941788049136320dc3bd494fa01e43547e6821124f90d561aa8953129d267e315862e92db093c95c8232929f066c02481a505e20d5443482d72356150c29e86c10cc2198c56e8637029a0a4c773817b11634d043cc486984a2094c2de82930b4e08ca411c69328191e8e08c811286ab332c0cd82d70d821e8c011835106aa11d634984750972152c25f87f1a3aa0ce23d1c1a505e201241ca802103ae1dee1288253052608ca0fac7f1261906960d291b503ea451c0308bcb009219c43e481d9132e00a4017877b0a022ad20fac1f5179612fc71e8c66880f1bcc71186b3080e163a31cc221047d10162ae8de6834b069437981f5097e2f2c2cc41a5834a07d425f8bcb080a319c0fa4405871635620d2c1f5034a32245dd93d5174d06960fa84bf179610140d28e6518cd069620286b3033607d425f8671034a4d4c5b18c671e4611c41be8391294a169c5a782f9129e16ec41187a303822bec8a886750a9647120d2c405033607d425f8bcb18ce3c8c2388e5106fa0e44090882315f614942a58b6502b6069425f86550b4e25b4a5241a5897e3944090808d05be19dc35986710b76265c0ec81bb196218e40d288692902267c9768221136521a613f90a920522cc231cc9f7099a13444eb4405833607d425f8bcb0c723564202463990d2066c361863890d3066c0fa8bcb009210141c8837d097e060404e88690cc219542d3849d294a04844b648698b761f248f380db01ba30a4458440594be30b443441f59796066c02481f50de626c42029147236a018433881f5179601249ff87c903b2265c014802f149a1dee35e8ab48b17162c7bf877b1e892ad623793bc949b1404711440583ea1bcc5e5819b009210144d8d18126de2ffc6cc4639917e383a202c639080922fe58886368c73066c0fa86f31e5618e467f8d7116c62d3c17c8b9d17662e0c5db83f9242918e60cd81f50de63cac0d28d711c0220e43d588bf0c7219a455a9297168214bc5a248bf8cd222ac94b8b590a5e2d5231cc2f910aa4c1419541f583ea101665d8bba83eb07d40cd8671080a46d48a3838b07221f244cb81d9005200bc31c86b308e24ef231cc6a9117e33fc5b18b9d19d62d3c5d282f9129e153c3d287a30e7e454431c91c4917f1aa43348e010cee20e43d588bf1362293417c9267157228ac514852b1b6129363348ab51b62293461f852f18652ad6308860b186d29362958533186126c6700882f22a22ad417c91d9157e153c55e48bf9c0220c433486a918e62adc455873e880b07d45e58049080a0e2c21a4405833610145b18b4f05f2253c3d1915117662edc9bf8eca880b07d40cd8e01105e454420281a51362293457d854b0672476417c86690d5222fa526c7bb18dd26c60cd938890d333fc3548ceb169e0be44a787a50f461cfc8a886390daa21a48e2494f85f22cb245fcdc9189a1844299928e880b380441c87ab105e454445f81a5129e101452985eb1499253e17c8bc2917f19a463981a5252e22ae308860b18f1208e9eb87bb88a24e5a103c68f261507d60fa8bbb040e07d49fb93530ce2208c8da914706ca0e3c3e4899703b200bc56289b10f75208e0fa819b158a4b645c88b63174a14c45a78bb311562eda3ddcb9118fe253c2368b9c840f07d45dd81f527ee066c67f92d915b6) (q (ReplayFast.packedGroup 6 0xbfc5464d118ce219cc65983b11a21399636286bf0b31394e34882ca9c5b12f425b84db2449389e35791709c3319cc17891c2940700845014d7b9af638c2702c3b10bb1256e4ad80389bbf1a2c2b986e29bab11dc1af469d873613b41cb43378d3a0cda0d7c57f035d37260dd8d949b8711bc2e94db18ce61acc29c86ca9b53153c22f4c8d8a8e3232458c04f1161368e60c8353010d36662378e189aff393429f84d91af7017c24d4d7386020a8c1734d718cda26fa6acc109021a14826a5c6c70d8a05fa64ed1090b8e4352007c5c7001d307e64e8c1f06022f72003c449000d351e072807a84ef09dc119478fa2920bd43c74d2d8dd60c5437146efa0aa461a277c6ef09de46da691cd2321da170c8784d238b8e17148a04d0f839e2eb2686c05327a5340e8b980e099eb00fc03c485b90b6051c09d905e857b080c0ff82bd038933ce083816499d70bbc0c04ce9889e146c90b4ce79ff2142c7f94cdb889e485a66cc03b00f1332e00f8cca99af0a8c17441e180c200e41be81e0999700d41cb497b831625ec0954cc58eca1c9a632c0532356077a54bc0f5152d09ce0e1827303f90a3e0288126802f34bc68884c31a7d003e00783a30022005c1474c4587863112582ccb50a4a14842de8aef86a64fc23dfc5c307521efc30e4a1395de284a57fc43908c5078603081e095df319458285ed0be617dc5808aff15de32f61d8868f0b4646d465e914698cb284ca1f941118c932f61c492e10bbd319657785ef0bea2c046328afe997716a41d985de996b1984290852506c24fc2656cefb23891f96359940486631f943d58b1d066132a6227840c994b199432c84b6994715540b292570fed312e6258301180532368a5849a991311ec25c4c7f85da0a64a304c7d8ad22c6a63dc66b1e351c3633f870d0f9931e6220806901320644a34934880330d34026801883cf018c0f34c73838a080262ec19920dd314e223922e989f10ec917493f88820d3c1d0491f8afa063c28148ff859a48ca473c539252923461798ce891733d3c45c90310276409245cc1370282413233ac685119a19d446f84d109861a3c96788d5118a217446884f48ceb19d434288de90cf1a1449d46759172009c00d86950cea152c47388ff10ce4d343498ec709b60b64480c1270bf123fe45c88e70cea152c03792b52699239e33a869511721a4c96788e7189d23ae151920091cf22dc2a588cd01ae035403786cd05fa0c8c95a885d05b2069c84c467591721a4c345867511d624fc4268301120119d6349868b0cea4704417915118a6247c47f82f911cd247e42582f5123d314e42688e2989f1a2c4714c4d8a8e375261fc2f3109930e62a391ac851b1bd414648d1a59e0e142f288d09173036434580d511723b1c61c857491731a2c34786930d0a035c06a806d116e238c46a92cf09d20c9445c830110fe0b6c7434c3985de192489b853d1bed30de345806f186311dc6184c3389b6360a618c569097930b63318655058d2ffe2738ec697eb0a8c17a82b2979749742de4bc3870a46d25e0ced304652ef62ea8c24861710ec8c1419383260c2a5bcc13521dd2d66303947696ab181ca164b458a8a516a5a0c6b1248d2cbe3768636965b06845fa40a981d202a2452c0e711491b7e37286de880b14dc2024add8a7a32f256dd19f010d1436356850c957b01949414819812a2062006c06500192ade1e9804100f12ad609d9183078e46443f98015000a35ea535c66b237529962c38e8323890a5e3368e5285230a5c14880e08dd31ba42b18594949f14fc90246df8d021b7c13e8c52949b01440444a3f80be0e524fbc6271bbd0c5618a831301c126ce9aa862e9363153c3e6499f815a4bc24c6c055011925b602d805f02f508ae04e822a92bf026c050843292b7109c573494f8c9650924a5c3b51263188c7bd48b181f202e2441cb79278521a62d2837d23551f1e296853512bd1e8e62785be8e6314b49e845d38d2612e2284c6630caa0b12247c5d30ccd11d61778d7e888b068419041a5994a14c429a8ca883071a442ef4049a18632d4863402b834a060c8a381d5005646d41c8837d0b46151c178804906aa111424b8ff72949111617881848483019c12741838306069402482f1048221a40ea802b06aa075c2a3914b094204744a9803884830694178802b06aa060c12043558a8e4f6c0908d5c8483069402482f10a8e0df40cd8391007204740c2419b8b4e07542dd4183a6a6083463e8c5c82234cf403385da8057069417880490306451c2d181d50056093c033933d28fd019e31282328057060c8da802b06f615248a381a505e2066c02488c70e62451c34f81d503ae0bc433880a102220bec365806700de11d48cf4111a28e07540eb82f105ae060434892390072109ca5681111bc64b6c695402b834a060c8a381d7236a066c3388e3500560bc404682df05f6388c27e8a65072900ae0c191b5034a451c0eb839506a238d40ea82f103360124338802b088a1424127869f12620bec36580678c5a4dda015c1830b4646d40d2914703ae0e541a8802b006238d48d281d506ca0bc40cd80490ce21b0435d85290a7a150c4b6869f06aa3d2c41993b9233a0afc3098159097e390c2a5824100ce525463d82f9221a3594247435585ae1a449dc82b90bbd060e0d282f10092060c1aa85490f45) (ReplayFast.packedGroup 6 0x156e06880d30c56156a34ec2e3120a23a417e89208ab70344017820501423eac04f869c8793034401782050142027c1e4855b1f561a7634e8fb30b86262a2adc5c7131e1b948fe85c7014200c400e809f051613744a88399077e3ee47f58ff104be11041a785fd0f7d0f261e485c71306263c372828b0ed10f26068802f040a0f244c786e50ab647f23b4c9510bea22522adc031003a0a2c26e895107320efc7d343c981a200bc1028f5301a200bc10286cd07fe3ec436e809f1f3e02747b38fa505c6064408380a11f560f241dc893f1d4e1ee21e4c031003a23042f383c9077e261c7d78fa709ba0e621ffc09d1ece06440508fab069e1104018801d0a16156c3fc87f72536155c1d083ff07720efc20b83971f4d195e34584f781a200bc10280cf064a13dc47c898b1332246c2e383011f4913de068802f040a034c04f862b09ee195c34e85c711ee264418089188d3b3e7c2fe8fb28caf3edc2fe8fe689ef0344017820501423f7c7af8fab1a460abc47b416381a2033c3b4816309ee1a4419244f78cae13dc98085df02c61da46738e6d0ed2195c27b8987133625e444d85f512b21a744c0854f1fad195e050809d22f21da40b186570ee23c8c35980d3019e028404e81e90a760344067809f064a0c847c78e09130e25cc4b48995123a22d41b682211f71195e050809d0a6e149432b86610bbe339c34e86f30d42261c44d85f512b11dc679180a10062007404e8d9b07350e8e1a78441077e108483883a289ef1da424480d3019e00c400e857502d21a3c3a684f709c20e64439895889ef259427b474d88de136425c44f792e6261c2448031003a0e6c4b483f106da25641e48fee89df125c1cc41638ed2170424480a10136024404f809d11c213bc27b8d9102c63ccc7aa8f651ebe0984223834f1ec201a4075877089ef13bc06980311832033c050809b003a027c04e81691e461d344048f391f7a13dc0f486c10a760a2c1cd890f1f7d13de04f80a11f7a026c79c8031003a13dc1cc887d1f7120260b48f230142026c018801d013a0b8c79a8f71101213dc1cc8f6d10fb10bc439894490130274050816901a6033c29e81e88e9b05a479180d30062306406780a1003a027440481e90d8214ec145839b0e9920267918031003a13dc1cc874d90e624220b4c0d3019e25c42ba416389de170404f809d02d23dd47e082e302c602847ff834f08820ea20b4c5c1014200c400e809f013a111c0b48f711f7a0b8c3a683a9074e0d2c1dc8feb263a0e623a6c09d01423dc40b1c7b924ae058a0b4c5c10136027440487b924ae1d3445e8f3505c6041c0b4474d90121ef43a69191088e065c04f809d1ed2041c285881f10fa0c042ad48bd8b82202494d8447032e01a4048809d04c222f495080eb1ee513be2e080a1013a3f7c7b584ef1eb222f47f244ef81423f7c04d8f3b0d0600c400e8f9709ee13bc1cc88731fb610bc4a2c42112893e5e0508fdf01363cec06980311832033c00e809d03d215d4360853b1e460a2c1cd8fe1121f21cc20e8944917b0644083850b1012415c3dc489385f222f23b4c7250ed21bec4ca80a1013e3ed47e886210bfa3f6243ec09f013a3da47e08809121e05a23b4c62101a200bc93785dc8913224c24487690c4221f279ec2e31fb91da63b4899499cf0344067921c90fb027c7dd80a11fe63fec2fe89948ed302847f9898719ce259434e8969207625641b48fe889131a0c736809b003a027c01784891f1e077c7cb8c2701363cf404f8fbb0476273c43e82151f8d12262e0848901a200bc0fe8fa9003a40a404f8fbb041640bc3b49254a05f027c7dd81b9013a3dbc04d8f3d01a2033c11d881124a5224e818904d112617a42f394111119224e068801d005e40bc449504d930e412e2f4889aa07700c400e896907360fe479189788d3b00c400e896507e61a741f74ce7930e16e406980cf014200c400e809d19ce07a42ba853b1e4625a41cd897306da3fa2673c09d1ede0284673917912f140e67fd85c51f5140c644a80d1003a00bc817c1ff1f52082c814c1df1f2d409604f8fbb01423fcc7fd85fd132a4c3c4c550238a8e0bbc5a048f18ad223c27e1c6711f85405e36286bf09ca16627b1c3d907be0f347848f631e290d76270835c9ff300bc04f801d01363c744564ff7875a12e27eacbad1466073c5624fcb94562e7c0e78abe9f87092c0ed4f87a50e1d6c54b4ecb8c923b2a7b1c0611e013d3e41492629e9b1dac3b04f4b88520e6a7a3c0f1156d3d162b285929e5715c46aa4f1b99864b246594f018ce219cc4204efb81ba1afc8c24ed58ac248224facd0b09a227d2763c4c309962802743c6490c9e3d1a68cc45507e5344625f8d111a323a1c26384c30d8a1afc2cc867114de2a6c76a94409d0f34643378a329a3312fc68c85e90be617d47438ec71dab19241d88ecb8c9e12e2763c66f17650ac636286c705613a1e3378b729d0718943184d19897e344436286710d7e19bc68c84c7098216646994d198ce219bc5d684bf1a22045436286710d8e132c68c8e8313c6061435181529d0712fc2f686710cde19cc1d88e65002d34663278649097e12e2688c6710c9219bc339864f1d06346468a85ed0bee344425c4d198c9219bc339864f0bd217cc2fa8d1905fe32e2741c6710c9219bc339864f15162a3c2f885e514da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb820b0c0fd029e023a0afc0550115024607e808e804b400c1e69144803b064c01289190122126411a801d005e1a72012c783012208d424c8193003a00bc012869d126d009606280d10f06024411a829f004a05c424c819309f219a40b085f7050a156c0af895513160f24a23865713320be4713415f8d5a028404f860b04421adc879877d07f218e49ba815e82c3034406780a1013e027444b88950c160884a23889d06420be487f90810a0a142c40340919102009424c819309f217dc048891b1212246437c91b5288e242c1c2892107f224346d687bf1225024601285f70932024446e860911860f24460415f92a20f244b1409191ba0244a23819311b102463c180d1019e0c84472817109f200942fb855b0d5a19a441f92bb0fda1cfc42887830326126409986770aa6144c0af828708da0244454860507f20bc477e91a9125d02460128171026613e42ad81610d5a19a439f88510f4a028404882f91c4e2efc8ec828324f6142c83242878d5a19a439f885110621e9442582f91c4e2efc70091d9050e15f426a8f4d0359144e289880d109724dc4938bc312552036050809d05f2392436a85fd2109144e68285130c0a0be472485fd0da9202630493d88f07382424c8193003a00bc0ec914711b1064e01285ed0932225c27c85eb111a0f2444783f90c1216840b8855b0d5a19a441f87830c0233e4309819311391fde23793608f7f150ca35455b89fe026c04e852d0a56156c090817a8ab71efc2ad47718cd245c237cc90926262462302c929126e4c4c49344f9a0ba232a24cc0250df2234a0b8c09b013a05ec24c84f9004a1a5433480a1005a007404f88cb02e2357409386ad11420bbc45d88dd1e0a088439d879d0c0a234c3b888c307f20b7c87b460591ba009405085f10c0a23045a288c28f8f45348dc91488df317cc44044f989f2232c37c852b12ca233a3dfc96512dd13b62768e3c8ee315141c5895e8df3232c29788c28ddf026c04f8c268d3b07648a34657915e22cc509455b8f8e25ac297895c8a1b1bbc42544f9813602740bd84999e4600b400e8126804b00944704489870a4b0a1e4c0a101360e0421743a38d66034c06780a1013a326a012c025006200b400e802f0746504491343a3803a1a0c1e4809b013a05ec01683a30ff6137409343c989d646dc1d1c6c10d8608aa1aec26115790b263359202843f150c1ae416989f20fca0b1c137206d03a61e68498804b03a447080250d0e05a4376816282d3220410b8219004a1a1c1d180d1018a007404f802f013a1b0c350821f05e20a7c0ec816920e642bc15d82e32165087e17882170432018c06880c50142026c048801d013e00bc04e829f03b205a483990b7201642bc85c82bb08820d3c072803b209e42cc48d8191020e229c130821f24890096440802523fa274c1d1809b013a0b220b4c0d1018a0074017829f03b20812012c02502d2028404e83c90a7a14921e4c47702d10096050809d22f20e8c01280cf01a603140688d0304220f2419180a1013e02742449075219a432c2858911125a0bd447944898746009406780d3018a03446818211079202741918d9100c6028404d8091091241f483d900920f2110c1e680e504c21be2244c3a301a2033c1918211004a034c0628d0301421a7487390e50a160f34a088948879303440678323013e027486790eb0d3a41fa1d1cf8f20b108161088219042e428a074c0e9165e2382074c0e901a203144708f8f0d0e1bb4350829f05a205c61788d5c82c71a841688d5c81d3058c07480d301a2033c01280c51a0648dc34188e081d341640b180e9040a034c06881710dda0f2434086570c560e8c81243c9813602748db86a105930b540a6817a840b081406980c5003a022c92c8e0902e2506411dc6ed136505c616b8170840b03440629059053d05c606880cf063600bc10288fd127a24744c782f5193903a607480d1019e416418d40e98142026c048809f013a08ec0b882c910b223f44ca893d123a0f2417a8f6b1f6e3cec7ef8fc51eb2088c11080e9088206440838c790e2a0fe41ffc75102c90b2616486e50c6d0b260b180d301a20b2431586ed0c610e8e06880d30c5600bc10283a320710b2606882c88793027c04e8fbb1e7a3dba1d1c5c70ab50b262d186830bbe4af48a34171859208ec0b8893c8477026c04f88ad05da093a0b8c8fd123a0bd4062801d24b20f24481814b055a443c650898082c7058c11d82c9130e412c4c7866b11fa034c06880cf004a0314050809b013a340c44d85dd0c2618844cd89950cfe181c2cf832520b224f448e83c9179a4ca4151890310a205c488490d52106403c406820b0a1a0e8c2da41f18cb207c21e4c09b013a05ea164c0c5003a5044045423b82c6238434380c5003a022c92c84fb23a5064e373862e82c71dc41e48163091223642e185c70d9a0aac068809b003a027c017809d03fe077c7c68f9f1ece3cdc7d981b704760ffc7d28193059220421ffc6cd0dba3d4c1ff8fb08ee30f240b180d1019e1dc44c7899112323e3c190893705f2034400e802f03fe22540ef8fa504163e4a3b8c3c902c612242e387710bd2226c06880cf005e3e3c19081ff113a221c4498fa48ee30344067802f130e262448b8f8f064224cc17c81ff1f4913de4be8f8c8793058c24483c909ed1da606880d30c55) (ReplayFast.packedGroup 6 0x7423ffc6710ce633d455b83b907263b7a0e8c1331caa03b40038401048a3adc0db803f046a01dc389874503a11db61ea807c8e0f38a46fc8e4f01da20b2200c007007e0a641ea840101e21db403c871124ee1c1c6d5866f05ae0aac6cb87ff1b391c1e1ea876d0e0d1ffe0c5812e8edb100407883d5000e00fc14c82350266155c10b876d1a8d1c7e228840e880336d41ea84008e0f08d43ff45578cde0b7c6d54401853208d433787ff02660b7c77443ff8cde4caa121c6bf0c5d08de02d86710ce608da114c419119e17f43e885570801001e1498299000e03b40728e4725623672003c3d50e3e0064338867305260a6411a80071d1a3c2473192b10486018444a8db5110e409c11440078e3e006414c8235000e0ffc3838e5d117a36ba383c243110e19c43378673053208d4030839b082e23046ce870704512306338806103be06ec014824300320a6444a86710ce6221c1cd84170d8a1b1c11a81810ffe369446087d32596084403f48c1901e118c6dd8733886e067c15743ff9b4223043ff40078e3e19c4339824b1d02016c003823786a63d2a003c71f04963a0402d82451ce6025c14c8e471182018c00c86c50ce219cc32782931d1210e44618079000a00f46e58c1702e602dc7108525046e0e4c1ff839b031239f4a398351000e1d54399816504c6142c74b92a71d25001e742934f0ece29f440785c11d2607fc9538006918710e4388871b249a1d9c40791e508c63a4c748841709520ffc7428a7d0b82171c0ff8e6e8e3f0a4c14c823506ca010438f88c304963a341e988c100f24b2c38d87d31196233c74448cb8532092c4608e8d0ece203c749844f119638ac20148cb89fe146c4658e20918319bc46048cb831201e438880c302ca041c6f848c3846a0a64149871f00820d9400c86c50d8e10d44618db51b420f4c1218895110e01e438d8767101e36ec4658457119e36cc206851b0301233e20c8afe919736fc21f93f108c610646d948c380320a6411a83d5008219bc45e8e8d1ada1c849658079118304cc99548bd8ffe2256339813302823afc450471f808219bc7238e6325620f4c6ce8d6d0e424b2c03c870782660b7c72a40079d2e3a1473782670422001a1ffc6710ce6008438342af8ce21b1c14d8de30e3e026c78940198cde0a6444a801902320b7a0f7ca6d098629ba00cc2af003203b472a4019804e00b400c8de3086e22546ff81091c5e064404a82af0ce24abc73c810100661b1436382930532395409d81ef0302091475b83210636189c1558ef504c62af200cc2af1bfe006409d8e548033037444a8dff021238bc0c88671255e39e41578063020200d400f80330d8a193c14981ef03423bc42908e2f012a1b1433886c70ce6060412280b71d6e0e6c20681b71dbe3b9400c850b07fd07be6ff86490ca20b1476d81fd1d3e08240da81ee916b2ef43174895912a1944327864a912b193c013802d1bc6192435f829b112a4a1431748af8cde49d2450c66f05be375a42cc0f11a490abe14d801f10b2022c14c8897004e00b432686490d7e0a4c31782af0c46038483486bf0c5e00cc324864f0baa1ca425c86490ca2193c0a7814b058a067408942af852600cc0ff86bf05320a6c00f889710b218bc04581330ce24abc0808027005a1924328864f114222bc7468e6f0b8e3a1422a83e701c2399474888a3034237c472385730f3239f407a8585055e25ec2a98c06915f2284149803303fe0a6414d801f112e21643248651115e22cc45a814f058d22d614c8293006607fc450829b003e225c42c88af1166192432882c719da22d42e38ead117734446e748b59e3234446ed48b38cde0b5c77085c71d3d22be01981ff0d7e18bc00f808b0266009c01686490c9e115407088a3034222540cf89031bfe3a7c76d8e2f036a082c0f748a1852600cc0ff82990536007c44b8859011619c495786490c9e22bc1f283e71cca228c44a89031cf23b7c2d988a0915f0a6414d801f112e2164765801f114f13a404548a18ce219bc3398aa3002e082c75648599b0e216414c829b114e2282454c66f05ae35d2453c01f0232225a450c299053622546b180f5003e225c0998d8f101e15fc3ea889d8e9640aa44bd25911192256013802d0ca21afc3279185033e044a447d32108c5220621d826103e50f5614d83b910b2223c1ea8f091e2a0f340af8d8690fb3bcc773825087ab0f54447885907721b1c35f862f1b0e3c247b1888110fa0942449c2df1c3d223e1ec885907aa361a446c66f05be35d2443c03700463c72439cd89025d0f5642c83b90536022c02a8f09077221641ea8f2702c23ba242cc3d107722164351887311020f7c6be488180b63c02439c3c507be360242cc3b90d8a19c43638673052621cc1c98859086209441a98399004208ca43ec64d0c920d44780922500420442439c3b907be0f6c6be8f0d02c23b7a42cc6c50ce219cc1c9806108620d4c1cc484b9d520034406c01507411e0e3c1821104163e423c1d0a5042e3e8a3bed1ff1ef91be64cb81da8d3b082c1088f9c8caf156c302d08904223dda2adc21704163de22a9c2f905fa2f1227bc30114c912662ba83a301c1081624c820509ed144e0ff82ca8a0b0bf448344f997f630f417a8c828933085410b820b1f410a1e2f48a2285071a1ca1a4193834e446c2c441719cfe)) (q (ReplayFast.packedGroup 6 0x216203ec4271c3d00663738dde801f15242164007800e003c6b18019001e0a6403e814f1b8e3444733407d801e395200cc00f0536240c72a400f800e0064337867305360a6400782ab05ae22a4035807d00a20a3c0458133029637fc1dc88af03163ba407a8585152e1d843b3880f03ce119c2348ef11dc210dc21c8417055e3b942b584ba80fb0a64337800f05560b5c6eb823500fa36ac6ff88a5014b1c849438b7880fb0a64337800f05560b5c6eb800711520a6c0278d11025622ba007c007053208d4007806d028222344548d871ab604cc07a818b00fa05446ab82bb014a040c17b8d791aa61d04122824b255a35bc6b381b706ba204421b843d1abe0abc0cf8d8e80fb0a640038141111a04cc6ad8d87115201f4007806d0c92194436386bf05360a4c0a682c5046e097c43e81ff03a200dc21b84e9076d097e0fc88b4846f19243288299000e0504454807d111a053416281331ab6361c007806d0d8e0a6c6c0843b03a221f40fc823700ba361211bc00f0532001c0a088a90d8e21f40fc86bf046e09420e8c18b01ea026c12281731ade357c04b81070e5a2af494382630eb6364c0d68c870afe363a0a0c07d003219cc144829900fa001c36286c7053639a4095c8a7112d01f600c8299025607440a08673051e01f20e1c3af1261050635f86c50b3204ac0e8800f0c92194414d829305320554028822b0dde070c122817302820b144578ee91d6e38bc76d858505c62f120a0c6bf0c9e097c101862f00da050212fc6bf0c92193c31785d50971070e11586c70d7e21f412881c3046f019c31741d1800e0a640ac888c8257003c00386710c921b1c35f866f0c9e0a6416f82d7057604cc0958d5b02a635e46e48d6703a221f40fc88b50971074611a82451ade05cc0db81d11abd04ae67682990cde04ac6e0818b1bca0b7c0998de11f0e04ba095cced0cde0a6416f8133001e0b5c15d806d046a3444709812b1dfe062c08182f7048a092c35187410e923b1474883b9255a1d9c0db88111c7e3c9c07a880f06ba1ccc796422b8ce20c0a007c0070532003c6b5822b1d5a3a7c67688ba8457053c74f407d8cde0b7c4508d111dd9003e00c8673053208d4007822b00fa08dc0a78dff014a097c144c14b051d053e337814f05bd097e450814f1bad08de2ab814f1b5501f603e8eca845701f400780070c92194414c8235111a22a46ad8d811aa604cc163818b01ce02946ab814d1b1604bc3a487671b0e079e21d85850786119a03ec00f000e1b1432486510d8e19bc14d8299046a01bc03e82df05ae0b2c0f38d5b1aa602946ab822b029a1afc32781410c5d079e3288649053219bc007807d05ae0b2c16f814f0d7e01bc327829b0c5e00740a0cc87270504ae6dc8e13014a379203ec00700321b1432486510ce60a6c14c8235058e22a46d58dff014a375c028828f0296022c776947307ca3ba421a8edf0b0a108c5f6400f800e1b1432486510532092c007807d058e22a473c872b0d460f9c10594731dda29042c28ee880fb194432486bf0cde0a6416b82cb0c5e001c125807d0cde0a6416f813300de091422a82af033a04ac6ad8d6f1abe082c422412b99da352a03ecd670d460f9c6768e911a22372a007c3d50496091400386490cde193c14c807d05be003c10584151acd003e0958d5b1ade361c6c0818b04be03d421d800e82571924327841480fb192432685df0ca20b1c4598e790416290a003c12b01da050414c866f05ae01f415d82ab05be04cc2008245000e0f5467a871124ee496c0f38785017e0824144812f1bf1079e6fa82f71042373c0b98e248257050414c866f05ae01f415d82ab05be04cc2008245000e00fc7278e4b04120a2492d87110ed901f614c866f02820b5c15582df0266001c01f8707029a079c72c8dc71bda065c081812b23221c5c1ea821700f9079e3ba81410cde0a6416f87051c0609840c680ed000e06dc04b86510c920b5c165806d0266100401f823507aa33d410b87110e26079c9698745086e20440e982af1bd216cc0cf8e071c2e08dc2218e0c8e0b03b400382990cde050416b82df055604cc0c583d50e0a33d23bac2990cde050416b82df0e0e0534155813308020914003803f1bf2374c72782f701da2252383c2990cde050416b82ab05be04cc2008245000e00fc038815302e61dd410b87068eeb1004038866f0532050416f800705ae054c0b982ab026608d40db87ff01da1dd23ffce591bda074470e4775880201c4337829902820b7c00382d702a605cc1558133007e1dd47018e33042e20b23bac007036e1004038866f0532050416f815302e60b5c1558133046a1dd47098e3f03a307443964775800e06dc20080710cde0a640a082df02a605cc099803f046a22f46f488110eea4b2c3ff48bd831a001c14c866f02820b5c15582df026600fc7678895a3221c5c3ffc3d500f10d7604b835c83a31d0495688108283100400381d10aee05040998e5501da3ba46ff818b016e06b496687fe828319cc00c840128420a6472a88a1000e352c0e885770d8a1afc2ca819f1bfe062c0a0820d0ac20aba0a0c14101da27ec67a41d18802001c00c8673053239540e8942111423ba444a927716f237fa44ac0ed007e1c4444a8eed028e0f7467a48958e2203b4337867309fa0ee403c8887827637fa0e8c007042e) (q (ReplayFast.packedGroup 6 0x17ae5b885eb12f91e3631092488bd72dc434a85eb0055161e4c1828d0f1a2e3c93c86f512c6161c5c088470fcf4db45d5458783da2e8c3348ac30c2225a439d873f26061f7c18288030b0e1f9c1b2836d08462eac31b85bf04fe4fe23c6c1ed174619a493c88db11ba11bc2a391c709b61e3424d8e31091227245c08ab906ea0e1c08e8bab12d25294981916f0bca2cec5d881f907624a440c1498383da2e8c4c18b71282226245db431385de1a2c7958c7f06260c544cf924f15e1266e5618ab90c1e15245a08baa8adb15b46aa49998a8e4b0a4c1c1ed174613342678983176d09ee341930f246e451c13d92bc8bd717aca238bb0932b152c3f8cbb90cee1fc24c8c2ef0dea36c2405c2f11cbd135617784d48fe3202c4e4893d176e1fc40f68ba3131f130ca2a498b83da2e8c29894548fe31fc45b0898b17711fc640589c917721bd42e487f1176d202e40588018dea2ee40f68ba310022edc26887f092c71bd417781ed174614c42958b8f1b622e6a400c1ed0dea2e8c3428f8f236e2cec25f84dd171e20041778b4d06020a8c8e2870d10a204d43ee87e51e162e6a400c1ed174614c42c4880122a247141808b4c901707b45d18b61034e2ee44c786ed0ff613745c7898712c6202a4c7cb6103da2e8c5dc8bb709a2262e992884c9313130c2689456873b0bc41ce4987834e13146c649838b9227224bdc6f7126d25ce34783b126610ea61d8868f08de12ca0f6c1ed28ca25cc1d4897a93031f945cd43a996e21a541d4497d8be22eaa4bdc971176d258e3d5896292f338045dc497389c207b42c8496f897e13ac600896b834e27224b4cf25174525964ec8bbe92c72efc5a6495f8de615042ca43a98be200ac5d541ed8de618bc4b88bb70a96184c0f68e3d097e158c1d441ed88ae184c29485410a6e4f7c0f643a986722ee20f6c971176e19a42a586f311b623742b185651772117c42886371bc62ae439f412f871646d203bc0e5007601dc3889277249a024c0318199088e3d749398015025e07b41d4495d8c0e183c57449598cd619b465949558cde1a146ea866692a316ac11949498a8a126a486c497121913be02f84ee928b1acc920493d8dda4e2a49bc5430b3124ce0bb843492630b141638279102124be18e910e925b424c829813b1f4524a6023836f198a029a493c4d11c01246e8d986f51141246616b938b05a9245e22b827d0dba24640d0891b124e0bbc0c28929122e24b404e945f236619cc0848325059a0a3c07f492d84fa068436e89191236249c177818525c637da495c53318e924a613e81a10dba246449382ef030a0c947a4806d0ca2492c166929c924f09f436e844492431b7422b8bd6923f10ec55a491d831606b248dcceb0641246629e8543254d245e36e81a104fa321c04e832119d6459c29e92e89227198c15382a52801244618a801913ed243e1c085be9213113c472484390862424540490d80be4cfc1cc490b806600dc66f8e110731242676c884306ce29c2483c05f17f9210e94c8ed88fcf210c8e047ad886a14ec797842e89ab0b341a040bb89aa1f9c3d6924d0eb60e8406080bb0359191e32386e2920b0bd41808c70883f106420f88249207247c96682628287050c54b921f12e91e560c0805702fd180e301879505cd071e37681c691f30bb46d848f78be6334a17fc4e905fd23ce3459444811b014c046436186c2104a34ec6f322b1181634e8fb3042e42b22adc55b0c0a23cc2bf8f9891e742ac1088f9a8ab7156c10b820b1f6215fc7d648f18b520ecc2ec44d3857207e49388da315ce134a474c435086223961a98f2e91b3158ca3248d39d8e27d2467c6f705de0d0242dd005200e1b447f1482180da2082122c85b0489232e015853d0d164a942b486e711e21b8c0b6906b0c520c6a461c4df1c611fa63f4830102b6386c42648c19c6e0caa45ecc030be6290245dc12d0c6d22d6a2c8d3491670de422d48a997a60a7a453c0fb00b202e42a48bd32561229621493cc91430bbc1a1489780a2354244ac6c116a121f607a8d4e908b06ec77381db283646d2419c42f233e14ec21a433d80b60cf2416c0cb03f920860dd84d28ab315fc2ac475d80820f4c03d44698bfa11a238cc27310660942104c3c700f5074e10481b5007e01ec0e9875d0e3120460e281fe8fff015492c47cb9c1e18bc36081848f0b0c9c3e54777854e4bea3bacf2f081e14ec29045d78b9e175c333448f8b9a123a326c18f0c991db62ae91e68e8b118420b84bb0e6713fc2aa426381da051c03c422784c6089a006c00d07411cb61dd8c428e0f067c0bd470588761f4c94d922e8ddf0d6c1db41f783ee48a440f464d887a39c22abc06b01fa03822a9c18d04b61d4a269c8351d4901ee078807a895b03dc23343a788920e9a234c2630eed110e3b187d6882b026421c928c87830f047f783c722750f061dd83c12001101e4f489dd27da134c26689f2880311bc71643d589961344684435d983e317c17a8c0e85ef303464b82f518b10b8e1718bdb06023072171c2fd05f22f1a157cc1f05fa0be45e44289895a129c333425f84be2b2c56a830115d9097e5648ad305ea2b7a122d09b1efe04fc82242379496101a0e8c1d105f2154c17e949883a32f542618bd90602306a0a2c13f028a051c80d414f89d20b7a0a0d16d185104ae2bd803d087a) (ReplayFast.packedGroup 6 0x4434f81df03b21a8c26482408023014c181808b01963b440dd8b3b10590036425801100190d7e28b844f06bd110e58f8443087e097430f495b8d2612e489c865d0cca208a409c3f91025208e411895a86070c0c0dd8b6103762d325c0c99f093d11f6359866708fe11f25b8c2ff08f24c5223ec47d00712d8602981df0b463192525c66114952d46a3487d0860706ec1818b4d9e7e2ca661286328607014c0dd806b07d2007459483e516760c0c8cc85cd045652ac32e82a0967706ec8ce81de96530f941f481bb00d6453c1504b1f887e119a181c0530605016602c81de905704fc415416382c63f32089c47f02252c268bf947e813f027c960441584220f7c20a4aff8ce6322a578d14d22a64ca2561cac322fd20b6416808a95db343c52b4ac7946a073c5634ae780aa0e6a520c17b030a14f45084a3da32623b204bc09704ae4a824c5ca41148e130c51e474f93161d3c49f4abd957a066c8cc45db8cb2198c2ed44cf96522c7c3058d4289931b0c8a382490c6d131626784c509922e22267c9bb138613044df44c5899e13145b348e98d9223a256fc68b06a227641db4ad588de230c26f897d133e0d4424d4acb8a0a30ba468cacb16de17dc517458990061e940d391cb11a21622203c4bf1c62101a472c45111c92b4e16b8154959717b46a44a7995222acc2638a7884fb09f41904abd957a46aa564c66325f9296e52d85f30bee31b252dca5b14c12b0e5b29138957b37ac0eb85be956f066ca004a6594ca1d6a55ac69505ad29f603783f326992956068842714a9299694388ec94ab1a4c92f807c9497044c9484a3185e60b124f3d38b28d9278e4f1860713cd27ee528860714a925964b28e00865b1574196426598aa161c649426184ca098486449f585be24c24f9c6751b050bde17c884c85c70b8c17b49e98cb2194432f86651781277666b82e711da48a492a49d98ae23b0a4e4c6630cb2197c3328ed30221267e08d8123007117ae0c485ea8b0f069c2c342ff8d1e0bfa4cdc18b2475079e07a81e6932b14c49d447f78ce61fda31cc60b0c71258e0198962931f0bbc4cf498b8882411a03dc3df00f523e637a88f88e5b10ec39648f18d1e23c244bc14b112d26260728cd882fb0a640be49838076351a4bec4df1b8525e63478cba92df136c720496b88de35fa4b4c65b0ca638123f0c66d0fc11e8629687a092c7007c58445018d7a1402499c531281121c625f887091bb1acc65848db8a8251ba465c577285d084e2968212914f1b9c9f745118a5a14423fdc2a527891fc62f8935e8f531bd49a246e380ba47422f5c0e70359163694f922c8a1f092c4534487a8fe0eda10bc05b06a610a41cb407b807e085c03d441f8a3646221e0c623075e4dda1dec41f07820f2c1e183bd1fd9107e81e841f07ae0f3c7fa441fa26a0f747f44331824a0474948432d8de64e7a0f6c7430e621ed420f850e82eb07b40ba8bb7288e4eb20f6c1ed17460c4c5b08175176e26545dc83310a9e2e6c1968487268e2cec23b8b4d0b0e27249c184e90bd5161e5df89d9124d121e0f68ba317720cc42a78b9b08ee05d45db8995097e13342618b71171e4dc429c8bb1091217945d5433182ea1fc45db432d865a2eac0ba8586865b16343f787dd06620c4c5b081ed1746069c4e481751316471c5c7848717620cb441c87ab0ff61b9c34587a916e2232c5cd846d05c23ca41b28367022a2e047478ac3001e152c37182f324ce28c2007c50f07ee003a3d4c7fb0d163cac373833103da2e8c1898b61034e27248e38b8f131616343ee88dd09d21ea446d85730ad22e6c1708637268a0d942ab83f491b713a434584b68ff70cc42438bb1065a20bc8a881ed17460c4c5b081a71392471c5c7898b0b1a1f743c88175176e2ee44ca802b09d21ea49c18b3b262226c45cd853d12c51ea623586611cd5121e0f68ba306262d840d389c9238e2e3c4c5858d0fba0cc40ba8bb7288e46d4347899500560d941d884e9090e11ac259458d866205d45db8831065a2ec4a23897886630c4c5b081ed1746069c4e48175131e2eda196c175176e19e48e041758dda07b45d1817517020cb422e941116e10cb63fd9433171e07b45d18175170214cc4b4866f06262d84198832d173611b42738b7106ce121c3ee880309d625ac2c6433182ea2e04a198b8f24f219b40f68ba30a660c4c4b78b60865b14f4359916b157105d60ba8bab05162dc42fa8a3082eb0a2c5a6866f03da2e8c1898b6111b6237449e89c9034e25f45c783310d0a05d45dc82f9065a1ea43db89870a96153c5cd92d50d6611dca458add22da4a0401c81c11c2105d646e88db12fa2e3c2a48969288e26045cd92d505c20d942a48b41235619843318933086a37ac0ba811293031a142b491ce92671524499497d871621a48d586610b4e116c6f7935c92d307b45d1941116e2133c260945692c714844758b4c900307fc77388368fcf1bd44234587a6da2eda189c58705de1bd40f68ba310022edc1898bb90a9e2e6c359853d237a1f9a189c801176e260c2c3854b05de258c46d88dd0626266c3bf8bb124f219e464248018b0e152c17786f511b6237434288011e5634b4423c29d0c6d20060f68ba31772153c4c045878b0e2edc2e489c91f1e2cec4238bb90cfe2002423c587176e28c4a088b71288e17bc5d845878b0e)))) (q (q (ReplayFast.packedGroup 6 0x9d42c3832c83cb2cfc1728505166220645b681e516a5101625f859883cb2d9c2a186f3054619ec0f28133065a12fc2c9854b238a1c342f285f310a2214c3c8878b13ba2fd2196c2a3229a3a545788965056a20c441c844b0f221eac6b98cc90f3e095c3c441e5854619a406a8405097e132c4f185e513ca0794296853513be0cb44ed4405854619ec06a914d1d2a20c42a5879112be3324288815b080a157c642481985ca2dd23e6c30122a24aec3e6854b1032335a482c54f204120660ad88e68f1303cc40c42b38dee22820f2c67f0e7e1b5c3c488510a960acc36a81e50c262c22282c50517a214144828c148a0b2b2c17a850517d52446769823092171b9ca19441b85ea106a480c6e711ff19cc61c48f58d621b9c70c48e38bda333246fc61304422d5246acbe70a562f92122c169048a2bca2b8c57101c1233646688d5083a106480848d5a22a108c80948cda02a448c21091168947151c24e84a308e60e5c02d81849193284445048c583823262278c54709e21662264c29d0457229c115401b8036132204fc01b013d22e600d895a88fb006c23e48b78036292a411c01b1045227e00d8b809133006c5b8489180362b52371c01b0dc5222e00d899e9113006c55e487f8036295243dc01b156d0cc600d833090f3006c48948778036242a43ac01b28b921c600d891a8457006c115433d80360cf2437c01b14b921b600d8dea8933006c24c42b180360ac2435c01b1df5078600d81e090cf006c646429180360a4218ac01b0629218e00d89f690c3006c65f485d80365292213c01b084d20b600d8e109013006c9494805803646623f7c01b1d691b8600d8de28d2f006c6434689803646ca33ac01b2309038600d80e08073006c01c45f98036452a2afc52d0a6a329a288c60d0c0e32aa27dc55f28c9106e110860287db3bdc31d8c8486970bbc9fd42e596da511c1438b6e84eb4b2466142458c16333a11ec6e70d6245b43248007073a46840de8233846609dc13a86e0841b152c8ef41698c1e181c57b41458be6179453941398b3e0fe4236836d0a6a3bdc40492c70d2e0b9206cccb928ce334206bc4df1ca1035635786ab1855031e356916080df0de44a4401b9112031c00d406d86960dba00dc01b10fd01ae37a863680530bbc1a340278dea386200dd2cf01ae006c4488c3701ae006c09c806d059a19d44668c3311be231445b88c90986453441887dd05c20d94274806f00d60fb200dc01b0272035c33a9343005214a446682db10f230cc0a2886d10de21c42a4886b004e21ec2a786771b5a504c20d8804804f11b40368f1f0a96458c43b401b8272035c33a802900da0354013801b02660b6c6198127028a479c06c83110d921b04036817b06860a646b440d99192233406c80d511c615d42a788b8828b14f4014413981ae19d4013801b10ba04cc6198900805300a406b88668263423485f857f217900a603682ef01ae233406a8027003600a409c9423024e0b6c2fc887910da2184438813110f630dc8f3413980da035c44886eb05de44dc2748e870d9504c68a688310fde01b4177806f02fe056c288886f08ee218c2f68e9510ea152c11e402981ae01b401488ff112100a600d8027024e0aac03682ef064e44dc035801b00521bd48de81df0262227c3658dcb1c8e359c5718df082630a3403640d789c224d2063c1310a962ffc967407386220b2a036c029003601cc0a2806d00d6031c06b829f03b20812039c689028a035c0b484fb226e20b4445889911aa04c42a582452562225470c8e8f041a01ac09c807300de006c01482d503be139c71a8e42913305a412280271d7e3a6c16f488b80da01ac32b468985e21a22416c2f1105a08340d388cd0d1313ec00391371c4513ee0a2913700da01ac00d8029040a13ec6c28ffc89f708340a2882d00da01ac46681a70ef90836106824502d24f9434482de841b25c446a4145841a222c27d814509ce226246ac16905be09120a2cf4309f6226209cc06b028a3d4409c8f408d13244409844fb848a1a5416f816990fe1a2412284fb05a223d40b488d491eb17b42f4898491131efc967468989f61a4c43f84fb259e1a2433088888d1313ec34488f5048a0b449678671268644dc0378667235611ac1c08967256a11dc2a5897722c6264a47ac4fb11ea4b3a344c1690bda23520b4d2cf00de01ac3448169112123d6332888889f7083427d88f5127a255a448c67500de13a444892b4926b01bc03583f289f70914037806b05ae13ec1f948f5956a0912444c06f09d2174a433c4db13e5091612292cf10bb217403584e902b10916967806b10ce136c1224867826601ac013801b024e162a425c497182d20b64258935105a006c014904303bd20b6416806d00d61e0c444484b8b8223d449d86ed105a219c350482d909620b2488c54b17fd212e9a684e7029d20b60358a7c89db14fc27647cb80be501a30fc61f0f9634fc2fa8cd48f9717bc2f48cd08c3f29dc55285e71555145e33c867b1485134e33186590cbe19942ef941f27391326339948f09221b8a181c5a7037616ea120c319003108ae488831511e501462ea863301fa022c02886a30f9501f6360862e802301ac02981bb04560c0c045882d018a032c0668ed10d2200442e78b6106a2109c269882323ea01f2008c05303760c0c04580cb1da2) (q (ReplayFast.packedGroup 6 0xa34040878d0f9a1acc29c8e51097e0c7c2a583390c26383c3198aff053a0d867718184863f012437a831f15f60d4c359867308e21fec348801d071a18bc213847d0072172c97f431f95f611c4348844d0979020618f846f01010c7e00e8375070e109c18f84db1ca20dcc27692a712d20d821b9c37f1ca2336c00e8375070e109c0438361876244e43fb431f89b60ea217bc6890c6d020626d849e809302043c48048857f48fc0bc42519af600e20fdc6730bf221ba028c27f00a107e631183af03f20d842ec41f98c460ebc22c4081809202cc04041f199ba1dfa06bca910be6345a059c01d076213a489c818303f22264041811f02a502060248691063e020431183af0bb2511c06f869505be1114284408183e207e40fd831f0a960bdc024866907622244332865f0ca20a9c15c82bf273a0a8403387250c2612fc911833901020dcc064856b033e30a41788d210166077c92c877b07de035c2158a0b13aa27e44fe8a0913e2181c09c40b3816625b41288b6107dd0dce00e855701ae2732040c01d0a96184c19c845f010203240cf874d084e49641b983ee8103184c00e80e10a960ce41538663003a0204213812706e60fbc1b1872b188d0dce911836506e61784581885b0c763bdc5c9408181020fbc02d80fe91230c7c0f881fb0d221a5416f82c5288e1112445c31701c1216e2f092230eff2c0c64243219606504a18fc04907621a44190831e8b9b286c59043218cca12f218fc1f103f2012418f80670b9a1a5416f81fb07621dfc00e85db0c9e19744118e1f06424d044b6874d07de2d8461488538e56309a3a6c96d0c6e0fbc36086c32545176e34884bc8b9f1afc31b445f85e2014218fc1f100920ec434881231ef507c602483b103e21a5416f938c85ef016402440d787de305c2c5407d94d217cc64b4059803a0ec427083f307d639949b4832d15ce00dc45c4051849a01641274049809211bc06b869100a2184c31087cd0672152c972804900a2184c06b86210f9a0ce42a586951b320b7c42a82f3058101460248695263e01f417b805080fb366426f807c85ef0124478801d05ee109c237845e85ef1a5416f80d70d220bdc2a58a3110990bde02488f10e9a07e4366846f0ce6035c348801d05ee0c7c97f803908bf151c09284a100b6383c0c2431f8ce60ed42e7828918320bec492808e85ef3bbc2eb84b2809301242a580d714b6511c3e682f710a50146a2387cc80930124309877f01ae1f3452d885505f2214a024c45f0d221a5400e88f1009213f42ed81230bb2129c0288243063e21bc2eb82b9023e05423bcc0071851176e22f8695009213f43bf8691003a51fc2ed874d059605343bc86331c1e4d0460988b7003e02cc52047798d22176c165859184de18ca24ed39502e901266528b09093a12d4028804905760562024c49d2706193c584865d096a01443bf80d70d22054c4838dc900921f3224ec77f01ae296c34a82df0f9a380459288390f56230222fd31f0c2651c406b88d50a960ce43e641238cc2173c25e40498ef2216c775804881af12fc34a801d08be07bc237859100fa1884312889112f212744be85cb01ae528c1528427113e222c02a815281af19cc06b812310c11276237889105be1272448c5d50541127622282c080fb0074478807d12fa12740fc80511116054a24ec46f0d220074489947f034216ac4488539288e509203ec8f108de007416f874d0542173c03e8673093a35ec8f682fb10dd1d362ed929c8b23117c0f7846f097e1a4425b41ef8d2a23ac78d85f303dd117e25f8691065a117c4b58e77072e0ecc3a6445f897e0cb4a3886f30cd2007447588f701aa16442a585610aca4c7c309862508be038442885990c6e14a414d8b030e7d164625f859092371bcc58e832a9227176c3cc48f791d61a5447b8a7891d717dc2f884c71515235637991de90eb1b8c2504853967e17c45a448198a8638f23f4c623075e17723e6cb750be22eba3c8c73f0c26214422f478b83f2060a089c16f02251e261d8846f09b60a82386c11d00711c2e299853119c1164e30988548b1f1aa48f5455f8d521aac6a24511975e249c4e2450d884e208a278c47910e9128e0598396889704a45b9440589b239da196c6f303cb15042cc412982520bbc37a81e5065a101425f8b6b0896048462684a30cba2bfa225c4d11375101617788191c0220bc8a88405167e0c045b589b10f9a2da2202ce0110621bd406a8be917ce101435988f915fe2b345f1853314d510165f38e01105e454441880d517ca23546d48a6b0c264b5c566432d83ca319c0f28b31103238044179151167e0c045b589b116d214f4700882f22a20c045b589b116d220c43c884770fd109d62a186f5207d07960948b3110322cfc2a186f5080a3a542a593be82532cc40948819167e079413a8c6b238e275c26889271d2a20bc2a787cd18d109d68e389bb0b0e2daa0f2cb31167e0b94282812910321bcc2788b530de60a8c2a381e5097e163c2a5870d0a1a04f44dd41e58de63a542a58dd882532cc433d82e50a0a206459f81e504ea04a452f8c6b1d2a47042a5854f106231a43c8853d11d6379a094c1290be629b215ac15b0a7a379a094c12909862daa094c2a30cf6453474a8af112ca0ad419688310896063c09a858702521e443858ca3199109d66598c6d1986) (ReplayFast.packedGroup 6 0x11648da83890782451c00e88790fce05ec1878c7f03b20c0c729445985be0bec22c4707a36a0e248a3869103b20c0c8aa40b38166117a380c3e5002248da217c42f0f761eb2125c24b110a195432d86612626007443c867113ea17e644286550cb6198448793130ce21bd4146862f1366343422a92ea8497221432a865b0cc20e044879313003a21e433884e907ea0fac00882cb1a1a20cc125863308aa2f5a13ec46f27062d942e9419d833a09f22b3c4271df114fe37a801d0a7e46ac03084270ace0b2a29fc6630a7d176e434801d235619842d3889e89ab198c26a4597803a16fc2dd839110d911f6331847c8b0f02344c685be8acf0c0c61292d703b114fe2d382cb184a3b9c31844d58caa0b12265c37b235512ce9b2862e893f16fc1bd882c88fb265c2dd42c5858e11f416244918b4a2b0a247cbe106064a7215ec26d057911f61818bde88bf1a54015804888b3168c3488671003a52ac410947887f318241fc937a87e300441f844458a6214cc671442d8c1a181c67e442ba36252aa1f7d2e90c5d0f561ba885c877b14dc36543af803a09921d4c0590de60ebc1d485ed1926315417c8855097e24da1d4c67714a2298417c86d50752215a1d7c5e50be6294c4d48a6305f2215426584ed15190ea63d5891a86e7298455181a70cf22c74999404986e628b402485ed17510dce02482c284cb1b8431b41a586e60bdc0d283a90bda09921d4ca510b0e298200bc1a50cee1a541d485ed1926315400b87a70f3d0ea633b8a5114c22a2c3cf84c30f4d0dce2f285f32882294c4d4858714c50cee19d85e50be6510426889a886770bdc26881a4845f130c1178016864317942f9944109862a3218fc1f90e160692189cc930bda2982014c0290b2e115c98f422f8bda2a2a0f7c1ef045d0c1e270832c834b069454d42f7934e17b450342c38bca17cc51742a188de12f2117caa70bda3502112ccf70bda2a020fcc5e50be651042998a8283df17942f98aac834b17b4697416da8822e7a0a2c2ef0a7a05b43ca80b919d5020646985ed0bca0f544d340598fe205143f888e314e1012602486f500b20b34040830f24d600a20d1c15502b2047c045408180921bd426a805880531bd400e8689005101660248081277e159402486f50102068c49b84bf277e152c3c681a505e6016442687cc834b4efc00e856110e1068e040853f00921bd417b84d91e8902060d180490f1a488c04081150dea0a343d486370c5e08bc14e86130c4605ec187926d034a0bbc8b48549267e306469086511ca6175472182a10a9612fc19c80d7116a37cc9ca8312834b1bd431786230c6e0a740bd830f030e105c00e8545034a10d42168173132223fc8cf83070bfe15342dc841111ae08941e88069110106962a286730d22017c24883791b46109c19d848f0585068e04080490f1a488c08a8669051a2c0c0d187cd0cee07e40f791c110624c0c3ee81a50bee17c44218a9b25ea2a2a0fcc049051a07e418780dd0192020400e867308de0bbc2a38331024a02e40c0819f02da390c20183b3010e21ba0d1c08103f249b41d8878907de1c040d141f980921e3491180810d2a19a400e828d160607e43e691ed05ee0e4c0f784fd1c020c7c9818633034a1a241da83bc85ef020402486f50d22007419882f70c460ed42ec41a5834a1c0a18fc6f50c26188c42a868905e622820fcc04901021e341d88789267e068c00f870112c64bfc1f78575019a49620d1cc17051e0fba0bdc6f5003a1a2474180e0810305ec02486f5003a1ea431b862f053a188c07080810a824bdc0cf884e810301243d486f50c6e0a7400e862f0c460384187861301021e34348869503461f340f784fd0672152c65284b50baa0b2a0d1c04902f61ea437a8637053a0074317862301c20ec434882ef22d215240bf819f097905ee0bd80490dea24dc024878d02f6007425f84e10f9a19dc700882f277e45442a585610aca4714179887082f705ec024828d160602043c6831f19ba0dcc040869509fa05ec024878d063e0ec41f7872b03464ebc38392e88347020434a84fd02f601243c6831f051a1bd41d883ef097e1a4400e81f90f5218dc2ab830f0346056c19080d7175e17cc54c8ab110262a1a190ccdd06410dcea2787cd03de504a18fc31f02f60204024878d003a0dcc2a585670ad61a243198613289e1f340f7833886e70dcc2268b1a86e74e1418fc0490dea00741b98695010211dc34884fd076212f20f8c5310a6a29fa0bdc081072601640f8831f00920a343c683a90aea03240cf8ee302f50ea60f880490dea0e3600e80cd01ba19d20f8c08107261a441d881f122ae12cc23c8ae683e302041c983b100920c7c721846b051a12fc3c68b1919ba0d9458181f10cee3bdc06b41f1963207c218fc08107260c7c1d8847705410c7e02486f5003a0c7c1b9c5670ad60bda18fc08108ee0e4c1f185da81032f3c33980490dea0074146831f0752242404085450f5218dc317829d0d2e0e32040c3a9063e0204024828d0dea2c0c2a5878d0f9a1aa433483731c6214a43c8862e86e7124c1b943a9875211bc9c143a9863e012437a828d01021e343e686770ce612fc2498e01105e45441b983790f5218dc317829d0c26188c36a8f2f05e60e3604388a886e7332c024828d05de06140bf8ee30192479a18fc0490dea))) (q (ReplayFast.packedGroup 6 0xb12183c1db1e4e3a4473385831f950b1634783b1058a0bfc16d42c58682068425e4129825251c40948083060e4c4c8da83651032488c25f82c4860f04a42a18307097e38f22afc0290da90c1e094855f0cee0c1c04142c58f2a0b145c94707a44619de58187068253020ca238cbd0251184618187708be3032c06480cd064a21c2094c1291606488c04180290e0e12fca27915715ce00dc47893b512f117366428845108504a601494470b9a020c98982f50be2184403e81291169184601494470b9a020c98992230cee210c3c3884509861fc4305860f1a6117c633485f10e161f1c781863d0fed04a606b84c30251173604186f50c5e18dc14e8613288e4c4c177922300521a542fb867b0f760b6c308834123820bcc4188855175e29ac2e647bb81061bd48b4908709d2020a0a9c153144d17de91180290be217dc419880718f61eea422c25f100e504a221c0f70885097e8a688390f562bc49c79474825319ec9118c85229a20c4417915104be09fc3198613265204a453586071655097e8a688390f5620c49119475065604a4535825e900f201c567860715a1201e305860f181519de17a86772826201c30984bf0a9625ca421c95d15ca325217ac02905c620b42f9807d10260bd4524483780ba00e2419c8330f8d19de3348677105a47aa419c5f104421c2a416c0290dfe17cc171481394b217cc62c47f78abe00a434a85f10e1617dc30587bb190a17cc4c547f1942a17cc58b47cd8cf600a48e08855105e0c048a889fb0be6312c6d48c408f8f00a451b85f3178d190e32185b48f77303460184c328251ea60148a3b17dd1e1e5878b0d0c16344a3b8c68f22a91c2e0148acf0be6283a383c0292826321433d86d489a74da4269944f106a0e6a36dc5f3166d1b5652485f31819184625f83b128f9157e35486ab265a157a2fbc02928862fda2f8c029181617cc52245db8d5e1aac62d450d8c22182459140b399fa02cc5f8408381062342059cb0118ee02cc61a442f9552290c50b8a530166298a111cb41005506a68a688390f5620bc3c3867b05ea1f1c6ee8bf50656088c92a81a9233503a6074903487e335948a18fd287db1bfc36a42c5960e0fb2041c0830d2a511c015427d84423bdc3218dc482a705d45068a35143e46345154129992e35145908c59016708843e3408380521a5409485f70be228b2039c8cb161614b4589406b9de602ca024c3f1246d00a602480290d621a340a9846f0ce21a5400e886904fa07040358671072216dc286406b8d2a0124014815304fa1b9c358868d010601cc26d863700d6176c0964073809246ac331867100521ac434a815304fa11bc34681c1010601ca13ec6b1010611bc33885bf0b760e1433185a700e709f4039408388de19c400e87fb0105054e36d870700521a3402486710d2a00743738241114e0c5c43c80e10c6e0ebc3f3827f01fa03ec400842f0e161ea41c483770b6e218416582c527be2ae416f82f309d21efc0a981f10ee204545ab8df316b51ea602480290e0e0c5c36d86e7003a090431b88a701c203f434686b10d2a01aa3d3c8ab14261824574470b8dce007431788790d1a16ec2df866105961b749c183e31c851c1e3d380290db6229c120801d062e038437380490d1a1ac433887070b6e018438588dd1ac2483c31b80fb118d1c2e152870a8e0f229c8d586610cc616942d383b70e0d1e9e01486db00921b9c2dd85a70cc619842df8adf0e0f1c1c72147918a8e1222039c68d0d6227d40398c25249101ae8d585bf07ea19842d284e900d510be44283810b4a10ba3c6c80523691dfe2b48539239d01ce34686b100e627d2385c029114e09043738061075e0762383c6e70e9a47743cc4317862e18a49094083a36a0df404146dba88e00a213ec4df10d209f2089c1190225117e2a186f7235907ee5568aa915062a5454e8cf1151902ce0ff826d0499020e2d1839103f500a6024808308be0074014888901661bcc270847b270615844d9459789c2455a014c0490106117c98f86f3268a0ab4014829f0e0e3042014c6db0092020c22f85970d22037401486950f1900a616680288db70124041845f0b2e1a543bf870a8d231bcc4d94597855a1a448a3884522a9116600f83910b2e21a4338801d2356198432d865510e9111608e845a878306842ba424b900a21b48d540838d2a012422f80b301061e343c840838d2a012422f824b003a21e434984e908b2012422f801d10f21e4427483c101661f2404141f183e2111429885330bda29ea22cc889006a258c23d8119129d020e041880506061e6460986370c661b6c06e8bd6810700748d583f5010621b20f8c45903e214d42f68cee8f3f34e42f68aa08f2b2ae4a09479181661a54024845f0b7e0ddc125870b12c616ec32a866109aa1dfc16f9381091e04642ba819f15911dfe2dd84d50caa196c330801d10f219c437a82cd0efe26ca035c01d10f219c403589f48f1b007443c86930f1a0b7c162478d8d260a348f8806a8eff0374066801d075a4bfc4fa86f50ce91d360ff8c25278d1c2e00e85bf106e201229fc8d30bda14fc22c84d1134514fe26189a480d7007443c853f058a0cd4035448f89d23fda22ccd0b0bda2a221e0c0490166117c166801d10f2123a0bdcd1b0bda2a42059c0b30092117c8da8691228e1c0400e88790d2a) (q (ReplayFast.packedGroup 6 0x5ac0ac81a9256206020e1c19311f604a20d4c081051a1a54014807d27c6470441887dd03e20c74041801d0272222401a89630336080416b85bf0b760d941f483e30cc2198c3c1864b03f6045464e848d032613e20c3c081051a020c348869500524f8c00e88890336080416b86330c2618ac06d857502da054c25f853f023245fc95a815707ca46aa0b6c029063a17b409490d5041e440209cc07d0d2a00a4040828d05ae020c18980d704fe0a4c09c80dd114e0c8c9f181ef0f7e00a4117816d238220e43d5818705fa1b6c50e4187830e443209cc08100fa035c00382f103521ac43738ffd0d9608bc09c41a980fa035c13f8081051a07bc34880178586005a0c3c32f0afe213206bc081051a0ab431b8633045e1b9c309821f03dd01f60148081010601f40cd80d70e521dc206bc0830102066c01486330c4a089203ec0810106061c003807d097e0abc32e908680fb02040c3827f01ae184ca23828d05ea21542af870900f9061e06b86250c260204a2385c10d2a00a414682d705e208d404182ad0b9e18dc35c82af030e0bd418e910121aa2154107855f00fa22d440981a91561061e13981fd0376093206bc0810d2a00a414682d7010625a4319824305260abc0e180810c66511c2e0828d010600a400e86e1030e097c2ee844d05ea0c7406b910d2216435488983e704ce3f34078841484bf18cc0408293288e17041468235005209cc0fe80370366103c17a831d221a442c88990f5087e11a20a9d1c1105e45441f68a34816700a434a80b30a7d04e629e825f005219a466e817502a617942168b7f171a2e6409c8b4a82a72df43048152855f12fc014868f0762134a112c1fd0ee1070e3f481fd0b56070a10fc2e310a9064e01481290bda1bfa0acc31d21be443c89785c502530abc1ae40d780520bd44974081810219cc09486e70d62035c04180290d2a293c3c8825f063e05b4190831302b22c0c8e3868b09b611bc19d82dd122243e441991271d92160c6ee415986fe18dc9a291db053d02060948083043e0202059c11909d22b4a040c081064204a404186e701ae00a411280c90c6e03ec13f8dfd03e2056429f868b0c8e152c2b493df005202cc2f68679190a1e9c57e8193134218244d540b38cd202cc764873f180a2f742c489d0844b04a4190822485b312dc1f184bc844b1b9c00e82251d7618da112c6e71bbe218c47940818252020c10f80d702b20c8409488a701020d04014869505b204a4373934501ae05b410182f7044a076c3c183728683035c161415382a632120acc3210252020c27488a70dce00a434a822505ae0562190c129058b1b9c00e88470455054e31d867b0cf24fac0a98bf084bf1abc3558c570bb5089600e8637268a30a42ab4153a7563022094c0d704be020c094879102a6089458385e12446035c014817b192109e62a38e15070a1164330844510d9054e06b815304bf1bcc98f82ad1366115c9df8b1082a7054c06b853f044a035c0f8879482a709e412f80d702a5097e11280d703e2097a13cc0d704f2020a0a9c2c506c217b40a942c580521a5419085ed131509e637a862f1366115c22a92b4844b04a404181f9921e4b549f488848253035c0f782c5010613b416280d7034a020c1628129097e312458180d7005200742f8827903f208945cf84d10a6627b2112c4b3173d07e62f281f91742134429989ee83f31aa4334873f10622e8449389c682530b1406b8129034b471c0d24129858a035c04186f5085e04a4581816d063e0c0415181f9044a14cca0941f98cd217942f981f9142e3c0c554412980524f8c58186a902523212162c0d7058a07ba183c46d1e610b1616283070682035c1d48613263d0d0618386f3058a00a49df89370a9612fc34a82db187e233a183c2c501ae0c1c0d2431f863e29442f28a52863f17cc2f68c54860f1bd406b816d01020c7c16189b30812341c1a042e380520b8c2f282ae858b020c3df86a90052035c9f1822f063e0c1c416831d058a173218fc31f0e0d0c1e00e802901061efc2f886f501ae08bc2a491690c6e4d144d9862f01ba115c2288e8b0a3e021c1a088a909d20c1a259c66916061aa439f88310a210c4e18985e50be6298a217c4b316890d869c98b8c864330142618bf881671434059425f81ae00a4a0987a704be0c842f6850d17e10c86334842f0dfe291476b8a0e82f71e7c261817a845f0c8434a822f02d90d0604186f50c5e184c06b85f90bee07bc3e6941281af020c3c480d684f30bbc2a384f502420d82094c0290f5214cc45e40d7a88e04a404180d726260d0498f8819097e09e45c9853517090d0606b8083236a0ddc9898129003a33744b18611100905165bb8b890a6a2dea06bc1290a52035c25f8e3d0106035c09480290d2a076c1a0814505ae0c7417a90bb16ee3f2a1a0c1db076212fc014869506820b5c18e82f5221a42ec2c08fca86831a3c37a9169097109e63798613041a0ce206bc08301ae04a4294946a81af04a406b827905ea020c01483b10b260d0206bc8b50a62035a1a0d3991ef50b16014869503b60b5c88690bb1f9614c42bc884d01ad09e61628145803a00a42f8812919ba051404186b300521a3c1d8847704f2037c31187e90486484213cc01d01c218942ee827910e10b1600e86f50c5e18dc8b486230d120bbc04180290d2a) (ReplayFast.packedGroup 6 0x76628d835f0a2a2c14359862f268a46f4903856b23560184124844f00ee028433885570df207644aa86251a6e0fcc01541698de618bc90384511a0246aa05ac0ed00fd01de6e88569281d00960c2818102120a3a010c0230a9202d4218878122fa0e0c9e084350a22190479780550b5e0d841fb801f004250f44b691bf0a3a477c03b8017004901de36380550b5e008c1b2802100ee511c1908adf0d1a0b942d6928907e101de317861302ea19ac3038b59103a1e743e0894d0b024afc56340258d8e18bc3098c290f020d942d787291d7a0aa420a935713661a0c2e886a10bbe0b542cd8133004a05a403b8b59059220742c0945280ef331c2ad8a74804b00942fa86110bf201da20ac44b05ae10541f8944715bd190601185af06c2225220ac2d70f061054557463f80c2016c3bd46238c46178a31cd2250c5d18ae1c0802a87f314bc1fc4625896212bc0e04447a4ee4934223880d1eb9187e02080791e8e03b484b46118dfe28e211fc285047d17e61ef83c51fb917de45f93788be740b47c28137209106be30581ae8bdb0e241bb85ed100917c633886610cb616943498427126117b62b8887f03fd17862d381d50b7915c634985708bbb3b5407045db870a39122e6c66d16cd171e5ae81a713890e3e8d585bb00c2208a1bdc37b071e109a2e1c66d171516d66118639193d164e68e85311a75162654f8531151d07d6715949f06ca0fdc0fa458385e21f922c0c5af1f9614c49c88312886719ac1b584328af350ac4d64571854e0b1a1eac4db070e0f522b3c547024a1f2c22d4387824a0e1c22d455f9a7a14c468f4559974a14c45c84553990214c46474433886618fc32087af0b6914fe5d385311725060e4a8933d0305149606d80dd0c550f561ea88668a2f0e641b0943c8a23152405a92ee8707152405a83828a1f4e8c5c38b888a1b1b8c280c03725f113e65018ccb0679122e1b6848a85ef14e417b44738d622402037c47300dd13d6359919f010e1ac422983c10d721aec787427d8cda09f21fcc6ab07f113c607a864c83530d340d444ed8d161dfa26acfc30a1d0c960658325068503fe04280fe89a70bbc4a244d185e20caa265c53d099508f626f823c899715a483544b381be4782248c39106fa0c8a11ecd9912fa2d9411e837d0b79123626a85ba855f151c2de82af1795120e07e825288d311ec34584b8877b1bdc1de425f914e097c370942688c71b0465a4031805e00c42d644598632222a11fc23f289a499a06cc36901b111163358848886f3f244a142098d5e1aac630403f807e082203bcfe120ce4064899807721d110ce39d82971dee1e4c24140259eb600921b4c3691a2a0d9c1b58cfa86d30da41b58ce4885f149c9d08774877b1acc1de442d86820f0425e435b86b612e20b1c16320b510565238a8f153e295c50c918d15650c960648324881315942b08688840f081c278803887db0554916437f86fe3e8a1d7c545086504fe86f813f20a50ea61d485c50b8e44821d4d0d90b86438a1bfd0d9078e43721b9c7291d660d0a1b0c05f07310d760738940836303b40d841af844206ba1a0c0df256d0cee89085c721c50cbe5ef82c686571acc29e91bc864721b42b342f788e20bdc1a9852486431a34a24426784ce2cca18fc88904450c4e55d8531157d0bf65a18531168d0bde2388af511cd0bd618e8edc85c70bc42a4933b04450b0e91691ed03090abe092811d10d909ce065829b13d20932133c5311669097e2b98570847b168c24841238caa048a02cc0590c3d03de07b8b1e845319444e4416d805e05b20acc43d02b1054e07a8152827303d409c422581da247a10fc68b13b104a6066812883f700d44b141f18d7614020e9c5a50995074623988b283871af43bd400f8a56003a0d7c6ab1b8906a621c8228834b1aa4656419386ce1f820c3c2ed0ff905ee136880082db008443b40f381e6154a0b5c18f10f905660c7855882a710ec6224139831e06ba094c0d310d5035e02f839a8167021c8cf89090979020e270897a81031dc49ee8f1680332e842988b8c802f005c04088f50106005c3c880190ce60204014869503de0a3416b831d05ea3b747fe81a480fb0e142df401981061e2400bc0190102020c99d807d047a07bc014828d063a0bd434a82d701ae3b7476d827f1ffa005a03ec0190106020499d80b7082e00a41469447063a0bd411a83b90d2a0b5c886900f01d602ac393876708c610ec1d891088033020411a8083077200a434a801d051a0b5c03e81390ce222240cd80350402258c209801901be037421b88a70646021c7fe80b302524ac40e1910d2216403c20e80eb16a2118a094c02901be037419185af0b7e16ec33086550252123c29f412986ca00a49f191c110621f740a98193025213e42f6894682a70ee4887910d21aa42ec1f481d31f9902ce040828d00fa04e43388083003a222401a8963082600a400c80df114e037419180871ffa066c9f182010d2a0b5c319816d0c2611540fd8c9d02a607440bd40198106020400e8139111219c403e8029051a056435886e71ffa0ebc31b827f01660064179816b0bda061c33d8b38830f470441c87ab06562d7a0b5c517238220e43d5832b14410566014808100fa04e4041801d111200d44b1819b04021a5414682d705e226cc34886c1030e0a4c370862d0166))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec86f90930b0a02bc07187d90e461c9c3a5876708c2030454b80bf827a414a04ac09521b203f401f8e9f1d420d441f28b65095e1744319409581f2403403d90df007e437404a90d7017e105c20e8aef21b502fe86e843b212601ec86f80af02a61f4c3e8929b105226bc058c0f9201a02a607180a6812b424c07c900d21ba108c382815280f700fc03d90d9017e40340fc809521ae03f4319806921ba10ec21180b121aa02bc07180a9254e15dc0e784608163424c07e90d1012602bc86e80e304b606340f940a9a1ba108c21d8069015e13fc05490770a361d3c86d40a9808e4374211909301fa434440b825b0656435204ac1f9212603f486880bf201a437403d90d9007e038c066805507d202a420b841d21b60d4c1c1839520ee125c0c49033012a02c487140a983f203f486880bf201a437403d90d9087602bc0718219214a223c054421983f200fc0578e9f1d420fa402a84ab094a20d416386670b6e2ff41cb84ef0a8a50e422541f980f643640acc1592125073e3e9929b0e5906f620e90db08462bbc86b41599f46025c86e4145a0ee03be67490da817f437403d90d901f23e8c8498097844a414a03dc4a9007f4374870803f0afe424a039c44d21b500fe870807321b200fc8069093012601a486e80af09e2025c86e843d015e01ec7d180fd21a2095c86481690fa61f4494d8829017e24fc86d40bfa1ba038c06580b1015242946db8235015502c620b84230e3e0d4c86b407b831e437421e80af01c6033403d87d30ff2118420b841d0846436c86b8733242d01ee03880af259601ea04bd0e3212601a405790dd012e203c3e987cf01621fd430d8158816302bc94d83a6812f424c04990dd015e13c201fc07321b2438405890e121b60d3c849818f01f6434403490dd087a02bc071803f21923ae404b403fa1b603ec07c90dd019602fc01f82471b6d00fe7d180ef007e429205fc34f21ba10f4057901c816303ec86890dd087a02bc07180b10e221c6c9268767017e118407b8349082e1c7c87140b1a1ba10f405780e30162119a05fc0af21ba10f41d040b1a12601a486e843d015e1f4c3e7929b01624aa40b540b181f64344066825d04ae438c86480b1081e00dc13b40b181f6434412b90c904ba438c07c8fa301624372039d0dd21c210f40a2807321b60d6405f900d01f203ec7d190d104ba095c0b490e321921f4c38f92cb016302c42148dbd21ae03bc3ae40bfa1c2437421e80bf0e4e1d9c0b440bfa1c2051403990db06b2031405f8fa301fa4344849825d04ae438c864871f082e467c05492630a7642948198d59037a20da05fc07321b602fc86e843d015e038c0e787110e361fd43b38744839f01c4057807a80e7437421e80af039e1f4c3e892cb105201cc86880fb01fa40347d1807b925a2622039c0af21ba3a7c750825b04ba095c86a90e3219201ec806841d015242940de87d921ae01840fc8fa3043201cc8494219819a03141a883e500720edc8cb85cb291d07e610c898280f7432486e80f91f4601ec85282472345073e05790dd01c6118420e900d01f612b48684145a1ba438421e8145201a03e40b48fa32126437405780e3125a018c3e987cf259605ac001807882d302bc86e80e308cd051686e90e1087a02bc071809320a601940cc87530ede1f3c27f8461082e10740b440afa1ba02bc1ed90de815f0ee486e80cd1d3e3a8405783df07a23e8c86b80fd01f20d4425490d1201a424c1db84a721c215fc0c7905300ca073c12e90e3028a17420e7d0dd087a024c07184650ede105c20e84ff02d312ec86d414584ae08a486440afa1ba0f1486c4073a4c640ca010c7cf23c9006601082fd089201cc0ba88ef04421e3c14280af0f2e215c13f82a30dda18c4309932902d2168429f8621003102be00b85888043099c290850f0a520e8c0e786ed028a01cc11a8515004211442fb402188fe073c3f28b2f1c1e14540e78073046a05143768cc1015e00848ed926908160a2c1cc41cf828a01cc11a80290abe08fc23181f90b12073c110859283f307e4015423f8a2a118c17c8552839f145403986b50aa614440e7823e8a43143c0148559288e14a4a08898088931454224451d8ce2459228ac0170ab2051428786b3069511fe5cf8531171501ce039847e8a2334542988d3288ff005c2ac4463987614c46284313862e0382039c66f0dda0c4c039852910161acc2874073928a01ca189c2f106251146343866f0d6646d42d1837b27e511265ab853116b510be04382bf24e20bea0f8c671016e10bc8b6865b03e246aa217c6b905c715241788e5f05c5106e98b91e8882b18ec482417182e226c2206c2f9047d0fce00b823687e300f442c43838a3632a204ac043020a0254034844904ba1c549a487511052059405384ff082e10321b0c53b239d0d7e33585c286572cb448b428f8d2e026c48b41d9895209ea0ebc3010c0505a6305841a80ef4c64209931900ee1c7c31940778ce201dc37a84d280ef0a3c0ec816900ee38e498c80a115ba07543c0840e83ab075c0ea8038851f16ec903931926f2169c0ec851d02d201dc71c802b0b7e0e2456c41d986560a3c36186c903b2379a195d3190cc24fc4231842e851f0a3c316832a85ef3e041089094851f4c648d580a10c5e103c36086f501be033422782f70a42395c23f887b053d) (ReplayFast.packedGroup 6 0x1ce69490dc808f011c05587bd0e4601fc05390d9082e108403940ab800a15dc001874b012b2474849407f989e4372036c98901ca349a002d0dd000a01fc0584005812a435c03f90df21ba01b41dc8003212600141f290d920a610ec0c580a90f9e079a054d24d24ee0e8400a92c4800b3e8c86e9093000a438404a90d700fe437c03683b9000600ec806817320ee062454b875b250e02aa01dc0f5000600ec4c487130e2e20a43a580a71d8217ac20b8144800b414c86e807f21be01b41dc8003033202a47d180af24ee4b148498005120502a603f854b012a435c054806c815f0ee4078843d0af63aba054c3e50969025e86f90dd20a610f42bd8003032a23b404b874921b21dcc2aa84ff0a16467c86d4095a126414c0c590dd00fe437c0018a970eb220a43ec900d02e6299483b407f80da13a404a4009873e3e8c0018ea125364b2c4c4807900fe403400494810f061fac1d4827109a9025686e8001012a02a204bca3d0e590256001809721ae3d1c38b874b212603d4694900d02e641dc0c481ad0afe02548704097a126414c03683e321b20fa41128fa280db274c036408b82962932036c09700da13f40a58fa32126022c86b83d9008203b400180790e361d9c86e8095101e438204bc06d0d4a319c86f408b815e4364045800d02b1022e05790d921be022c7d18097082e4374849843b0796054c3e9929b25960e840048262812f02bc86c83cb00da000c51f835321b6025c49f900d0f7a05cc3a5909320ee062405aca9721b9022e02f8001011502be00e806d00be21041a8839503e202bc3e4800102322934019806d00be21041a8839503e2000c05a85a30f0608c4730891522b626aa05ac10d0216017c4208351072a3a7c750948f26b61a1431540af80da017c4208351072a00e443680af0a9207c486f835100023a7c750815f1f460f8405a948114da29bc26186a514ed02d645480df04e2121a057c06d1d3e3a840b681bf0511024e02f81090346049a036c00321ba01b486f8093015e02d409089e0816b437403680b1a1be161484940af80020f3c1ee90d71f46017c04540ab91da414a049c12100da1a944cc838521be4374001809322ae424c2c289ff14021794502409381262662036c4db00d902a64138fa280db437403684df015101b626f90dd092e435c0558481000600044f08a4d1f4601047a387110e2649dc3a3806d06de0dc486c80150b5e0b9425489eb21c215449629052815700041dd83d321b2225c7d140a9892e435c0018423201a48b47d183d31375025e1e5834f088240744c4409380021ffa03dcf110a1901c6075888f014d000e84981330002000c7d19053026a209c8194021884624a2001c0711259000600080212019000600190e12126063c86e857f087a02bc071809301de11843e887cf0faa20a43a58139035a029c0998001008a00ec0b590a51f4604b48688281015500fe211944b0fb1008686e800321c2424c2bf80f901c6414c496891d0eb64b2c01f400d87d2052c8f64003a1ba000c86b8021001a3e8c7a387110e2e493493b874b0e5a436425490df20a601ec86a819721261614281400d8042000c86b90dd01c603e4006900d2126436425490df20a616140e787230e962472010c92d2126003486c84a9017e437a006c00321ae03e4806804721ba108c39687b9105202c2001d0dd0006030421d90d90952437c00682c1012e3e8c09f8020812f43541a880af01fa0f940f18b650e4a1412010d0931f4643742c28021007f3e8c0578989016a403407d9480801b4374001843b21b2414c25490df087e438c05780e301523e8c09f807b21261d2494385850ed61d6c26b8fcf00521e12001d0dd0006025c86f84a920a600347d180952125003607990d9007e02bc07180c9019603f486890930316003412e825721c6432436e81c9045a0a346fd40f382662b84099803f1f4604dc819810b1095025e00184bf01523e8c09f8096815312fc01f86590cca02bc86e80c501fa015486890930b0a12e41a883e5084e2d948fd85c10d9a1b7422190e2812f000c7d1905321ba424c03d87490ece479203dd093031600fc05790dd01c6266c3f988ed0556001483b8eab064e01ea001d09321aa02bc071818d012e3e8c07e90d103c6096c00190df09524364829800d02662b82001c0971f4603f4868832904b60634001900d015e43742c280bf01260d7449180ff10c9025e0c68003201a02bc86e803b012a437c2c2826300431c5c3a58502800702bc86e80e301f203ec7d190d121260ca40c6809521be01ec0018020812b12a404b407b8b0a051c30b8262807f437401f80a9201a05a486b807b1d3e3a8421f843b0872438c86c90db095e12c4214920c80f701ec86f80951f46424c0a390dd0b0a216400280f2812f025c86c40f38152403484980fb012a3e8c03d90df015e038c8299481031620aa010c06301e600820b4c07b21be02547d180a9201a424c0a390dd0b0a03ec868803f015e187c38b871b0e961d9c07b90e302d203040d883270652435436e929d28f502a6054909281df00fc86e8417037902a604a8fa3007601ec86f803f015e43742c28263028e1c4c38b88290e9617ac83b81f321ae02a420b841d01dd07ce04a8fa300f6437c01d80af04c61c4c41481cf8fb2437204ac0f9201a437404a90d70846)) (q (ReplayFast.packedGroup 6 0x436c04c87530eae000c05a400b801a00ec86f800b07c2010c7d1400b80aa4354134818d0076437c00490db01320014819800b1f46018c01e80ed2416098a005c00b21ae015486a82690076437c002801321b201a486e818d0012436c04c80031271004e1f283ec8017015486a8269031a00ec86f800921b6026400290330006121401f8fa30026002c036900d00be012c20c90dc8097002486d834d000a40cc025800306de1ecc10e811680db10840ae40138012436c04c803b21be015486a818d04d200fc7d180052066004c02f900d01ce10847a7934880bf0ee435140138076437c02a90d50026013e07a90dc8027002486d8099031a09a401f8fa3069a001481984850096000c95093491b4e1ce43d892ad0eae0dbc20b8421201a013c4588235035625d486880131d9a089c864403f80c60f5c076920b007d015601d90df000a40cc00190dd0b0a01541f88fa280ab00ec86f90dd0002438400a900d01361a5c871804301ea161402a90d90012436c1a78e9d25361f4c0f340558002026c34b90e30342002486d845300be03843f7825504de432486880f70fae06a43b190d70c3a0d441f28c20808700141dc83ec8077438425480430076005402a837e80bf00240008b2d03421fbc8ad40558d46403201dd0e10952436400490db000a00ec81940438952436400490db000a40cc1dc803b927e00ec829400d802a4032004d0dd2126015486b8009000a40cc00684a921b2414c21d83bb188600ee8c98b78801b424c86e80f5000643840c7857f035a00343ab40219ffa22c2006c05521ae002492692770e5a008486c4009800a00548068043009e002400690d708520f9401d400d801a41dc036809721c1002603690e121be43640029033001a41dc0828015201a000c02f800921ad010e036804321c101b600a900d00da02dc002903321be0054806806d0852435c242804b21ba0f3c20b800d20ee041400189750e7a1d941b885af03b6001400a900d00da10a486b9033001a41dc082841721ba000c86f897500960f3c242873d0eca0dc42d990a480db015486b844f000a40cc0069077020a437c00189750e6a030c20184ff02ca06448294055802a0024806400d802a403400690e12126146c227921b21ae437486f8055082e107c1e7800520661214025834906b20dbc86c87b10fa6054a02ac015201a437c86e800d21c2424c2c2851b089e486c86b83cf000a40cc2428003195235dc1a480bb21b1003686e90df000615ec849818f01ea06b43b0876700aa435c006880e80ab03d42bd8003031e06b43b08767079e203a021cfa321be43740029033000604aa01dc3531a9a12ea006c3c3001a4362010c4a900fe438200ad0dd01d600148198043000601b486f803b21ae0f3c24287d900421c8400a8eb0807701b486f90dd000a40cc021803b21b6107421c83db00e100ee03c800d00da437c86e80050002424c2c2803b1f4601541f28155011101e603690df21ba03ac0029033008643641e1843b00e2105c20e90db06a64fc486e90d90876437c1e1800321c215ec23387cf088e414a036d0dd01d60014819804300da024c86c808b21ae01e484990db20a610745bc8d89014d022e21d808a812703ac00290330086000c1f384a921c2414c03f81030e8220a439b87d9014e045c86b841709020154549408b88460eec038406da1ba0014819804300063e8c69490d7011601b420e807921b5022e86e80031f4634a486b80eb06fe003425490db21c23b04390928700ff0014819800300ad0026214807f089a002203fc00524c2000402d842906a60e6c0508ee300fe229456e81d510da16ea03fc42915dd002600084291dc60bc40048e5b09f2137424982228013436402d842900023b8c1a983b907d2136c7d190dd073603c40cd8009067a1f4c080809280f30d4c001807907720f8c1f490d91f46437407889890876002438887d3249a025203cc353000a40cc0018079001a12a48709053033241bc3a0919110521c5c4c48fa300aa2b8484984df220a498a03cd0dd00f23e8c04584df15c101e6075807f21b210ec002903300860d4c00180790e221c6c9268767012b0e8400a8093a0a6000c1859191087623b47ae907721c208e41c1408b9cb6403403f835321b210ec02a8395082e001481980032126414c931818b01521c7203fc35321b2001481983b907860dfc86f80550b1a2b8426f8395201a424c20b9263014a414a006c3b90002022c03f800c8117438422684170852403482980052066000c0cc906f0e8220a4931909280ff12a41f090de80bf314ca05897480af317482940478c6e1a7c2dd404180060254829403f8082098a006c15f1f4500167508e9f000a0034806800100ae00fc006900d000a05dc74f8ea10d3900fe7fe80b8801b00142bb803f21ae00347d19093008e41dc08490dd00760f7486f84e5109500ee0728003131200ec38b889d21c1011e849800d1f46028c00285430aee000c0ad85eb03021d6c36192cb1312150c2cc91df09520dfa006d09321ba001401f90d7008e000400690df0146150c2bb80030b321b0c0c0805f21b20f0c21d905300e7062c48e80a90ead017e02f83e501260484044403f807e011e0739092807f00142bb8001008e437c03988970116437486c83b9087600fa039c00300e63e8a023c04720a5) (q (ReplayFast.packedGroup 6 0x270ca0889bb0dda26fc2a78933137a015c4e291b503a616fc31c808d01d1027e3428057138a26fc338804f139a027c4e1885f06ca02844e0854f05c21f6c8a893a7138e168c8a393791296184c36986d90cfe0bcc4da8da329560dec41082ca81431bb44df8057138a013c4e689c30d6614ec8de89b705e226b4305918d00963e3c4da409f897e02547a189ca8133271402bc08500ae26ea042c0950109025e1248630812b1a5402f409380ae022e92189ba810b50444e5407f8bfa05d203bc4711c69006e00d86f300ed006e379801b23bd011e33e85ba803715842b1808501161bcc03f940f13661a3c8da85a3228e159403f86f30cea18dc07e80470b2e4ffc72688690035022e2b085650dc20ab2042c9710ac600ac98f80030b2e1da2040c1750c2a2eea03fc5410dd225c437988db005501e62d285bc80c72e0c5dd8063173901de29b855d0b2901ce338936280e33f5473c406f8af22712036c06f04a101a6458802480c70fe40ba405f802e272a027c04f00ab1b9c31b405383d60002027c053009e00a44e54053802e272ca1d885f0991013e37386b10cde3e3c0a0804f1f1e26e40ba885f0dce18bc313861323fa511c4e3899d0d62218c37080fb135a182c02987a524ce0bcc19093fb23b6231c02588e9092e46fa029c60b0b42206c30083f7118d013e2a086e8809726e44db89c31ae226fc00c86af0e7e200c029804f137a012c02a405380a6131202ac9bb00a700644df89c30d5e35c439f88312822014a027c019137e270c3578d710e7e20c40299411098a35c44e180190d5e26fc0278c01282201544dd404f803226fc4e186af1ae21cfc4188053009e3d0a029d1f900a5013e0d38d71097e0064357873f1062013c27380539396453401489b4809f1abc00c81a71ae21d0c3db89bf097e13f44dd804b137a0154412804f13821cc41b580531389013e35781a70e861edc02589bd00aa20942a58327009e171c02bc5f51339015635783d1052e04543768e8f0c5e05d44d6861304f9014e3768549064e152c02789c10e62153c1b289cd0b7e10d436f92b10c6d013e0f889ad10be1abc56e8175093e08844ce81cd050a4572025c3672806064c495873108d60fdc2a5948b1381011e8da91470b46194c2178701008d010e8da914704f6018454940418dda1a0c4f3403f9f1e19c435385a3228e09ec37c8288807b182c11082a303ad005600a801d0d2621e41634015803a19c400a85a3002206ec040800305f652ac3c6401580224aac76880d1037617b48d58011255647dc2844011a28e010424680110b76169c8a38003002a2ca41024015a28e16ec330865b0ce20af40209411121e005c5d9803f000616fc1c48377007a005400886550cc60b2c19a804317ae181430a8d3b0d3206842ad4043a822451c2dd86610cb619c415e8663008219541658335091e0b7a020c0110b76169c8a38003282208043c1820500861f9c37a8299115a012c06e86750081012e02191470dea00f44d94043800600442dd85a7228e08043c1941105ad010616d86550cc2228a01fc01728222eec01ec0110b76169c32a86630cc2451c0019411114e1b9c3a68783040a4d14317803d04820074070868905be0b2c9109380807b004400191470b76169c373874d0f06246401dc7e720b208aa00ac6190de64c7c68c89b280235044006c0171465000e00185bf0b760f941f4913880070074006800300221dc4029886d23560f941f480150fce08ac37a85250cea12d200ac00d00221dc400a80fd0c6e1b9c60840158006014c43691ab07ca092c0df803710f600340088771282219c492c8cc1055a18dc00a886129464ad200ac6e705ae0c7400b800a801b000c008877100a65044006886d10f6092c8d581bf07ca18cc31780fd0dce1bd475d80138f32005c16b800a801b4c7c029809d018a033c1e4925909d200341f291ab0c5e198432a86c10dce32d4a12400da63e18bc27480d3019e028404e86b90d821b9c0f484b480172ecc11b8c9c801300b401988b88007000c14687c8800719c400183e907ca16dc234838100a6002492c812d1176032406682ad0d721b04a55947b00ee12d42ba816f03d1002600183e907ca11a423d80110ee250442e992b51912196400b8bb305ae004400085c50676115c29289b30de6044c974400380060024274811902a9002600880030ae200d43b8805328221cac92c80cd0f5a103c3958017000b2ecc00088cd150a07ac5f94003800613a409680530e5600d4016801128220b7c16d8693084e0014165400388f600d401680110ee2014ca0883eb075a000c349842727060b2c0d08921001202142c880e080131cac09682df000b00cc3978333049e1f22001c3eb075a11ec0169411000612dc002857305ae0b6c3e486eb05da0a440428315068500161f583ad00221dc4a0889b30dea0b745da8ad2800700cc32a8c648003424c0029033000600040c790dd01ea15fc0d6875b250e015a000c00921b6000421c90dc800300ec86f800107c23e8c00a80432019000601d90df000a40cc0008fa3007a03b413187170e9601042c290dc8003001481990e10016438c000805521aa013c01f800d04c2027c0cf9077020a414c0c6803b21be000c86e80150b0a050c806807321ae004c86c403f80ca414a006c05521aa00ec86f818d0012) (ReplayFast.packedGroup 6 0x1a4c066896105f6188c15d80b280b71aec32d869308de1014250804d1b92188a026c6b30d621a4c60c83c1054100c635991c7005e0ecc1da919f1832023417d82bb057d00be8e380f101d21a4c237867300b60134017809b0062070c333404d80b601344cc837508de0e1c04a811d00be03bc3498673007202dc77981c505be214c17d40b780be03bc074869328f1025626d926080bf19cc04a8693009a03a4237805b01e23be4018805f1da605f204ac04d09b6318c34982f108de1ae435886b30d763c8424d93cd010e263c187830d0bba509202dc789009b0a34026846f08b6151c178809501d203c4077846f0ce602dc129922d00b603cc35c8ea3073a0e5a079c7c50d9502de17880f10ce603cc9168217016e1b2c17d923f0576021a05bc09501e2016c074846f0ce61ae475180b7072d03ce237809501e21a4c3398c2704d62f04613826b0d66070c0c18a03233e10c2056c4a308b50256078806581de0162026c12505e23c84349846f0ce601340328095038a1c3204ac06501d2013477c80f101de11bc3398c2d015a02542d685d125ae0b7a04ac69301d20b2c0268ef9185a019417886730b56025456140ad8d2603a4165804d1df230b4178846f0ce612e404ac495066e1b2a032c0e9009a3be417886930ce600dc2d48095092a1b2c0328c2d0d2603a417880f280cb0bc402680e91df216a401b806a809b0bc405680f5080a0aac23786bb07f6153419f849b009a019407b803706921dec0b988d70612207c08387410dfa06d40db83fd267a104207bc2fb0d661ae423780f701f6462404382bb124248fc31a40fb85f61acc349846f097a10048cf808725a20aec91f850681ef0cfc17d86b30d260aac2e080f7097a467c04382bb25c60ff491f8309036a141c12c81f681ef1acc32d86930952462404382bb254e178a07ac2f11e4203c4074869308de125c25c938306a2114c5b2839701ea1ae435886b3183207941e040f586623be2079c06b066e0b2a078c7910a8e0bc411180ef89ba1a4c07686b9236d03b617885471cbd03a607680e9270d03b607480ef133203b2077c0e9279103b601480f308de03a422d82a70ce6197c349807b05e2151c8e382a50cc603c413980ed176601ac07783a881e30a9407840f385e2471c6ae82a5054e11bc074845b024a00e41d9805881e3061c16f406380c62eca077c46f01de0b02074c0f1054a0a9c079809b00720d4407480f1054a0a9c079809b0072197c248850106ea0d44331869305e219cc2a3805901db044407685d881e703cc15282f10ef603c40ef40f3854e197c00e849081e30a94178863e81df1a4c14784bc81db348412640e98d2611bc26e84b8815b48b4241808880af0a9c019869300ae224a030c0ef114e02b46808c7d0dce18dc00e80bb01f61b9c45382410d12012407780ad00c2511c2dd835701d250cc1c8823d01d903a68d28a3f2919018612088a70d6219c403085b700aa52ac370849127f902b6078868d1862229c077801d0b7e100c07980bb048201243588671015a1f2407a805501f6523471a86e2815b229c37382f10dc2178405680e881eb11bc22d8125064503ce2d2836281e3511c45386e700922b7c4a983b681df007405d9447114e01240e98055076e03ec0508f2f118d028623b85691c85012600e8049248602841888003002a053c1fa40a18142198c2d385a30dce1d343cc40ed85be17c2050d1ab00930e241bb842700921b9c392863702f61e62024c0550d6219c402494ab07120ddc430831105e60e141c0924304fe16ec0e681d5002e4f7c96c801919fe1cec8b883050b6a2baa024c5b7002100263498671076201243b885a31e2e00240508015100a0ae415d80cf11ba12d439292e881d74cd41a340e98466093a012c72b0049039e9578ebe81cb19ac51640cb843e1bba061c0c30416085484840c3a116083c84440c1852618a431840bf89e61bb43298e188177229c1208312816b006439f40b18d66499456d40af8a56153c9fa40ab8a5e0c1a004c01f001102a6359841a814b14d424540a18b561e2a04fc19119e50266178825e812b11e41ad404980924f3a01fc08501322dac0ba803f012a2e8435384bf013e0bc40f887e5173e2e5430393cb26e62e2204fc03f012a2e8417887e5013e05d45bd8b951106182404a8ba10d4e12fc04c8b6b0d560d9c9d24099a822021201fc175012a2e845a3803f14562afc1108017174a1bb434186a10c160b3c5ad8099173e451ca2381cd081a2e9a04cca2b002e2e942fa8098813f4f2c5c4403f82ea02545d08a2b157e2d1c1108017174a1bb434186a10d4e5044275891916d617d45cf91b5228e00fc5708af8813350445b54095802e2e9451594110bde2daa049c2790055022e3038174810b005c5d2405f88de0f5202bc2df065d013e9168cea8097013c02589c5012a024c4e5404b80be013c373801b2866012a027c04f00be026400d804a809f021402b89c5287e00aa025c9bf02ea270c33786ed009e2734a0880a11376027c4de86090426012c4e0404f937e05d44e1804f137a182405289c10426022a052c6ed0cde012e269804a814302640ba80a11382504426289bb0dda00644df8d71236a46ac4e3859b0c2a02944de8367015213444d640a98c121aac13e89b6814b1acc29d89b7237a0bc40d789ac8143)))) (q (q (ReplayFast.packedGroup 6 0x10e23681a480730bbc47f854705860fea01bc001001500b603c82e48047002c000828716d9004e0008b6c8017005c5b94003898e02b2000c00300021bb40058f8f0046033c0648012804700b4001800b1f1e000423e8079003619c4011853b0746114446e85a7006d00b60058f8f0dda5044000847d00f2017459780230f021acc03b8d2b0475004e31b8c290ce9002e3428013000601e47ab81d90016008c06e823a8047000c376801b07dd002e376804e800750440058b2f0dda000c19a917a80071bb48bd800b1f1e000423e80031eae2cbc14e82950d36008c016827b06c200e406e93790e1e021c1a540398016008c000800318320d2a016c6ed0c720ed42538c1900e5008e000800b00063e3c7ab86ed004618e426e80428047002c7ab869b09ba38d425e400b800201e459786ed0f02273c03e82830d0e39d48db847d09ce161c001800b136619c42d185df00ce0a22005c67102f60c0c15d812318320e3a001c02323e221a40e987a280031bb4146800b0caa1a8400082d100f90006005865500020a3437686a105aa0bc46ae800280271bb44f3400ba87e07c48d586ed008e0a2c3428e351526000425e40038006168c2d286ed051618e497f40038b4a066c0ea80390c7e16fa000c19b051a19c4001802d0016033c06d80dd034215ac98d8087002601ac00b823705ae07f4000807b0b46011c103407b8a4a2ecc2e2911280d719c41c787990b4607fa009c6ed0d0a3d0c8bd84a5123201cc289400b805a000c00d800b0b46252c2ba86b30135002e016800303360a3401b80130b76169401682f103360a3403d8017063a004403582d716ca002a03dc2f10336004c0168003051a01ac3cc8699124218ca009c02d0006066c14680370026018600b88e0802700b400d828d0006066c01b8013009a15d2009c0df0966114c7688012806f1bb434286a10e9a24641658699124218c2016c19b051a006c373808900f601842b98017123207f418d86fb0e4a2ecc01b80988007000c373802d0cb23cac2b98264805b000c0cd801b005a018415440038036000c06280cf01a2034c2ba853d0931000e146809f127a000c16b88790055000e04f893d005613a444480030216055a04fc28d013e0b7c0158889002a000c0858017063a08dc0b1804a813f198c0238659051a1bb435082d5084e0ae44bc809e816315bc190404d8d6614f417182f10099001647a8004813f1bb41c6823a80fb1bb49c586ed05aa45ea03cc053058a005c34586e712321a8403c94471766000400681eb167901e618186e7288e1d3202ecc290c6d001600b943f11c20174002837d00f10016345846f288e01f402e943f114e0edc00284b9092e0aba002c46f28c6006c030902305ae005c058868b0d6211bc338944718e601f44538c6f09be027c458898d00090176237868b0d6219c40e087c900ba078422d407d88de1a2c338896f00ba01f2058c12f0d621b9c57f838b114e427463184ed162a05dc1d7405d80ba1ac49e940ad899a2e22054cb7506022cfa04fc58b02a2012a04ec2070b460772033c5c1073e0aac36780b1183202f41fe8507067e096404e830903ee4b440d981b900ce104204ec19d25a1026e23b8072812b1b9434086b10cde032a044c6e7018101ee0cd81cb04ee0a4c3184065802e3f52031c01b03b5016e715949f11ca18ba029c01b00c1013e33884d2809b07ec18f40358b92012a013c027006a151c178817e804f11bc02d82f10062151c8e380350ace014c027804d11ea00bc01382dd002e2dcc18e8237221e0f847e6405b809e23d4017805b004e0c7202dc04f004e125c17880310a8e471c01a846f0ace014c02688f5005e0b74111844b07e6441c1ec8fcc80a7022407c8180809f013401a91c70a8e23d4018802f08de014c26c8497009e0b7400b823705e9013e02986b30ca6013c02d842d010e38ac90c405b8a9a0c24359839f0952467c367833f0fc6027c3aa85ff02ce38ea029c653097213d425b404d81da1ae4a194035806a05cc08e91c70a8e00c401782f108de19cc031804d05361c6452682d5038e088c00b82d505f628cc3c1807b0d1e0162026c03502e60bc41298125023a02740298039049e018c0178e99009a1bb4018854704461402026ce190152021a01ac04d00b600d4031c8f90dea0a64464405f886e17ca026c02f00620bc4026405b80be3a3c02d405f8a8e50e401882f10445016e2a3846f00620bc40568184809b151ca1c91c705ba0614916858b009500c63c4804d0062009a029d35104a501364cc8385017e4d646318017009a23d4031404d85e236c437384db002e471c01782dd063a08dc84c905b221e04f402540379136014c47e400585ae0012018c4db005e1ac463186b30d764b0c9e68087063a0d04237908717ae4b5a017c46f01d203bc01791c70062318c26d899906ea00dc3598413010e421c35986b10d2647dc16c82c70972114c0d0857512f60b7a01bc02f0ce603c401889990d2611bc462403181e201942a380310ce61a4c017846f038203c49db81de8063471c01780f10d2611bc32d86bb006200dc311805f1b92128201bc02f238e11bc35d80f1011a0bec01b8dc90576368c2504037805e471c01880e901e2013401b86b30cb61a4c2f18d951c9a528c150404d88de016c02f804d09b2174a02fc6b30cb6) (q (ReplayFast.packedGroup 6 0x47143e182a3017a00bc00980b7034e15f42bf8995009601340054073851a030405682f90c7619148e282e90a960ad2033c055015a1aa4146800526b2030417c8067007e017620a805c80cf0bc402d8613000a005c03389690077002c2fa800c804f009c359803b000d016e14680c1000a4d6400b80ad00aa01cc003807d007e1bcc05f817500fe14bc02d80c480ff0be4354873f107e163c1648851257618f436c850b199101f60398007051a03040029359015a1aa402a80af00f30be405f407382ea1acc14680c1000a4d6400b80ad0d52015405f82f9004e1cfc41f82c90b1e214495d83f700f1009e11a8073004e006203cc6d90c7a152c07182e8807714b401d404d876213a42e99371017a152c33f84f6800b0014030804c800b00140f880c5000e14bc05f80ad0d52015496c80b708da0a3400d80c100ba00fa02ac1750c16182430380a9018a07c400b4053803214b41778052804f009c054402b804600aa029c07d000d00ee01380b680471b9c31b803b00a601e403f80e90dce00ec34688d91f1e1a84168835f0032015400386ad288e00fc24e804b012602140114093945a2b049838b5c810b179c9be407f80760a6c1789175017501e648580e880ab00ec18b868d288e1b9c358856d010a11c47918093019201e402a85570d120a6c03f80ed2862132c16f40938d1a15b418b8092810b15a4373803b0d1a15b431b8f070162014c1af827f11b2006418b944706420c642ab808505760adc05280a128220252042c1db0d42021403281308143028401d40a58076014c0ed832105e6236478f80d3014a02142ad80a681db076c3508783001902c6373863700763c1c14d868d0ada116405886e0807703b434086e70076279a076c07901d3005ca2380d90bd20032068c00b0726034482890b5214e3e541d2908e81c7056c8bc40e188ba002a053d171014d037e0b78006800b0bc40024017802e2eb206dc01715d9020600b808081b3005c5d940d5802e0362069c0170411034600b83688197005c28c40c7802e4fda062c0171705030600b8b62817f005c5a740bd802e2cf205bc017172102d600b8d1e8167005c61d40ad802e2eea054c0171589029e00b8a66814b005c02984ce800b0d54002409388b202c40704005800a024a04fc3f70a3e001a04ec3670015011637a8044813711b429881ec81331acc039408b829247b2044c4fb000d000e001809c8043000c010407f8006204203ec003077901ee001842a80ef000c22f407380063ff2038c0030d3901be00185d680d7000c2e840678006388a027c0030ff5011e0018808808b000c36540438a76001a01bd1a702f1001e01b8007145200dca0880418bea002a01bc017173900b6219800a80530dac0054023a822002a00ec36d0c860292003c001172d000e2e7801d0046000c16686710cde00a4025800703b63f547238df1027604d46b38ced1b95008e00e8029000e19c433781db00e10076338800703b619bc01b801d0cde193c16d82ff002e19c400381db0cde3f54746800b07be0f6c6b381611d21000e00180070cde0b5c33881db006d000e3bc8651000609bc136879880070aac00e86710c9e001c3c0933903b60a7c4e7855701c6008c099901705fe002c0018d531ace358c6ad8d87008a3f2c0c5845d10e6029a001c007139e1e042ab80230c9e007417f802d0ce2076c155866f0006019472340038c9e007417f800b0ce2076c99c867300063a346d08df107ba0f4c4cd8e911d021d040a683931052372c20b92628007193c00e82ff0016405c4e787810ce2192433786731faa000c158811f029a3c9c25c83d310823c32016c00b0ce21b1c3398ee91aea0f4c1e38edf1dc20e4c1a88516804719c40ed866f0081007600e80230d7e00b402193450aad010e0948047251500b601180fd000e30a411580dd0d7e26ca011c02d0046010a023c4550485010e33780070ce2076c020c3ff111a0b7c03788871ca9008e337802d0ce2001c0ed80230c92194402080431faa39e419a82ca8087001c0168029008319bc33881db05b600de0328e78805b19c43378059006e1b14a398007005a3fe414e822b0046192432788a30a96090c30980410ce219cc0f7822f0671010633881db0cde3f545198d67042239ba01bc02d000e19c4337867303b60b5c02c8e79202e13a47ea822f115d00b6003865100461e64137929d059a4ce435f864f0c5e00b448b9382805b19c433784e900b1008e773826d000e080c77986710cde00a47ea85fb1ce5004e17c883a8017002c4b8801300462dbc9e5800a802700fc01b82e516ea011c01b802d0032004c0058041195e153c0218b6d16ae173400580d5286e1a9c65b804b097e181c80f4041808e00dc5b6802d0026173400c8b69009e0354045854f00161cfc020405d85f2153c35b80c7120a02bc3cb863d00fe0b9a027c013008e002c5a98043859e4102020c803130e50dc025402d805a010c023800b0026010416882cf1446012c2e6801901aa013c02e87a516ea00fc5a981a7260e2efc56b40438b06002a020c0131cea002a009c00b002601040058f5709ba0104598803f005a2dd40548b3f05462d9c33f800b1eae12fc378866f09a62da40b885b10cda153c021405d8016035400093cb12b202d2020c00b0082011a027c00b00020912023c02316dd) (ReplayFast.packedGroup 6 0x8c51a86a901ca006439f87a5003a2efc50f4015802a0082001c05d000500ae15c806e800b00142e340039016000a013c93d00050096002875e80431a9c001401f8dda000a00ec0051441000600280010005006e002801a800301040008b5c80370b540094017801e00fa00ac4eb0005004e4e980028023397c001400f92e2000a005c2f91691001e0008002800b000c4bf80011eae138c01f800701c200145be80411449001600180050695001e001800100063e3c37882ef0b9200d4008805f00260dcc0028f5709c600fc4bf8009121a039c00580070952156c0074013801250a2008c0030b9225fc37880910c6d003e0018009144e0bbc3788029013a28b428e8a24801b50440014005800625fc00186531b3e0b4c35e86b11f1e003400280ba801b000c3788091064a023a002c0031f1e1aec3298d9f001a0b4c35e82c300090036001839f05a6263436783f7006e021a005c00b000e02140498ff48017029404a800b1fd1001e7f6906d213e04ec02540058a9a02542ff40038012008c00180c7000a006400392d900aa02b405b803f0e861ed400880bd059a007c006846d0a9e1cc404d8365001e0312006c00505de0032008c003017e00fc05b8005051a02a401180ad231a05d2006c05300ba0112001c01b000a0a3400381db00ca000c1778543001a01141968dcd07f60534012400d800a006c14681db00ca000c0068dcd00ed003600d80050a860bbc146800700220534025933f00d2035c041801b000a0a340ed806501aa3e5403a800c802325ec0024007800a02dc0268011000a0a34031801100260734003801c802702fc002828d0152004496c817503b6008c0568015231602f2008c0130032004405f8055004602b435492d9000a0a3439d879d002e02a437a817511be18ba009c0050046006c0578e7b00ed001e05b805518ce00b2002c0c1000e008c00280a9015a4b6402a80190d521cfc3d28027017d001e05b80c100264b6401180ad017e0be400380c5004214b4033895e804f2c9c0064021804602b405f82f9000a0224379801b041a00ca003c08900460014056801b0a6a001c2a580328027030405b8023018e0d9496c8055017e02b400282f90152004c29a93b30019004e0118005015202b405f82f925b2008400b801b236a00640094021818a008421a80a30046001405480ad017e0be40069267289a465200ec02b002d004e0ba8ed701b10026a1f8009002600ec00b4013801250fc0154009a87e00240188023003a38545e1859b0026036200ec789287e0364a1f8031002e16740118009002705d405e80a9015a02fc040803c8013004c000801300120e1401540098012004c2a3899905de0142004c009024a00240098391179d0026009802b002611bc2ed896f0912012435d805b001236644be811b08a60eac03e80cf0645002623780130bb6136c004896f070a015c70540138a8e004c26e91d680270074017801313320d940118175002e01944a680a70019004e00e91c7002600bc16f804b00ca076c8f680d30019007600e899900260bbc01780390116009a01cc01d13320bbc8e3803905de0b0a01cc2fb0089009e03281db07f6011200ec013092e11bc9c182ef00c2004c24b811d004e00740298044804f0bbc349802f08de032406e830f033e47346d184b918c60de4013804f16c90076009811d04ea01cc675801d08e601f200ec02f238e03347718c630071004e726803f2872008c00e846f09420d94a288e4d1186101c01780711bde074401c93590d26018405680bf084e0304009805300b2011c06f877680731bd403281db007101c601180c7002e183c9ac80ad018a14cc07092bf104a1e6c2a5854f013e109200ed439005e02a2003c005015202b429a805501121c0c3ef873b0f2620fc95d801b003a005c2a180bf02ea032c3d0939b05d60fdc003403380aa02a436b863d016205d200ec01b002e01e4060800300ca0072010c05500e2017435685290a8e4b6441f87ed0066008c01080ab02e90086038854725b200cc02e80b316ae02d417c802080e3152406240218a521b5c31d80208067150c02e8023015a153c01f4021a2c605d2008c0110055007e01f91f9016d001e0ad8006800725ec00182ef022a150c0bf93bf033e1db2001d3bf022a150c177817f0dee036c1a38475051a0acc07180710042006c0119167107a00cc00f810f017247ec15582cf01d6138403d800300ca0342071c179165a18d206dd1670811034e03a8f908143034c85080a11f09034e00580a51f0502ee2dc800b0bfd02c600b859f0c0e4d642228f0301b502be0028064814f001405480c1015a20543d58b27017d022635486ad011202b2005c3c5001502961ef800a81430f34005407580ea002a04cc5ef001502561e8800a81270efc005408587b2002a03fc4c1001501f627f857480e713fc8f340078a46001a036c527000d019e2ae800680bb14f4003405b8a72001a029c6b3000d0076306801c80a30004111404d8902014a013c54500d9004e17c86a900aa14ac02e4005817e016c0ba808101b2009c03380070132019c00386b3000a4d6405686a9051a015441f92bb0e7e214400b859f01820be401f82f108ee01cc009863d0cfe525c05e821b009e01447134013851a030405682f900aa1aa400293590e7e214438187df002e))) (q (ReplayFast.packedGroup 3 0x3400b800b002a00ac00f8007175200840028011014200cc04680c2802300ac00f8007175200540258075000a006c0118baf000200c45a482f9003a3e02005c015009601d400d802b003e001c5d4802100462ebc00784a7095200fc002802f068a3e2400580130da2153c309877d0cae3e04008802500861134036402f804200cc04686330baa030a005c02b003e2ea400083451f1601ac009802f00160bda00ac02b003e001c00a8ba88057003404c401f801a010200ec021003e00cc31b4001801a000400e400380a6000a008c007003e076c04b8010802700ac009403382c2004a018c2bb002500be15b8012805b) (q (ReplayFast.packedGroup 1 0x40028007145a00fc013804b034e000c506860f0059000e0048005144e003401f807f0032008c51a8007145a00a400181f50a9e47240708a24800b) (ReplayFast.packedGroup 0 0xf0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37570 : (runProg 6 (evenMask 217) (s37570,get4 s37570 0) p37570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z6874 u104 104),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),Z4884,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5487,Z1894,Z1894⟩,⟨Z2740,(R (R Z6196 u28 28) u75 75),Z2740,Z2740⟩⟩,⟨⟨Z180,(R (R (R Z4128 u26 26) u84 84) u90 90),Z7334,Z180⟩,⟨Z1184,(R Z5142 u84 84),Z1184,Z1184⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z6370,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,(R Z4370 u93 93),(R Z7688 u28 28),Z387⟩,⟨Z1566,Z5263,Z1566,Z1566⟩,⟨Z2297,(R Z5749 u117 117),Z2297,Z2297⟩,⟨Z3322,Z6588,Z3322,Z3322⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4668,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1750,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1750,Z1750⟩,⟨Z2465,Z6002,Z2465,Z2465⟩,⟨Z3546,(R Z6784 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7048 u75 75) u104 104),(R u65 Z22 65)⟩,⟨Z1032,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1032,Z1032⟩,⟨Z1931,(R (R Z5517 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u120 Z2856 120),Z6238,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4192 u26 26) u90 90),(R (R Z7469 u80 80) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5177 u84 84),Z1235,Z1235⟩,⟨Z2187,(R Z5649 u117 117),Z2187,Z2187⟩,⟨(R Z3119 u116 116),(R Z6412 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4420 u93 93),(R Z7753 u28 28),(R u78 Z479 78)⟩,⟨(R Z1603 u93 93),Z5302,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2344,(R Z5819 u117 117),Z2344,Z2344⟩,⟨Z3375,Z6660,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z4757 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),(R (R Z5398 u26 26) u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z6807,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7185 u75 75),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R Z5095 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5560 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z6280,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4268 u26 26) u90 90),(R Z7530 u28 28),(R u7 Z315 7)⟩,⟨(R Z1388 u75 75),(R (R Z5202 u26 26) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2253,Z5686,Z2253,Z2253⟩,⟨(R u126 Z3202 126),Z6472,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z557,Z4467,Z7822,Z557⟩,⟨(R Z1655 u80 80),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 Z2388 126),Z5856,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z6733 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4791 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨Z2613,(R Z6102 u75 75),Z2613,Z2613⟩,⟨Z3651,Z6826,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R (R Z7254 u28 28) u75 75),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5121 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R (R Z5582 u93 93) u117 117),Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R Z6328 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4308 u26 26) u90 90),(R Z7594 u28 28),(R u71 Z333 71)⟩,⟨Z1458,Z5239,Z1458,Z1458⟩,⟨(R u107 Z2273 107),Z5711,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3259,(R Z6542 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z618,Z4530,Z618,Z618⟩,⟨(R u65 Z1704 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2432 107),Z5968,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3475,(R (R Z6759 u75 75) u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z915 u90 90),Z4842,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1838 52),Z5441,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2664 u116 116),(R Z6150 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3712,(R Z6851 u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z6919,(R u1 Z7 1)⟩,⟨Z973,Z4893,Z973,Z973⟩,⟨Z1899,Z5494,Z1899,Z1899⟩,⟨(R u62 Z2780 62),(R Z6204 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z189,(R Z4138 u84 84),(R Z7398 u80 80),Z189⟩,⟨Z1203,(R Z5150 u84 84),Z1203,Z1203⟩,⟨Z2159,Z5630,Z2159,Z2159⟩,⟨(R u121 Z3055 121),Z6378,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4376 u93 93),(R Z7734 u28 28),(R u65 Z418 65)⟩,⟨Z1578,Z5269,Z1578,Z1578⟩,⟨Z2308,Z5768,Z2308,Z2308⟩,⟨Z3333,(R Z6610 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4692,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R (R Z5375 u26 26) u90 90),Z1754,Z1754⟩,⟨(R Z2477 u64 64),(R Z6012 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,(R Z6790 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R (R Z7072 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z1047,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1047,Z1047⟩,⟨Z1957,(R Z5527 u93 93),Z1957,Z1957⟩,⟨(R u120 Z2860 120),Z6246,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z270,Z4204,(R Z7496 u104 104),Z270⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5183 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2220 107),Z5656,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6428,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z496,Z4428,(R (R Z7760 u28 28) u104 104),Z496⟩,⟨Z1614,(R Z5308 u117 117),Z1614,Z1614⟩,⟨Z2348,Z5831,Z2348,Z2348⟩,⟨Z3382,(R Z6680 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z778,(R Z4763 u84 84),Z778,Z778⟩,⟨(R Z1791 u43 43),(R (R Z5403 u26 26) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2547 121),Z6056,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,Z6811,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R (R (R Z7197 u75 75) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z1113,(R Z5101 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1996 7),(R Z5565 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z6296 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4282 u26 26) u90 90),(R Z7568 u28 28),(R u71 Z320 71)⟩,⟨(R Z1392 u75 75),(R Z5208 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2257,Z5691,Z2257,Z2257⟩,⟨(R u126 Z3209 126),Z6484,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z586,Z4484,Z586,Z586⟩,⟨Z1659,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5868,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3430,Z6741,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1826 52),(R Z5426 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2632,(R Z6112 u80 80),Z2632,Z2632⟩,⟨Z3672,(R Z6834 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,(R Z7262 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5126 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2056 u56 56),Z5590,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6336 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4316 u93 93),(R Z7600 u104 104),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),(R Z5243 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2277 107),Z5725,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3293 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z625,Z4548,Z625,Z625⟩,⟨Z1724,(R (R Z5355 u26 26) u90 90),Z1724,Z1724⟩,⟨(R u107 Z2439 107),Z5976,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3500,Z6767,Z3500,Z3500⟩⟩,⟨⟨Z922,Z4847,Z922,Z922⟩,⟨Z1859,Z5448,Z1859,Z1859⟩,⟨(R u52 Z2670 52),(R Z6170 u75 75),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3727,Z6856,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z6993 u28 28),(R u1 Z14 1)⟩,⟨(R u52 Z980 52),(R Z5061 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1921 u117 117),(R Z5505 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2792 62),(R (R Z6216 u75 75) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z194,(R Z4162 u84 84),(R Z7412 u80 80),Z194⟩,⟨Z1210,(R Z5156 u84 84),Z1210,Z1210⟩,⟨Z2171,Z5637,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6386,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4392 u93 93),(R Z7738 u28 28),(R u65 Z431 65)⟩,⟨Z1586,Z5275,Z1586,Z1586⟩,⟨Z2318,Z5774,Z2318,Z2318⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4708,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5380 u26 26) u90 90),Z1758,Z1758⟩,⟨(R (R Z2502 u80 80) u104 104),Z6020,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3591,(R Z6796 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7079 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5534 u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6256 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z289,Z4228,(R Z7512 u28 28),Z289⟩,⟨Z1359,(R (R Z5189 u84 84) u117 117),Z1359,Z1359⟩,⟨(R u107 Z2232 107),Z5665,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6440,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4446,Z7772,(R Z519 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5315 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2360 62),(R Z5839 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,Z6708,Z3388,Z3388⟩⟩,⟨⟨Z783,Z4772,Z783,Z783⟩,⟨(R u107 Z1799 107),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2563 52),Z6076,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3635,Z6815,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7207 u75 75),(R u65 Z63 65)⟩,⟨(R Z1127 u118 118),(R (R Z5109 u84 84) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R Z5570 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6304 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4290 u26 26) u90 90),(R Z7578 u28 28),(R u71 Z325 71)⟩,⟨Z1430,(R Z5218 u117 117),Z1430,Z1430⟩,⟨Z2261,Z5696,Z2261,Z2261⟩,⟨Z3231,Z6512,Z3231,Z3231⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4496,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,Z5942,Z2411,Z2411⟩,⟨Z3446,(R (R Z6749 u75 75) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z885 u26 26),Z4808,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u52 Z1830 52),Z5431,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2656,Z6120,Z2656,Z2656⟩,⟨Z3690,(R Z6842 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,Z4022,(R Z7275 u75 75),Z141⟩,⟨(R u71 Z1165 71),(R Z5132 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z5597,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6352,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4328,Z7622,(R u7 Z341 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5248,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2281,(R Z5734 u117 117),Z2281,Z2281⟩,⟨(R u126 Z3303 126),(R Z6558 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4582,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1738,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1738,Z1738⟩,⟨(R u107 Z2444 107),Z5984,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3517,Z6773,Z3517,Z3517⟩⟩,⟨⟨Z940,Z4858,Z940,Z940⟩,⟨(R Z1868 u116 116),Z5459,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2680 52),(R Z6178 u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3737,Z6862,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R Z7004 u104 104),(R u1 Z18 1)⟩,⟨(R u52 Z989 52),(R Z5071 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1925,(R Z5513 u93 93),Z1925,Z1925⟩,⟨Z2839,(R Z6224 u75 75),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),(R (R Z7444 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5171 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,(R Z5643 u117 117),Z2180,Z2180⟩,⟨(R (R Z3094 u28 28) u64 64),Z6400,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4404 u93 93),(R Z7744 u28 28),(R u78 Z467 78)⟩,⟨Z1598,(R Z5294 u117 117),Z1598,Z1598⟩,⟨Z2334,Z5781,Z2334,Z2334⟩,⟨Z3357,Z6638,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4720 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R (R Z5392 u26 26) u90 90),Z1762,Z1762⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6036 u75 75),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3608,(R Z6801 u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7134 u28 28),(R u65 Z34 65)⟩,⟨Z1080,(R Z5089 u84 84),Z1080,Z1080⟩,⟨(R u7 Z1981 7),(R Z5540 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z6268,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z296,(R (R (R Z4258 u26 26) u90 90) u93 93),Z7516,Z296⟩,⟨Z1369,(R (R Z5197 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5670,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3195 126),(R Z6456 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z550,(R Z4453 u117 117),Z7800,Z550⟩,⟨Z1643,(R (R Z5322 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u126 Z2380 126),Z5846,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6719,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4786 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1818,Z1818⟩,⟨(R (R Z2607 u116 116) u118 118),Z6086,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3644,Z6821,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R (R Z7238 u28 28) u75 75),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5114 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u104 104),(R Z5576 u93 93),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6314 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4296 u26 26) u90 90),(R Z7590 u28 28),(R u71 Z329 71)⟩,⟨(R Z1443 u90 90),(R Z5228 u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2269 107),(R Z5703 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),Z6532,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),Z4508,(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5344 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u43 43),Z5960,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,(R Z6755 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4834 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),Z5436,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2660 u116 116),Z6136,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3696,(R Z6847 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4042,Z7323,Z163⟩,⟨(R u71 Z1172 71),(R Z5137 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5604 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6362 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4356 u117 117),(R Z7648 u28 28),(R u71 Z361 71)⟩,⟨Z1557,Z5256,Z1557,Z1557⟩,⟨Z2286,(R Z5739 u117 117),Z2286,Z2286⟩,⟨Z3317,Z6576,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z696 78),Z4644,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1743,(R (R Z5365 u26 26) u90 90),Z1743,Z1743⟩,⟨Z2456,Z5994,Z2456,Z2456⟩,⟨Z3528,(R Z6780 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z958,Z4867,Z958,Z958⟩,⟨Z1879,Z5468,Z1879,Z1879⟩,⟨(R (R u52 Z2691 52) u56 56),(R Z6186 u75 75),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩,⟨Z3753,Z6866,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z6875 u104 104),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R Z4885 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,Z5488,Z1895,Z1895⟩,⟨Z2741,(R Z6198 u75 75),Z2741,Z2741⟩⟩,⟨⟨Z182,(R Z4130 u84 84),(R Z7353 u28 28),Z182⟩,⟨Z1187,(R Z5143 u84 84),Z1187,Z1187⟩,⟨Z2145,Z5616,Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z6372,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R Z7693 u28 28),(R u1 Z389 1)⟩,⟨Z1568,(R Z5264 u117 117),Z1568,Z1568⟩,⟨Z2299,Z5752,Z2299,Z2299⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z703 78),Z4676,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1751,(R (R Z5371 u26 26) u90 90),Z1751,Z1751⟩,⟨Z2469,Z6004,Z2469,Z2469⟩,⟨Z3547,(R Z6786 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3824,(R Z7049 u75 75),(R u65 Z23 65)⟩,⟨Z1038,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1038,Z1038⟩,⟨Z1937,(R Z5519 u93 93),Z1937,Z1937⟩,⟨(R u120 Z2857 120),Z6240,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z247,Z4196,Z7490,Z247⟩,⟨(R u57 Z1248 57),(R Z5178 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z5652,Z2188,Z2188⟩,⟨Z3120,Z6416,Z3120,Z3120⟩⟩,⟨⟨Z481,Z4421,(R (R Z7754 u28 28) u104 104),Z481⟩,⟨Z1604,(R Z5303 u117 117),Z1604,Z1604⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨Z3376,Z6664,Z3376,Z3376⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4758 u84 84),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1788,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z6808 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R (R Z7189 u75 75) u80 80),(R u1 Z40 1)⟩,⟨Z1103,(R Z5097 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5561 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6284,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4272 u26 26) u90 90),Z7535,(R u7 Z317 7)⟩,⟨Z1389,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1389,Z1389⟩,⟨Z2254,Z5687,Z2254,Z2254⟩,⟨(R u126 Z3203 126),(R Z6476 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z559,Z4470,(R Z7823 u104 104),Z559⟩,⟨(R Z1656 u80 80),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5858 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3425,Z6735,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4792 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z5423 u93 93),Z1823,Z1823⟩,⟨(R u52 Z2619 52),(R Z6104 u75 75),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3663,(R Z6829 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3994 u93 93),(R (R Z7256 u28 28) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5122 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),(R (R Z5583 u93 93) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z6330 u80 80) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R Z4310 u26 26) u90 90),(R Z7596 u28 28),Z334⟩,⟨Z1461,Z5240,Z1461,Z1461⟩,⟨(R u107 Z2274 107),Z5712,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3260,(R Z6544 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R Z620 u14 14),Z4536,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1706,(R (R Z5350 u26 26) u90 90),Z1706,Z1706⟩,⟨(R u107 Z2433 107),(R Z5970 u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3489,(R Z6760 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4843,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1846,Z5443,Z1846,Z1846⟩,⟨Z2665,(R Z6152 u104 104),Z2665,Z2665⟩,⟨Z3713,Z6852,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,Z6948,(R u1 Z9 1)⟩,⟨(R u52 Z974 52),(R Z4900 u117 117),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1902,(R Z5495 u117 117),Z1902,Z1902⟩,⟨(R u62 Z2781 62),(R Z6208 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4142 u84 84),(R Z7400 u80 80),(R Z190 u84 84)⟩,⟨(R Z1205 u56 56),(R Z5151 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5631,Z2161,Z2161⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6380,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4380 u93 93),(R Z7735 u28 28),(R u65 Z421 65)⟩,⟨Z1579,Z5270,Z1579,Z1579⟩,⟨Z2310,Z5769,Z2310,Z2310⟩,⟨Z3337,(R Z6612 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4696 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5376 u26 26) u90 90),Z1755,Z1755⟩,⟨(R Z2479 u64 64),Z6014,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3575,(R Z6792 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z7075 u80 80),(R u65 Z27 65)⟩,⟨Z1049,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1049,Z1049⟩,⟨Z1968,(R (R Z5528 u93 93) u117 117),Z1968,Z1968⟩,⟨(R Z2877 u117 117),Z6248,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z271 u14 14),Z4206,Z7498,(R Z271 u14 14)⟩,⟨Z1341,(R Z5185 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2221 107),(R Z5659 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6432 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z514,Z4432,(R (R Z7762 u28 28) u104 104),Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5309 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),(R Z5834 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,(R Z6688 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4764 u84 84) u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1793 107),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2548 121),(R Z6062 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,Z6812,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R Z7198 u75 75) u80 80),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5102 u84 84) u93 93),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5566 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R Z6298 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4284 u26 26) u90 90),Z7569,(R u71 Z321 71)⟩,⟨(R Z1393 u75 75),Z5209,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2258,Z5692,Z2258,Z2258⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6492,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z587,Z4486,Z587,Z587⟩,⟨(R u1 Z1663 1),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z5871 u117 117),Z2401,Z2401⟩,⟨Z3441,(R Z6743 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4797 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R (R Z5427 u93 93) u117 117),Z1827,Z1827⟩,⟨Z2651,Z6114,Z2651,Z2651⟩,⟨Z3675,Z6836,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4006,(R Z7265 u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5127 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6340 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4318,Z7602,(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),Z5245,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2278 107),Z5730,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3294 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4560,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1726,(R (R Z5356 u26 26) u90 90),Z1726,Z1726⟩,⟨(R u107 Z2440 107),Z5978,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,Z6770,Z3501,Z3501⟩⟩,⟨⟨Z926,Z4848,Z926,Z926⟩,⟨(R (R Z1865 u104 104) u116 116),Z5453,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u52 Z2674 52),(R Z6172 u75 75),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3732,Z6857,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z6995 u28 28),(R u1 Z15 1)⟩,⟨Z982,(R Z5062 u84 84),Z982,Z982⟩,⟨(R Z1922 u117 117),Z5508,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,(R Z6218 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4168 u84 84),(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5165 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,Z5638,Z2173,Z2173⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6390,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4396 u93 93),(R Z7740 u28 28),(R Z436 u75 75)⟩,⟨Z1588,Z5285,Z1588,Z1588⟩,⟨Z2320,(R Z5775 u117 117),Z2320,Z2320⟩,⟨Z3352,Z6632,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4714 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R (R Z5381 u26 26) u90 90),Z1759,Z1759⟩,⟨(R Z2503 u80 80),Z6026,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3593,Z6797,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7097 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),(R Z5535 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6258,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4240 u117 117),Z7513,(R u78 Z290 78)⟩,⟨(R Z1363 u28 28),(R Z5192 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2236 107),Z5666,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6448,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,Z4448,(R Z7777 u104 104),Z546⟩,⟨Z1633,(R (R Z5317 u26 26) u90 90),Z1633,Z1633⟩,⟨(R u62 Z2362 62),Z5841,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R Z6714 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z811,Z4774,Z811,Z811⟩,⟨(R u107 Z1805 107),(R (R Z5410 u26 26) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 Z2576 52),Z6078,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3637,Z6817,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R (R Z7217 u28 28) u75 75),(R u65 Z64 65)⟩,⟨(R Z1128 u118 118),(R (R Z5110 u84 84) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5571 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),(R Z6308 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4292 u26 26) u90 90),Z7585,(R u71 Z326 71)⟩,⟨Z1439,Z5221,Z1439,Z1439⟩,⟨Z2262,Z5697,Z2262,Z2262⟩,⟨(R Z3232 u64 64),(R Z6516 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z4498 u117 117),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5340 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z5954,Z2415,Z2415⟩,⟨Z3447,(R Z6751 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z887,(R (R Z4822 u93 93) u117 117),Z887,Z887⟩,⟨Z1831,Z5432,Z1831,Z1831⟩,⟨Z2657,Z6122,Z2657,Z2657⟩,⟨Z3691,(R (R Z6843 u28 28) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z158,Z4026,Z7309,Z158⟩,⟨(R u71 Z1167 71),(R Z5133 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5600,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6354,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4340,Z7637,(R u7 Z342 7)⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨Z2282,Z5736,Z2282,Z2282⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6560 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4584,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1739,(R (R Z5361 u26 26) u90 90),Z1739,Z1739⟩,⟨(R u107 Z2446 107),Z5988,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3519,(R Z6774 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z941,Z4861,Z941,Z941⟩,⟨(R (R Z1869 u104 104) u116 116),Z5462,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u52 Z2681 52),(R Z6180 u75 75),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3739,Z6863,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R (R Z7038 u75 75) u80 80),(R u65 Z19 65)⟩,⟨Z1023,(R Z5072 u84 84),Z1023,Z1023⟩,⟨Z1927,(R Z5514 u93 93),Z1927,Z1927⟩,⟨Z2843,(R Z6232 u75 75),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4184 u84 84),(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5172 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,Z5645,Z2183,Z2183⟩,⟨Z3107,Z6404,Z3107,Z3107⟩⟩,⟨⟨Z470,(R (R Z4408 u93 93) u117 117),(R (R Z7749 u28 28) u104 104),Z470⟩,⟨(R Z1600 u93 93),Z5296,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3359,Z6644,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4732,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1763,Z1763⟩,⟨Z2507,Z6040,Z2507,Z2507⟩,⟨Z3609,Z6803,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7136 u28 28),(R u1 Z36 1)⟩,⟨Z1082,(R Z5091 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5549 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6272,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4260 u26 26) u90 90) u93 93),(R Z7522 u28 28),(R u7 Z306 7)⟩,⟨Z1372,(R (R Z5198 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5671,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z551,Z4462,(R Z7808 u104 104),Z551⟩,⟨Z1650,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1650,Z1650⟩,⟨(R u126 Z2382 126),(R Z5848 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z6722,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4787 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5417 u26 26) u90 90),Z1819,Z1819⟩,⟨(R (R Z2608 u116 116) u118 118),Z6090,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3645,Z6822,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u84 84),(R (R Z7248 u28 28) u75 75),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5115 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R (R Z5577 u93 93) u117 117),Z2035,Z2035⟩,⟨(R u121 Z2958 121),(R Z6316 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7591 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5230 u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2270 107),Z5707,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3246,(R Z6534 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5345 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u43 43),(R Z5962 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,(R Z6756 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4838,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1835 52),Z5437,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2661 u116 116),Z6142,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3707,Z6848,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,Z4046,Z7325,Z164⟩,⟨(R u71 Z1174 71),(R Z5138 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5606,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6364 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R Z7649 u28 28),(R u71 Z363 71)⟩,⟨Z1558,Z5257,Z1558,Z1558⟩,⟨Z2288,Z5741,Z2288,Z2288⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4646,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1744,(R (R Z5366 u26 26) u90 90),Z1744,Z1744⟩,⟨Z2459,Z5996,Z2459,Z2459⟩,⟨Z3531,(R Z6781 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z961,(R Z4879 u117 117),Z961,Z961⟩,⟨Z1885,Z5472,Z1885,Z1885⟩,⟨Z2729,(R Z6188 u75 75),Z2729,Z2729⟩,⟨Z3754,Z6868,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z6878,(R u1 Z5 1)⟩,⟨Z969,Z4887,Z969,Z969⟩,⟨Z1897,Z5489,Z1897,Z1897⟩,⟨Z2744,(R Z6200 u75 75),Z2744,Z2744⟩⟩,⟨⟨Z185,(R (R Z4133 u84 84) u93 93),Z7364,Z185⟩,⟨Z1193,(R Z5146 u84 84),Z1193,Z1193⟩,⟨Z2151,Z5625,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6374,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u93 93),(R Z7713 u104 104),(R u1 Z392 1)⟩,⟨Z1574,Z5266,Z1574,Z1574⟩,⟨Z2304,Z5761,Z2304,Z2304⟩,⟨Z3326,Z6600,Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4686,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1752,(R (R Z5372 u26 26) u90 90),Z1752,Z1752⟩,⟨Z2472,Z6008,Z2472,Z2472⟩,⟨Z3548,(R (R Z6788 u80 80) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3825,(R Z7050 u75 75),(R u65 Z24 65)⟩,⟨Z1044,(R (R (R Z5077 u26 26) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1945,(R Z5520 u93 93),Z1945,Z1945⟩,⟨(R u120 Z2858 120),Z6242,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4197 u93 93),(R Z7491 u28 28),(R Z268 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5181 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2216 107),Z5653,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3121 u116 116),Z6420,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z484 78),Z4422,(R Z7755 u28 28),(R u78 Z484 78)⟩,⟨(R Z1605 u93 93),Z5305,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2346,Z5822,Z2346,Z2346⟩,⟨Z3378,Z6672,Z3378,Z3378⟩⟩,⟨⟨Z765,(R Z4761 u84 84),Z765,Z765⟩,⟨(R Z1789 u43 43),(R (R Z5401 u26 26) u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),Z6050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z6809,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u1 Z41 1)⟩,⟨Z1105,(R (R Z5098 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4274 u26 26) u90 90),Z7561,(R u71 Z318 71)⟩,⟨(R Z1390 u75 75),(R (R Z5206 u26 26) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2255,Z5688,Z2255,Z2255⟩,⟨(R u126 Z3205 126),Z6478,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z561,Z4472,(R Z7824 u104 104),Z561⟩,⟨(R Z1657 u80 80),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2391 126),(R Z5859 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z6738 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4793 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1824 52),(R Z5424 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2620 52),Z6108,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3668,Z6830,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3997,(R Z7259 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u56 56),(R Z5586 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z6332 u80 80) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4312 u26 26) u90 90),Z7598,(R u7 Z335 7)⟩,⟨Z1464,Z5241,Z1464,Z1464⟩,⟨(R u107 Z2275 107),Z5715,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3291 126),(R Z6546 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4540 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,(R (R Z5351 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u107 Z2434 107),(R Z5972 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3495,(R Z6761 u75 75),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4844,Z917,Z917⟩,⟨Z1848,Z5446,Z1848,Z1848⟩,⟨(R u52 Z2668 52),Z6154,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3715,Z6853,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z6961 u28 28),(R u1 Z12 1)⟩,⟨Z976,(R (R (R Z5057 u26 26) u84 84) u90 90),Z976,Z976⟩,⟨Z1919,Z5498,Z1919,Z1919⟩,⟨(R u62 Z2789 62),(R Z6210 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4144 u84 84),(R (R Z7401 u28 28) u80 80),(R Z191 u84 84)⟩,⟨(R Z1206 u56 56),(R Z5152 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,Z5633,Z2162,Z2162⟩,⟨(R u121 Z3057 121),(R Z6382 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u93 93),(R (R Z7736 u28 28) u104 104),(R u65 Z422 65)⟩,⟨Z1584,Z5271,Z1584,Z1584⟩,⟨Z2313,Z5772,Z2313,Z2313⟩,⟨Z3339,Z6614,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R (R Z5377 u26 26) u90 90),Z1756,Z1756⟩,⟨(R Z2480 u64 64),Z6016,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3579,Z6793,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R (R Z7077 u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5530 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 Z2913 120),Z6252,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u78 Z287 78),Z4216,Z7500,(R u78 Z287 78)⟩,⟨Z1352,(R Z5186 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2223 107),Z5661,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6434,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4440,(R Z7763 u28 28),(R Z515 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z5837,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z6690,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4768 u26 26) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1796 107),(R (R Z5406 u26 26) u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2556 u117 117),Z6068,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,(R Z6813 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7199 u75 75) u80 80),(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),(R (R Z5103 u84 84) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5567 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z6300 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4286 u26 26) u90 90),Z7572,(R u71 Z322 71)⟩,⟨Z1426,Z5210,Z1426,Z1426⟩,⟨Z2259,Z5693,Z2259,Z2259⟩,⟨Z3211,Z6500,Z3211,Z3211⟩⟩,⟨⟨Z588,Z4490,Z588,Z588⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z5874,Z2403,Z2403⟩,⟨Z3443,Z6744,Z3443,Z3443⟩⟩,⟨⟨Z864,(R (R Z4798 u26 26) u90 90),Z864,Z864⟩,⟨(R u52 Z1828 52),(R Z5429 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2652,Z6116,Z2652,Z2652⟩,⟨Z3677,(R Z6839 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R (R Z7267 u75 75) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5128 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6348 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4319,Z7612,(R u7 Z339 7)⟩,⟨(R u126 Z1541 126),Z5246,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2279,Z5731,Z2279,Z2279⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6554 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4562,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1729,(R (R Z5357 u26 26) u90 90),Z1729,Z1729⟩,⟨Z2441,Z5980,Z2441,Z2441⟩,⟨Z3503,Z6771,Z3503,Z3503⟩⟩,⟨⟨Z935,Z4853,Z935,Z935⟩,⟨(R Z1866 u104 104),Z5457,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u52 Z2675 52),(R (R Z6174 u75 75) u80 80),(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3733,(R Z6858 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R (R Z6996 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u52 Z983 52),(R Z5066 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1923 u117 117),(R Z5509 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2836,(R Z6220 u75 75),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4172 u84 84),(R Z7414 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5167 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,(R Z5639 u117 117),Z2175,Z2175⟩,⟨Z3071,Z6392,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4397 u93 93),(R Z7742 u28 28),Z440⟩,⟨Z1589,Z5290,Z1589,Z1589⟩,⟨Z2323,Z5777,Z2323,Z2323⟩,⟨Z3353,(R Z6634 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4716 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R (R Z5390 u26 26) u90 90),Z1760,Z1760⟩,⟨(R (R Z2504 u80 80) u104 104),Z6028,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3594,Z6798,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7104,(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5537 u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6260,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u78 Z291 78),Z4248,Z7514,(R u78 Z291 78)⟩,⟨(R Z1364 u28 28),(R (R (R Z5194 u26 26) u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5667,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u62 Z3191 62),Z6452,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z547,Z4450,(R Z7798 u104 104),Z547⟩,⟨Z1637,(R (R Z5320 u26 26) u90 90),Z1637,Z1637⟩,⟨(R u62 Z2365 62),Z5842,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,Z6715,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4784 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R (R Z5411 u26 26) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,(R Z6082 u104 104),Z2585,Z2585⟩,⟨Z3641,(R Z6819 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R (R Z7222 u75 75) u104 104),(R u65 Z65 65)⟩,⟨Z1129,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5572 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4294 u26 26) u90 90),(R Z7588 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5222 u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z5700,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3233 u64 64),Z6520,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4500 u117 117),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u65 Z1694 65),(R (R Z5341 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),Z5956,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R Z6752 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z897,(R Z4825 u93 93),Z897,Z897⟩,⟨(R u52 Z1832 52),Z5433,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2658,Z6124,Z2658,Z2658⟩,⟨Z3692,(R Z6844 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z161,Z4030,Z7320,Z161⟩,⟨(R u71 Z1169 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5601,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6356,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R Z7643 u28 28),(R u7 Z343 7)⟩,⟨Z1554,Z5253,Z1554,Z1554⟩,⟨Z2283,Z5737,Z2283,Z2283⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6566 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4624,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1740,(R (R Z5362 u26 26) u90 90),Z1740,Z1740⟩,⟨Z2451,(R Z5990 u28 28),Z2451,Z2451⟩,⟨Z3521,Z6776,Z3521,Z3521⟩⟩,⟨⟨Z942,Z4863,Z942,Z942⟩,⟨(R (R Z1870 u104 104) u116 116),Z5463,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u52 Z2682 52),(R Z6182 u75 75),(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3750,(R Z6864 u104 104),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R (R Z7043 u28 28) u75 75),(R u65 Z20 65)⟩,⟨Z1027,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1027,Z1027⟩,⟨Z1928,(R Z5515 u93 93),Z1928,Z1928⟩,⟨(R Z2848 u56 56),(R Z6234 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4188 u84 84),(R Z7461 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5173 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,Z5646,Z2185,Z2185⟩,⟨Z3116,Z6408,Z3116,Z3116⟩⟩,⟨⟨(R u78 Z473 78),(R Z4416 u93 93),(R Z7750 u28 28),(R u78 Z473 78)⟩,⟨(R Z1601 u93 93),(R Z5299 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2339,(R Z5784 u117 117),Z2339,Z2339⟩,⟨Z3372,Z6652,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R (R Z5395 u26 26) u90 90),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z6042 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z6805,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7153 u104 104),(R u1 Z37 1)⟩,⟨Z1088,(R Z5092 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5550 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z6276 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4264 u26 26) u90 90),(R (R Z7526 u28 28) u104 104),(R u7 Z309 7)⟩,⟨Z1376,(R (R Z5200 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5683 u117 117),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3199 126),Z6464,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z553,Z4464,Z7812,Z553⟩,⟨(R Z1653 u80 80),(R (R Z5325 u26 26) u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5852,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3420,Z6724,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4788 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5419 u93 93),Z1820,Z1820⟩,⟨(R Z2611 u118 118),Z6092,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3647,Z6823,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3986 u26 26) u90 90),(R (R Z7251 u28 28) u75 75),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5119 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z5579 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2959 121),(R Z6318 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z7592 u28 28) u104 104),(R u71 Z331 71)⟩,⟨(R Z1445 u84 84),(R (R Z5231 u93 93) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2271 107),Z5709,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3257,(R Z6536 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z612,Z4516,Z612,Z612⟩,⟨(R u65 Z1701 65),(R (R Z5346 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2428 107),(R Z5964 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,(R Z6757 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R Z913 u84 84),Z4839,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,Z5438,Z1836,Z1836⟩,⟨(R Z2662 u116 116),Z6144,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3708,Z6849,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,(R Z4124 u84 84),Z7326,Z165⟩,⟨(R u71 Z1175 71),(R Z5140 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5607,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),Z6366,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4364,(R Z7651 u28 28),(R u71 Z366 71)⟩,⟨Z1560,Z5261,Z1560,Z1560⟩,⟨Z2294,(R Z5743 u117 117),Z2294,Z2294⟩,⟨Z3319,(R Z6584 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4650,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1746,(R (R Z5367 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2461,Z5998,Z2461,Z2461⟩,⟨Z3534,(R Z6782 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R Z964 u84 84),Z4882,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,(R Z5484 u117 117),Z1888,Z1888⟩,⟨Z2735,(R Z6192 u75 75),Z2735,Z2735⟩,⟨Z3756,(R Z6869 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z6880,(R u1 Z6 1)⟩,⟨Z971,Z4889,Z971,Z971⟩,⟨Z1898,Z5493,Z1898,Z1898⟩,⟨(R u62 Z2777 62),(R Z6202 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4136 u84 84) u93 93),Z7367,(R Z188 u84 84)⟩,⟨Z1199,(R Z5147 u84 84),Z1199,Z1199⟩,⟨Z2157,Z5627,Z2157,Z2157⟩,⟨(R u121 Z3048 121),Z6376,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4374 u93 93),(R Z7733 u28 28),(R u1 Z398 1)⟩,⟨Z1577,Z5267,Z1577,Z1577⟩,⟨Z2306,Z5762,Z2306,Z2306⟩,⟨Z3328,Z6604,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1753,(R (R Z5374 u26 26) u90 90),Z1753,Z1753⟩,⟨(R Z2475 u64 64),(R Z6010 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,(R Z6789 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7069 u80 80),(R u65 Z25 65)⟩,⟨Z1046,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1046,Z1046⟩,⟨Z1949,(R Z5524 u93 93),Z1949,Z1949⟩,⟨(R u120 Z2859 120),Z6244,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4200 u93 93),Z7493,(R Z269 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5182 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2217 107),Z5655,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3124,Z6424,Z3124,Z3124⟩⟩,⟨⟨(R Z490 u90 90),Z4424,(R (R Z7759 u28 28) u104 104),(R Z490 u90 90)⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨Z2347,(R Z5828 u117 117),Z2347,Z2347⟩,⟨Z3380,(R Z6674 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z777,(R Z4762 u84 84),Z777,Z777⟩,⟨(R Z1790 u43 43),(R (R Z5402 u26 26) u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),Z6052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z6810,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R (R Z7195 u75 75) u80 80),(R u1 Z42 1)⟩,⟨Z1108,(R Z5100 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5564 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),(R Z6294 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4276 u26 26) u90 90),Z7563,(R u71 Z319 71)⟩,⟨(R Z1391 u75 75),(R (R Z5207 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2256,(R Z5689 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z6480,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z564,Z4474,Z7827,Z564⟩,⟨(R Z1658 u80 80),(R (R (R Z5333 u26 26) u90 90) u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5864 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3428,Z6740,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4794 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5425 u93 93),Z1825,Z1825⟩,⟨(R u52 Z2623 52),(R Z6110 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3670,Z6832,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3998,(R (R Z7260 u75 75) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5125 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),Z5588,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6334 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4314 u93 93),Z7599,(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),Z5242,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2276 107),Z5716,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6548 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4546,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1723,(R (R Z5353 u26 26) u90 90),Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z5974,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3498,Z6766,Z3498,Z3498⟩⟩,⟨⟨Z919,(R Z4845 u117 117),Z919,Z919⟩,⟨Z1853,Z5447,Z1853,Z1853⟩,⟨(R u52 Z2669 52),Z6160,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3725,Z6855,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z6992 u28 28),(R u1 Z13 1)⟩,⟨(R u52 Z977 52),(R Z5058 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1920 u117 117),Z5502,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6212 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4148 u84 84),(R Z7403 u80 80),(R Z192 u84 84)⟩,⟨(R Z1207 u56 56),(R Z5155 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z5636,Z2164,Z2164⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6384 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4390 u93 93),(R Z7737 u28 28),(R u65 Z430 65)⟩,⟨Z1585,(R Z5273 u117 117),Z1585,Z1585⟩,⟨Z2316,Z5773,Z2316,Z2316⟩,⟨Z3341,Z6620,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1757,Z1757⟩,⟨(R Z2501 u104 104),Z6018,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3589,Z6795,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7078 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5531 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6254 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z288 78),Z4224,Z7501,(R u78 Z288 78)⟩,⟨Z1358,(R (R Z5188 u84 84) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2226 107),Z5664,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6436,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4444,(R Z7765 u28 28),(R Z518 u43 43)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z5838,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,Z6700,Z3386,Z3386⟩⟩,⟨⟨(R Z782 u14 14),(R Z4770 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1797,(R (R Z5407 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3633,Z6814,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7204 u75 75),(R u65 Z62 65)⟩,⟨(R Z1126 u118 118),(R (R Z5108 u84 84) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R Z6302 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4288 u26 26) u90 90),Z7575,(R u71 Z324 71)⟩,⟨Z1427,Z5216,Z1427,Z1427⟩,⟨Z2260,(R Z5694 u117 117),Z2260,Z2260⟩,⟨Z3230,Z6508,Z3230,Z3230⟩⟩,⟨⟨Z592,Z4494,Z592,Z592⟩,⟨(R u1 Z1672 1),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,Z5930,Z2404,Z2404⟩,⟨Z3445,Z6745,Z3445,Z3445⟩⟩,⟨⟨Z877,(R Z4799 u93 93),Z877,Z877⟩,⟨Z1829,(R Z5430 u93 93),Z1829,Z1829⟩,⟨Z2655,Z6118,Z2655,Z2655⟩,⟨Z3689,(R Z6841 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R (R Z7273 u75 75) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5131 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5596,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6350,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R Z7613 u104 104),(R u7 Z340 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5247,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2280,Z5733,Z2280,Z2280⟩,⟨(R u126 Z3302 126),(R Z6556 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4564,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1734,(R (R Z5358 u26 26) u90 90),Z1734,Z1734⟩,⟨Z2443,Z5982,Z2443,Z2443⟩,⟨Z3505,Z6772,Z3505,Z3505⟩⟩,⟨⟨Z938,Z4854,Z938,Z938⟩,⟨(R (R Z1867 u104 104) u116 116),Z5458,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u52 Z2676 52),(R (R Z6176 u75 75) u80 80),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3735,Z6859,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R Z6997 u28 28),(R u1 Z17 1)⟩,⟨(R u52 Z986 52),(R Z5068 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1924,(R Z5511 u93 93),Z1924,Z1924⟩,⟨Z2837,(R Z6222 u75 75),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4176 u84 84) u117 117),(R (R Z7418 u80 80) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5168 u84 84) u117 117),Z1222,Z1222⟩,⟨Z2177,Z5642,Z2177,Z2177⟩,⟨(R u52 Z3079 52),Z6398,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4400 u93 93),(R (R Z7743 u28 28) u104 104),(R Z462 u14 14)⟩,⟨Z1597,Z5292,Z1597,Z1597⟩,⟨Z2332,Z5778,Z2332,Z2332⟩,⟨Z3355,(R Z6636 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4719 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R (R Z5391 u26 26) u90 90),Z1761,Z1761⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6034 u75 75),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3596,Z6799,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R Z7128 u28 28),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5088 u84 84) u93 93),Z1079,Z1079⟩,⟨Z1977,(R (R Z5538 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6264,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4254 u26 26) u90 90),Z7515,(R u78 Z293 78)⟩,⟨Z1368,(R (R Z5195 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5668 u117 117),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6454 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z548,Z4452,Z7799,Z548⟩,⟨Z1639,(R (R Z5321 u26 26) u90 90),Z1639,Z1639⟩,⟨(R u126 Z2377 126),Z5845,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z6718,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1814,Z1814⟩,⟨Z2596,(R Z6084 u104 104),Z2596,Z2596⟩,⟨Z3642,Z6820,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z7224 u75 75),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4295 u26 26) u90 90),(R Z7589 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5223 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2267 u43 43),Z5701,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3234 u64 64),Z6524,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z596 u75 75),Z4506,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u65 Z1695 65),(R (R Z5342 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2425,Z5958,Z2425,Z2425⟩,⟨Z3469,(R (R Z6754 u28 28) u75 75),Z3469,Z3469⟩⟩,⟨⟨Z909,Z4826,Z909,Z909⟩,⟨Z1833,Z5435,Z1833,Z1833⟩,⟨Z2659,(R Z6130 u28 28),Z2659,Z2659⟩,⟨Z3694,(R Z6845 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z162,(R Z4034 u117 117),(R Z7322 u28 28),Z162⟩,⟨(R u71 Z1171 71),(R Z5136 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5603,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3019 57),Z6360,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4352,(R Z7646 u28 28),(R u7 Z344 7)⟩,⟨Z1555,(R Z5254 u117 117),Z1555,Z1555⟩,⟨Z2285,Z5738,Z2285,Z2285⟩,⟨(R u126 Z3306 126),Z6572,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4642,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1741,(R (R Z5363 u26 26) u90 90),Z1741,Z1741⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3525,(R Z6779 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z943,Z4866,Z943,Z943⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨(R u52 Z2686 52),(R Z6184 u75 75),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3752,Z6865,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7046 u75 75),(R u65 Z21 65)⟩,⟨Z1030,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z1030,Z1030⟩,⟨Z1930,(R Z5516 u93 93),Z1930,Z1930⟩,⟨(R Z2850 u56 56),(R Z6236 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4190 u26 26) u90 90),(R (R Z7463 u80 80) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5176 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,(R Z5648 u117 117),Z2186,Z2186⟩,⟨(R Z3118 u116 116),(R Z6410 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4418 u93 93),(R Z7751 u28 28),(R u78 Z477 78)⟩,⟨(R Z1602 u93 93),Z5301,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2342,Z5788,Z2342,Z2342⟩,⟨Z3373,(R Z6656 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4754 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5397 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R Z6044 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z6806,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7179 u75 75),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),(R Z5094 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5559 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z6278,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4266 u26 26) u90 90),(R Z7528 u28 28),(R u7 Z314 7)⟩,⟨Z1378,(R (R Z5201 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2242,Z5685,Z2242,Z2242⟩,⟨(R u126 Z3200 126),Z6468,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z555,Z4466,Z7814,Z555⟩,⟨Z1654,(R (R (R Z5328 u26 26) u90 90) u93 93),Z1654,Z1654⟩,⟨(R u126 Z2386 126),Z5855,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z6726 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4789 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1821 52),(R Z5420 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6098,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3649,(R Z6824 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3988 u26 26) u90 90),(R (R Z7253 u28 28) u75 75),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5120 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,(R Z5580 u93 93),Z2048,Z2048⟩,⟨(R u121 Z2960 121),(R Z6324 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4306 u26 26) u90 90),(R Z7593 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5234 u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2272 107),Z5710,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3258,(R Z6538 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z615,Z4524,Z615,Z615⟩,⟨(R u65 Z1703 65),(R (R Z5347 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,Z5966,Z2430,Z2430⟩,⟨Z3473,(R Z6758 u75 75),Z3473,Z3473⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4841,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1837 52),(R Z5439 u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2663 u116 116),Z6148,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3710,Z6850,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4126 u26 26) u84 84) u90 90),Z7329,Z166⟩,⟨Z1182,(R Z5141 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6368,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4366,Z7654,(R (R Z386 u80 80) u104 104)⟩,⟨Z1564,Z5262,Z1564,Z1564⟩,⟨Z2295,(R Z5748 u117 117),Z2295,Z2295⟩,⟨Z3321,Z6586,Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4654,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1749,(R (R Z5368 u26 26) u90 90),Z1749,Z1749⟩,⟨Z2463,Z6000,Z2463,Z2463⟩,⟨Z3545,(R (R Z6783 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z966 u84 84),Z4883,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z5486,Z1893,Z1893⟩,⟨Z2738,(R (R Z6194 u28 28) u75 75),Z2738,Z2738⟩,⟨Z3757,Z6871,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37570 ok37570)
