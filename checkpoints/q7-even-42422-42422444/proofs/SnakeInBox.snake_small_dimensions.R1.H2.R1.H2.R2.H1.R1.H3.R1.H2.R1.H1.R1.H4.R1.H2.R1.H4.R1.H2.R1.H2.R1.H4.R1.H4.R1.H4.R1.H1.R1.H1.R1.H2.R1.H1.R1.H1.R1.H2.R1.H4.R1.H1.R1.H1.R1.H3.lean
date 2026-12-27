import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085096) (lf 90117) (lf 90117)) (node (lf 14161584323) (lf 9150666030031676768320) (lf 14161584323) (lf 14161584323)) (node (lf 15504023753) (lf 7231790284410349322248) (lf 15504023753) (lf 15504023753)) (lf 3391851)) (node (node (lf 9961593105863934033926) (lf 7379517379178834346028) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 44535388921925) (lf 1117004865827848268) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091)) (lf 774704900767711256)) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 117112149942421) (lf 8855473106447699329120) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 107756837699606) (lf 17248821441) (lf 17248821441)) (lf 1035944469373550616)) (node (node (lf 91882494649641645491191824) (lf 12885426234) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 138001863180314) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 107764488323140) (lf 3277119) (lf 3277119)) (lf 100066027552796))) (node (node (node (lf 1409359877) (lf 475176) (lf 1409359877) (lf 1409359877)) (node (lf 117111747289283) (lf 8412679177889687191624) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 7969741112153366380552) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619)) (node (node (lf 46730922074117) (lf 7527136367765052981292) (lf 46730922074117) (lf 46730922074117)) (node (lf 1062962225558880396) (lf 8486511196778003169364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958549) (lf 765688906628022284) (lf 958549) (lf 958549)) (lf 900814488306286616)) (node (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 103367511432038939215151126) (lf 15435907174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 12348801050) (lf 3326217) (lf 3326217)) (lf 737304)) (node (node (lf 1515669) (lf 14227767354) (lf 1515669) (lf 1515669)) (node (lf 15101305037) (lf 1130514568553513002) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 118753161953342) (lf 3260743) (lf 3260743)) (lf 8855301932278463594524))) (node (node (node (lf 188423) (lf 112156226453544) (lf 188423) (lf 188423)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 74771488817160) (lf 15906676941) (lf 15906676941)) (lf 3539325)) (node (node (lf 13745439023113) (lf 109962706092076) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535388905489) (lf 136353669906516) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693419988264583256) (lf 792714901499068436) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12214255640)) (node (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 137997836599304) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 7969876236634862157862) (lf 3277079) (lf 3277079)) (lf 16107044888)) (node (node (lf 12953526455) (lf 16107044922) (lf 12953526455) (lf 12953526455)) (node (lf 17248821465) (lf 138003206307928) (lf 17248821465) (lf 17248821465)) (lf 3359063) (lf 954848890023739420))) (node (node (node (lf 352267) (lf 737320) (lf 352267) (lf 352267)) (node (lf 12101460469257547055112) (lf 1026932871938129996) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1657386792662171728) (lf 74773099577352) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 13422362635)) (node (node (lf 10478164998020038557708) (lf 8265105209906579554348) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14430134467) (lf 136353804124246) (lf 14430134467) (lf 14430134467)) (node (lf 893021) (lf 81369229738004) (lf 893021) (lf 893021)) (lf 1035937872303685656)) (node (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 123709622509781) (lf 138000118136854) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522857) (lf 882802288686039088) (lf 3522857) (lf 3522857)) (lf 7822194192156302082076)) (node (node (lf 34638576148527) (lf 116561118134336) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603345246266892356) (lf 138004682096720) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3440993) (lf 8486529180390187106332)))) (node (node (node (node (lf 155659) (lf 954863182198259752) (lf 155659) (lf 155659)) (node (lf 1017928978064244931) (lf 918844281186779208) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16712081637) (lf 792708304429301768) (lf 16712081637) (lf 16712081637)) (lf 3162479)) (node (node (lf 3288473609) (lf 8855256905078282829868) (lf 3288473609) (lf 3288473609)) (node (lf 44535388872717) (lf 136353133035596) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 882782497342144524) (lf 2023651) (lf 2023651)) (lf 918820090991050776)) (node (node (lf 15369347235) (lf 1080958476085968940) (lf 15369347235) (lf 15369347235)) (node (lf 121510330671253) (lf 15033253984) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 5369282582) (lf 3195139) (lf 3195139)) (lf 14227767320)) (node (node (lf 16107577516) (lf 1035937872303685690) (lf 16107577516) (lf 16107577516)) (node (lf 1810525) (lf 7852507162) (lf 1810525) (lf 1810525)) (node (lf 3408193) (lf 111063023091786) (lf 3408193) (lf 3408193)) (lf 85767947239452))) (node (node (node (lf 4630683653) (lf 1008911876090232872) (lf 4630683653) (lf 4630683653)) (node (lf 125907840344261) (lf 1035937872303833160) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742821) (lf 7231916385199915925512) (lf 7315742821) (lf 7315742821)) (lf 3449251)) (node (node (lf 117108525670547) (lf 8265006130714777223212) (lf 117108525670547) (lf 117108525670547)) (node (lf 5436465227) (lf 123159530176596) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 765688907835981836) (lf 8121147447) (lf 8121147447)) (lf 94564040146968)) (node (node (lf 15436529831) (lf 9150485880549023481910) (lf 15436529831) (lf 15436529831)) (node (lf 135254427492562) (lf 16643981418) (lf 135254427492562) (lf 135254427492562)) (node (lf 3162383) (lf 972888576092618778) (lf 3162383) (lf 3162383)) (lf 1080987063388209176)) (node (node (lf 34638307581975) (lf 14362001466) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 101166881873968) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 972885277557702724) (lf 3195211) (lf 3195211)) (lf 7822320292945868685340))) (node (node (node (lf 22541666164741) (lf 1117004865827602472) (lf 22541666164741) (lf 22541666164741)) (node (lf 98531217821735768159698950) (lf 954875277229064268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1071931485487349768) (lf 1957999) (lf 1957999)) (lf 327691)) (node (node (lf 1261056275853262868) (lf 8486421102795223040044) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101553310987325458780586000) (lf 1117010363385856086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130777) (lf 909808493555564564) (lf 16712130777) (lf 16712130777)) (lf 125351036928024)) (node (node (lf 90673421238059478307651596) (lf 8412679167994082541622) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526963769429) (lf 137997836746760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522841) (lf 101166478917674) (lf 3522841) (lf 3522841)) (lf 85765799608348)) (node (node (lf 136352328261814) (lf 900825484630753344) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 16844898366) (lf 7181475939) (lf 7181475939)) (lf 3227993) (lf 8412679153700431380508))) (node (node (node (lf 80999653353768227677749252) (lf 125351439925288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 119310502109321) (lf 8412724216084984234060) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194349) (lf 666609712141336588) (lf 16175194349) (lf 16175194349)) (lf 14227767307)) (node (node (lf 120956816359564) (lf 117659287601196) (lf 120956816359564) (lf 120956816359564)) (node (lf 51132995625029) (lf 125351439925338) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 93461307146262) (lf 2105595) (lf 2105595)) (lf 954875276826345496)) (node (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930391) (lf 16844832790) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457325) (lf 972874282441506864) (lf 3457325) (lf 3457325)) (lf 774704904928591900)) (node (node (lf 1441187619047702576) (lf 8486466149786613104704) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 6272523563778688778248) (lf 15906676933) (lf 15906676933)) (lf 3539297) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 12214255656) (lf 1204357) (lf 1204357)) (node (lf 55530505183301) (lf 7896161336625625464904) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117024664420122824) (lf 74771488489480) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3375473)) (node (node (lf 1812111379) (lf 954857684640153644) (lf 1812111379) (lf 1812111379)) (node (lf 100344827939109294114947084) (lf 963886875604074580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056403) (lf 765688905285713932) (lf 2056403) (lf 2056403)) (lf 1080949679992307736)) (node (node (lf 1876101) (lf 136350985551916) (lf 1876101) (lf 1876101)) (node (lf 990909030104334484) (lf 126459138850916) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 101166210138138) (lf 3514795) (lf 3514795)) (lf 1035945568885194776)) (node (node (lf 3959873587) (lf 1026932871938015290) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 1130500274633703462) (lf 6241869853) (lf 6241869853)) (node (lf 3522881) (lf 12348801104) (lf 3522881) (lf 3522881)) (lf 10469457948))) (node (node (node (lf 13221568645) (lf 12885426216) (lf 13221568645) (lf 13221568645)) (node (lf 125908377247941) (lf 123158724870216) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584194637) (lf 101164197068808) (lf 7584194637) (lf 7584194637)) (lf 3187075)) (node (node (lf 14295474325) (lf 8855301941074556616748) (lf 14295474325) (lf 14295474325)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 882806691430170636) (lf 16712130791) (lf 16712130791)) (lf 1080958476085461016)) (node (node (lf 162730942472200) (lf 8412634131997808754742) (lf 162730942472200) (lf 162730942472200)) (node (lf 1777753) (lf 1130484879457419272) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 882806693175001126) (lf 3293455) (lf 3293455)) (lf 125351439925272)) (node (node (lf 11437512780695877238806) (lf 123152416636986) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576312102422495310) (lf 1130514568956166192) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178833) (lf 118753162035270) (lf 3178833) (lf 3178833)) (lf 8412634117704157593628))) (node (node (node (lf 79791760533807327459983364) (lf 1026937269984591912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 40136939708425) (lf 954875278302806092) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666798638) (lf 7969876220142187741192) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 11543085067)) (node (node (lf 50031738724379) (lf 112161729380396) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 7969786154746709934100) (lf 141303956054201) (lf 141303956054201)) (lf 105559156588568)) (node (node (lf 97318390292621) (lf 12214550582) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865689) (lf 137998104707084) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391773) (lf 101166881423408) (lf 3391773) (lf 3391773)) (lf 85767947091996)) (node (node (lf 4362575931) (lf 109964048269376) (lf 4362575931) (lf 4362575931)) (node (lf 15369789635) (lf 138004682096702) (lf 15369789635) (lf 15369789635)) (lf 3440987) (lf 1026906483659063324))) (node (node (node (lf 112711552835717) (lf 15435874344) (lf 112711552835717) (lf 112711552835717)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 17248952497) (lf 6493920523659648335884) (lf 17248952497) (lf 17248952497)) (lf 737291)) (node (node (lf 15101075613) (lf 1008900881645305900) (lf 15101075613) (lf 15101075613)) (node (lf 102762974726248130400632900) (lf 136347495776346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105565) (lf 101166881308694) (lf 2105565) (lf 2105565)) (lf 1026932871938015256)) (node (node (lf 7449600047) (lf 131953610063926) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 16844980246) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 12348686398) (lf 3244337) (lf 3244337)) (lf 819740897981153308)) (node (node (lf 17248559289) (lf 12885639232) (lf 17248559289) (lf 17248559289)) (node (lf 13208400238163494748198) (lf 7453115184498247565320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 126450682773544) (lf 1597587) (lf 1597587)) (node (lf 97926090784102505085681668) (lf 954873079279550536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549855944) (lf 74770951651336) (lf 136355549855944) (lf 136355549855944)) (lf 3482023)) (node (node (lf 115460667506835) (lf 1080958476085575724) (lf 115460667506835) (lf 115460667506835)) (node (lf 130305886871693) (lf 1026937269984641108) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 909804095509053452) (lf 1728691) (lf 1728691)) (lf 109955994943512)) (node (node (lf 88858040197222780681601030) (lf 7379562420672666271798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232775720983) (lf 9150666049822886068324) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 972870983906312218) (lf 3211529) (lf 3211529)) (lf 123151745499160)) (node (node (lf 12282388643) (lf 1008922871206674490) (lf 12282388643) (lf 12282388643)) (node (lf 6241820749) (lf 1130500274902138922) (lf 6241820749) (lf 6241820749)) (node (lf 3227973) (lf 107756837699646) (lf 3227973) (lf 3227973)) (lf 864776896402423836))) (node (node (node (lf 1220741) (lf 109957203165224) (lf 1220741) (lf 1220741)) (node (lf 8412634141899923931268) (lf 125357748158536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315497005) (lf 101164197216264) (lf 7315497005) (lf 7315497005)) (lf 3416479)) (node (node (lf 47832447000599) (lf 7822320301741961707564) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449862223) (lf 1080980466318524500) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 101164465766412) (lf 16577781943) (lf 16577781943)) (lf 918834384642424856)) (node (node (lf 11544125602) (lf 8412670160794827784246) (lf 11544125602) (lf 11544125602)) (node (lf 48934106603545) (lf 1130496974085505032) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227925) (lf 972878685722574886) (lf 3227925) (lf 3227925)) (lf 15435874328)) (node (node (lf 135252279746738) (lf 15301640250) (lf 135252279746738) (lf 135252279746738)) (node (lf 1585320401457348696) (lf 12348989502) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424597) (lf 130849266450502) (lf 3424597) (lf 3424597)) (lf 112160655638556))) (node (node (node (lf 13422895236) (lf 117654858416168) (lf 13422895236) (lf 13422895236)) (node (lf 48933703852101) (lf 8412679180088710447180) (lf 48933703852101) (lf 48933703852101)) (node (lf 16108085478) (lf 972852292208869384) (lf 16108085478) (lf 16108085478)) (lf 12885426187)) (node (node (lf 15944730714125) (lf 954857686116761644) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 972858889278570516) (lf 1007707) (lf 1007707)) (lf 954873077803057176)) (node (node (lf 11879686285) (lf 8855446061760190873654) (lf 11879686285) (lf 11879686285)) (node (lf 66526426767385) (lf 137998641578004) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 972878686393663536) (lf 3227943) (lf 3227943)) (lf 774704901707366428)) (node (node (lf 4362575901) (lf 112163071557696) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (lf 3277151) (lf 8412724189696705167388))) (node (node (node (lf 112161729912964) (lf 16107044904) (lf 112161729912964) (lf 112161729912964)) (node (lf 1671371) (lf 125358016593996) (lf 1671371) (lf 1671371)) (node (lf 974931) (lf 666609715362562060) (lf 974931) (lf 974931)) (lf 15435874315)) (node (node (lf 1368227) (lf 8486529189186280128556) (lf 1368227) (lf 1368227)) (node (lf 119311307530437) (lf 1026943867457142880) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018081) (lf 118759604551702) (lf 17249018081) (lf 17249018081)) (lf 963886874261880856)) (node (node (lf 62126769446957) (lf 1035933474257109050) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117015867454570708) (lf 138000118136858) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522871) (lf 107764488126532) (lf 3522871) (lf 3522871)) (lf 7896026204447548293148)) (node (node (lf 4765294659) (lf 1026926275271098432) (lf 4765294659) (lf 4765294659)) (node (lf 16040911015) (lf 6124985639985762959368) (lf 16040911015) (lf 16040911015)) (lf 3408231) (lf 963864884028997672))))) (node (node (node (node (node (lf 155653) (lf 100059450884136) (lf 155653) (lf 155653)) (node (lf 15235326147) (lf 131954281152576) (lf 15235326147) (lf 15235326147)) (node (lf 16712081639) (lf 666607516339306504) (lf 16712081639) (lf 16712081639)) (lf 3441003)) (node (node (lf 1140957193) (lf 8412535047308448284716) (lf 1140957193) (lf 1140957193)) (node (lf 44535388921869) (lf 13691076684) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 76967558955020) (lf 679987) (lf 679987)) (lf 819740897712504856)) (node (node (lf 12013854883) (lf 1035922479409578028) (lf 12013854883) (lf 12013854883)) (node (lf 121510599237829) (lf 9150621011627589025888) (lf 121510599237829) (lf 121510599237829)) (node (lf 1157561459784024256) (lf 909834881834975254) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 116555346771992)) (node (node (lf 91882494649641645491159056) (lf 954873077803057210) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 104576584825608357357961290) (lf 16844898330) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309887) (lf 12348686406) (lf 3309887) (lf 3309887)) (lf 864776894657544220))) (node (node (node (lf 4630585349) (lf 900825483422728232) (lf 4630585349) (lf 4630585349)) (node (lf 125907840311491) (lf 963880278534307912) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288167125515646877738) (lf 8781415865796572561416) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375481)) (node (node (lf 10182728842672787832836) (lf 7822284272944942678060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1062970472097464460) (lf 1008922871877861460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 7231889365801174908940) (lf 2023543) (lf 2023543)) (lf 918828887084204056)) (node (node (lf 12215181474) (lf 7896107283534492270646) (lf 12215181474) (lf 12215181474)) (node (lf 103367511405016791359471638) (lf 131956831289446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 111055640969242) (lf 3178765) (lf 3178765)) (lf 1026943867054456856)) (node (node (lf 12349489300) (lf 1008923970718318650) (lf 12349489300) (lf 12349489300)) (node (lf 15101304989) (lf 138000118448170) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 118753162035262) (lf 3342663) (lf 3342663)) (lf 9150449837458353291292))) (node (node (node (lf 319495) (lf 1008918473160097832) (lf 319495) (lf 319495)) (node (lf 98530627489893313900199942) (lf 131954818023496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 74772159905800) (lf 15906676909) (lf 15906676909)) (lf 3383707)) (node (node (lf 48929945346069) (lf 918828888023990316) (lf 48929945346069) (lf 48929945346069)) (node (lf 62128917192781) (lf 1008923970718351446) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161204) (lf 101165002047508) (lf 206716307161204) (lf 206716307161204)) (lf 109955995090968)) (node (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106505241) (lf 1130511267736879112) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 972868784883367974) (lf 3293463) (lf 3293463)) (lf 16643981336)) (node (node (lf 16711622839) (lf 16643981370) (lf 16711622839) (lf 16711622839)) (node (lf 140752589652184) (lf 12348989534) (lf 140752589652184) (lf 140752589652184)) (lf 3424599) (lf 9150539909450900865052))) (node (node (node (lf 614411) (lf 123152416636968) (lf 614411) (lf 614411)) (node (lf 12101460473106039095304) (lf 112157300310092) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1657386792662171696) (lf 1071931485487497224) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 112157300195335)) (node (node (lf 10537312397) (lf 8412679162496524402732) (lf 10537312397) (lf 10537312397)) (node (lf 14430134419) (lf 1026943867054456922) (lf 14430134419) (lf 14430134419)) (node (lf 892989) (lf 972858889278636052) (lf 892989) (lf 892989)) (lf 1080973869248479256)) (node (node (lf 4228259887) (lf 8855464076158700388406) (lf 4228259887) (lf 4228259887)) (node (lf 119311441764553) (lf 138000520839190) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195179) (lf 882802289357127728) (lf 3195179) (lf 3195179)) (lf 774704903854850076)) (node (node (lf 1432179870104207406) (lf 963875879414054976) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1876195) (lf 138004682096734) (lf 1876195) (lf 1876195)) (lf 3473761) (lf 1026906484061798428)))) (node (node (node (node (lf 286739) (lf 1008906378532012072) (lf 286739) (lf 286739)) (node (lf 1613893) (lf 8486421118188385828936) (lf 1613893) (lf 1613893)) (node (lf 16175112393) (lf 101164196741128) (lf 16175112393) (lf 16175112393)) (lf 3285391)) (node (node (lf 5435957257) (lf 9150404810258172526636) (lf 5435957257) (lf 5435957257)) (node (lf 59928820162573) (lf 963886874530332756) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023635) (lf 909804095509020684) (lf 2023635) (lf 2023635)) (lf 963856087935844376)) (node (node (lf 1876131) (lf 11543593004) (lf 1876131) (lf 1876131)) (node (lf 990910679573217476) (lf 131956428636256) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3350935) (lf 111056043720726) (lf 3350935) (lf 3350935)) (lf 117653784674328)) (node (node (lf 16107700401) (lf 1117002666804314170) (lf 16107700401) (lf 16107700401)) (node (lf 6510321755) (lf 16845094938) (lf 6510321755) (lf 6510321755)) (node (lf 3440961) (lf 972888582535184458) (lf 3440961) (lf 3440961)) (lf 1026906483658801180))) (node (node (node (lf 9463472261) (lf 1035933474257109032) (lf 9463472261) (lf 9463472261)) (node (lf 112713432342661) (lf 1117002666804461640) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742797) (lf 792708305905909768) (lf 7315742797) (lf 7315742797)) (lf 3473785)) (node (node (lf 14295408787) (lf 8412580083304722071596) (lf 14295408787) (lf 14295408787)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679)) (lf 1008900880973791256)) (node (node (lf 26940786663433) (lf 109963377180726) (lf 26940786663433) (lf 26940786663433)) (node (lf 135254427492562) (lf 136355548954736) (lf 135254427492562) (lf 135254427492562)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535)) (lf 1117015860944044056)) (node (node (lf 11437260579116744491030) (lf 125351037190202) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008927826794610844) (lf 101166881923120) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440973) (lf 107758448328772) (lf 3440973) (lf 3440973)) (lf 900805693421453340))) (node (node (node (lf 22541666230281) (lf 13690830888) (lf 22541666230281) (lf 22541666230281)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 882780298453483528) (lf 62129856929895) (lf 62129856929895)) (lf 864785690750451719)) (node (node (lf 10330573011789929414664) (lf 918828889097732140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101553901283135817486237712) (lf 14362034262) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130745) (lf 828753600833699860) (lf 16712130745) (lf 16712130745)) (lf 475160)) (node (node (lf 11068532865973856059404) (lf 8855401025763917086774) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332287332377) (lf 1130522262853320712) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162395) (lf 972878685991010346) (lf 3162395) (lf 3162395)) (lf 864776894657396764)) (node (node (lf 34638576050203) (lf 8265042170506912530496) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 138002265882686) (lf 7181492323) (lf 7181492323)) (lf 3277145) (lf 9150548916650155622428))) (node (node (node (lf 81000833945388945089052676) (lf 1080989262411497512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13490495625) (lf 1008918473831350348) (lf 13490495625) (lf 13490495625)) (node (lf 17248952559) (lf 666609712409772044) (lf 17248952559) (lf 17248952559)) (lf 117654858416139)) (node (node (lf 1581213) (lf 94565114265644) (lf 1581213) (lf 1581213)) (node (lf 46734814781461) (lf 15301640282) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 6308446230) (lf 2056429) (lf 2056429)) (lf 963882476215304216)) (node (node (lf 7449468971) (lf 1080963973644107830) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043081) (lf 138001863180310) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522861) (lf 972874282844225584) (lf 3522861) (lf 3522861)) (lf 8855211860285916020764)) (node (node (lf 175926223028284) (lf 8855401031261475225664) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 828739306377019400) (lf 1892455) (lf 1892455)) (lf 3375461) (lf 10469851164)))) (node (node (node (node (lf 1335429) (lf 105557411708968) (lf 1335429) (lf 1335429)) (node (lf 42336097181701) (lf 954873078205808712) (lf 42336097181701) (lf 42336097181701)) (node (lf 136355549855972) (lf 74772159578120) (lf 136355549855972) (lf 136355549855972)) (lf 3408241)) (node (node (lf 1812127763) (lf 1026915279751823404) (lf 1812127763) (lf 1812127763)) (node (lf 100344827939107644646129676) (lf 9150548947436481200212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056371) (lf 792710503452590092) (lf 2056371) (lf 2056371)) (lf 10469212184)) (node (node (lf 125355869618308) (lf 864791188308705334) (lf 125355869618308) (lf 125355869618308)) (node (lf 990910679573102740) (lf 1080989262411546724) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3547567) (lf 101166478606362) (lf 3547567) (lf 3547567)) (lf 117654858416152)) (node (node (lf 1499315) (lf 112157300195386) (lf 1499315) (lf 1499315)) (node (lf 6510321749) (lf 138001058676774) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 118759604600920) (lf 3547567) (lf 3547567)) (lf 7379562406379015110684))) (node (node (node (lf 10000375941) (lf 918844280247222312) (lf 10000375941) (lf 10000375941)) (node (lf 117111747289221) (lf 1026930673317609544) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584194605) (lf 882806691161735176) (lf 7584194605) (lf 7584194605)) (lf 3219847)) (node (node (lf 14295408773) (lf 9150449846254446313516) (lf 14295408773) (lf 14295408773)) (node (lf 7449731147) (lf 1035944469642133588) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 909828289194442764) (lf 16712130775) (lf 16712130775)) (lf 1116987273641295896)) (node (node (lf 58827831877675) (lf 9150503894947532996662) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348821) (lf 137997836271624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 101166210400294) (lf 3326223) (lf 3326223)) (lf 1080989262411497496)) (node (node (lf 11437512784544503480342) (lf 1080987063388209210) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 138000521216048) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 6308888646) (lf 3244369) (lf 3244369)) (lf 8486421093999130017820))) (node (node (node (lf 79791760605864921497911300) (lf 116555346772008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 48933703852103) (lf 9150539935839179931724) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503521126143398363182) (lf 882780300064096264) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 864791188308672523)) (node (node (lf 10404224881745549475850) (lf 954857685043019820) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 101165002375188) (lf 16711884985) (lf 16711884985)) (lf 1080969471201902616)) (node (node (lf 11611234445) (lf 8412724203990356328502) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769417) (lf 137998105034764) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 882806693846089776) (lf 3440925) (lf 3440925)) (lf 1008892084880736284)) (node (node (lf 4094124077) (lf 8265060184905422045248) (lf 4094124077) (lf 4094124077)) (node (lf 15504007363) (lf 138002265882694) (lf 15504007363) (lf 15504007363)) (lf 3473755) (lf 85769021243420))) (node (node (node (lf 112711552966797) (lf 131948912394280) (lf 112711552966797) (lf 112711552966797)) (node (lf 58829979623499) (lf 1026932872340865100) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837104) (lf 828743704692031500) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 15033171975)) (node (node (lf 15033958556) (lf 8855446056262632734764) (lf 15033958556) (lf 15033958556)) (node (lf 102762974726248130400632852) (lf 868442) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941725) (lf 972874282441244694) (lf 1941725) (lf 1941725)) (lf 112157300195352)) (node (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 16845094934) (lf 136904298930377) (lf 136904298930377)) (node (lf 3359031) (lf 118759604551742) (lf 3359031) (lf 3359031)) (lf 7379517370382741323804)) (node (node (lf 17248559281) (lf 8412724209487914467392) (lf 17248559281) (lf 17248559281)) (node (lf 16040911075) (lf 630578719991365640) (lf 16040911075) (lf 16040911075)) (lf 3506533) (lf 819749693805658152)))) (node (node (node (node (lf 1597603) (lf 7114014760) (lf 1597603) (lf 1597603)) (node (lf 97926681079912863791333380) (lf 9150539933640156676168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355549839560) (lf 909801896485797896) (lf 136355549839560) (lf 136355549839560)) (lf 3359091)) (node (node (lf 1220629) (lf 1116987273641410604) (lf 1220629) (lf 1220629)) (node (lf 130305886822541) (lf 116555346821204) (lf 130305886822541) (lf 130305886822541)) (node (lf 1126035161941164210) (lf 972854491231764492) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 131948911853592)) (node (node (lf 88859811084653856798556166) (lf 7896071254737473241142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106488855) (lf 131956697071716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 93464796938266) (lf 3227913) (lf 3227913)) (lf 125351037190168)) (node (node (lf 12282388627) (lf 1026937269984591930) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 138001058709546) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 107757508788286) (lf 3162439) (lf 3162439)) (lf 8265006121918684200988))) (node (node (node (lf 13221666949) (lf 1026930672914726952) (lf 13221666949) (lf 13221666949)) (node (lf 8412670170696942895236) (lf 126457259802696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177957) (lf 972878683709308936) (lf 16175177957) (lf 16175177957)) (lf 3441021)) (node (node (lf 10256632912558071889926) (lf 8412616112101741101100) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 62127843434569) (lf 14227947604) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 972854491232059404) (lf 16577650871) (lf 16577650871)) (lf 1026920777309929496)) (node (node (lf 1409195) (lf 8486457137089800208438) (lf 1409195) (lf 1409195)) (node (lf 53332287348809) (lf 1130500272620437512) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 101166210596902) (lf 3162391) (lf 3162391)) (lf 131948912394264)) (node (node (lf 1107986675685277862) (lf 15435874362) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585320401457315920) (lf 16845832254) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473749) (lf 954848888949997596))) (node (node (node (lf 13422895236) (lf 1117010363385823272) (lf 13422895236) (lf 13422895236)) (node (lf 44535120437257) (lf 9150548943038434689100) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958118) (lf 74773099495432) (lf 1958118) (lf 1958118)) (lf 918844280247222283)) (node (node (lf 33537051025421) (lf 8855392013067104190508) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430150867) (lf 14362165334) (lf 14430150867) (lf 14430150867)) (node (lf 1007675) (lf 882786895523250196) (lf 1007675) (lf 1007675)) (lf 963880277192015896)) (node (node (lf 15906250925) (lf 9150593966940080570422) (lf 15906250925) (lf 15906250925)) (node (lf 103971162662587912732344344) (lf 137998641610772) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3309863) (lf 1071957878195994672) (lf 3309863) (lf 3309863)) (lf 7084324429206577840156)) (node (node (lf 4094009373) (lf 8412670166292385923136) (lf 4094009373) (lf 4094009373)) (node (lf 13134604257418382426180) (lf 138002266046538) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3318163) (lf 1008892085552283676))) (node (node (node (lf 918828892453707908) (lf 16643981352) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 13691871426) (lf 8855473095452583051340) (lf 13691871426) (lf 13691871426)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899)) (lf 868363)) (node (node (lf 1400995) (lf 1026915280154820652) (lf 1400995) (lf 1400995)) (node (lf 119311307530389) (lf 8855464099248444571744) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018049) (lf 12348801046) (lf 17249018049) (lf 17249018049)) (lf 116554273030168)) (node (node (lf 35737416572945) (lf 105560230330426) (lf 35737416572945) (lf 35737416572945)) (node (lf 1117012018962530504) (lf 138000520839194) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3359035) (lf 909834889216999492) (lf 3359035) (lf 3359035)) (lf 819740900128636956)) (node (node (lf 6644342851) (lf 125357211287616) (lf 6644342851) (lf 6644342851)) (node (lf 1108016365720846502) (lf 6493920521460625080328) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424615) (lf 1035922479140667432))))) (node (node (node (node (node (lf 286725) (lf 900819985864507432) (lf 286725) (lf 286725)) (node (lf 14161633475) (lf 136352327729216) (lf 14161633475) (lf 14161633475)) (node (lf 16175128777) (lf 666607517010395144) (lf 16175128777) (lf 16175128777)) (lf 3457387)) (node (node (lf 3288473613) (lf 8486322023603420708908) (lf 3288473613) (lf 3288473613)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 765688905285681164) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 864776894657298456)) (node (node (lf 15235080355) (lf 8855473077860397006892) (lf 15235080355) (lf 15235080355)) (node (lf 121510599237781) (lf 126458870415456) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 107757508788246) (lf 3162371) (lf 3162371)) (lf 1080980466318344216)) (node (node (lf 132504104607917) (lf 963880277192015930) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584825608357357961242) (lf 138002265882650) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 118759604551750) (lf 3350935) (lf 3350935)) (lf 900805692213379100))) (node (node (node (lf 1409392645) (lf 954868679756480552) (lf 1409392645) (lf 1409392645)) (node (lf 125908377182403) (lf 9150548940839411433544) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941613) (lf 828759097586614280) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 83418980732527781374738436) (lf 7896071249239915102252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 765688907164893196) (lf 8121147495) (lf 8121147495)) (lf 954857684640038936)) (node (node (lf 15436406946) (lf 900819987072614454) (lf 15436406946) (lf 15436406946)) (node (lf 135254427492562) (lf 136354877866086) (lf 135254427492562) (lf 135254427492562)) (node (lf 3195149) (lf 909834881834975258) (lf 3195149) (lf 3195149)) (lf 1035951066443415576)) (node (node (lf 1499191) (lf 1026938369496236090) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 138000118562858) (lf 14832804045) (lf 14832804045)) (node (lf 3424585) (lf 1071975465952673854) (lf 3424585) (lf 3424585)) (lf 105563585773596))) (node (node (node (lf 581639) (lf 1026932871938015272) (lf 581639) (lf 581639)) (node (lf 98531217785703672605851654) (lf 136352864600136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 972852292208803848) (lf 15906480301) (lf 15906480301)) (lf 10469212171)) (node (node (lf 48929945346057) (lf 8265060173910305767468) (lf 48929945346057) (lf 48929945346057)) (node (lf 62128917192777) (lf 1026938369496268886) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583256) (lf 81368021385236) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 116553870163992)) (node (node (lf 11068532865974057410602) (lf 963870381855916086) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 66526426882073) (lf 137997836664840) (lf 66526426882073) (lf 66526426882073)) (node (lf 3424537) (lf 972868785286086694) (lf 3424537) (lf 3424537)) (lf 774704900767809564)) (node (node (lf 136902151184567) (lf 7822320312737077985344) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 138004682702958) (lf 1859683) (lf 1859683)) (lf 3490135) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 1117015860944044072) (lf 1155085) (lf 1155085)) (node (lf 12101460473106039078920) (lf 1117004865827717196) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1657386792661942320) (lf 972852292611670024) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 112157300195339)) (node (node (lf 14832345237) (lf 963864885371519020) (lf 14832345237) (lf 14832345237)) (node (lf 963886882651390098) (lf 1117015860944044122) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 761917) (lf 909808493958610964) (lf 761917) (lf 761917)) (lf 1117002666804314136)) (node (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 136903762043093) (lf 12348989462) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 7969876242132420296752) (lf 3244331) (lf 3244331)) (lf 8264916049926136627228)) (node (node (lf 1432179320012849198) (lf 8265105220901695832128) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1941733) (lf 5460866824533992112136) (lf 1941733) (lf 1941733)) (lf 3490145) (lf 125354795368476)))) (node (node (node (node (lf 548883) (lf 1026920777309929512) (lf 548883) (lf 548883)) (node (lf 42336097181763) (lf 918844282260521032) (lf 42336097181763) (lf 42336097181763)) (node (lf 16711983305) (lf 74770951618568) (lf 16711983305) (lf 16711983305)) (lf 3309935)) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (node (lf 59928551661581) (lf 8265105231896812109908) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023603) (lf 76971182833676) (lf 2023603) (lf 2023603)) (lf 85767946993688)) (node (node (lf 1417349) (lf 9150666019036560490540) (lf 1417349) (lf 1417349)) (node (lf 990910679573217428) (lf 136354475212896) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3449251) (lf 118753162035222) (lf 3449251) (lf 3449251)) (lf 1008923970718318616)) (node (node (lf 131954281685164) (lf 13422362682) (lf 131954281685164) (lf 131954281685164)) (node (lf 6241869909) (lf 138004682096666) (lf 6241869909) (lf 6241869909)) (node (lf 3473729) (lf 111063023206474) (lf 3473729) (lf 3473729)) (lf 85769020981276))) (node (node (node (lf 10000343173) (lf 1080969471201902632) (lf 10000343173) (lf 10000343173)) (node (lf 125908377215173) (lf 13422510152) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742765) (lf 792708306576998408) (lf 7315742765) (lf 7315742765)) (lf 3506553)) (node (node (lf 10537312389) (lf 8486367059599694495788) (lf 10537312389) (lf 10537312389)) (node (lf 6376005711) (lf 1026937270387376212) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 792710505600253964) (lf 7986798647) (lf 7986798647)) (lf 1026915279751708696)) (node (node (lf 162730942472230) (lf 7822338321638029361206) (lf 162730942472230) (lf 162730942472230)) (node (lf 16510550231) (lf 16845283354) (lf 16510550231) (lf 16510550231)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303)) (lf 15033171992)) (node (node (lf 11437512784544503578662) (lf 737338) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 96764875489328) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457357) (lf 972885277557784644) (lf 3457357) (lf 3457357)) (lf 9150485866255372320796))) (node (node (node (lf 40134926082057) (lf 963886874261880872) (lf 40134926082057) (lf 40134926082057)) (node (lf 44535120453701) (lf 8412670172889455689804) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 7453367386077380771848) (lf 62129856929871) (lf 62129856929871)) (lf 864785690750451723)) (node (node (lf 1261056275853262856) (lf 8855355984270085161004) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101553901350691461298487312) (lf 8412724221582542372950) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018073) (lf 7969741118750436147220) (lf 17249018073) (lf 17249018073)) (lf 900825483422728216)) (node (node (lf 11068532865974057410572) (lf 117659958689846) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 66526426865737) (lf 137997836861448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 101166479032362) (lf 3195163) (lf 3195163)) (lf 900805692213231644)) (node (node (lf 94905178124558541550665770) (lf 8412616123096857378880) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7181459491) (lf 16844980286) (lf 7181459491) (lf 7181459491)) (lf 3359067) (lf 117658213859356))) (node (node (node (lf 81000834017446539126980612) (lf 15301640232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14564270217) (lf 9150593979034708475980) (lf 14564270217) (lf 14564270217)) (node (lf 16175194289) (lf 6124985642184786214924) (lf 16175194289) (lf 16175194289)) (lf 14362001419)) (node (node (lf 1843357) (lf 11543461932) (lf 1843357) (lf 1843357)) (node (lf 51133264076869) (lf 126450951569498) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056413) (lf 101166210138134) (lf 2056413) (lf 2056413)) (lf 112156226453528)) (node (node (lf 4228243495) (lf 12214681654) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 16844898326) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178801) (lf 107764488110142) (lf 3178801) (lf 3178801)) (lf 9150359765465805717532)) (node (node (lf 175926223011888) (lf 117660629778496) (lf 175926223011888) (lf 175926223011888)) (node (lf 61029808136231) (lf 7231754255613330292744) (lf 61029808136231) (lf 61029808136231)) (lf 3391845) (lf 9150666010240467468316)))) (node (node (node (node (lf 1597573) (lf 109955995090984) (lf 1597573) (lf 1597573)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 131956832239816) (lf 972852292208476168) (lf 131956832239816) (lf 131956832239816)) (lf 3441009)) (node (node (lf 12013707411) (lf 1035922479140782124) (lf 12013707411) (lf 12013707411)) (node (lf 130305886871749) (lf 117661971955796) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 882782497342177292) (lf 1859795) (lf 1859795)) (lf 94560953106456)) (node (node (lf 1368103) (lf 1116992771199549494) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 1117018059967381604) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 882798990016725018) (lf 3383707) (lf 3383707)) (lf 1117010363385823256)) (node (node (lf 1466531) (lf 1117004865827602490) (lf 1466531) (lf 1466531)) (node (lf 6510321741) (lf 137999849865254) (lf 6510321741) (lf 6510321741)) (node (lf 3178821) (lf 1071975470918910040) (lf 3178821) (lf 3178821)) (lf 7527136358968959959068))) (node (node (node (lf 1155205) (lf 954873077803057192) (lf 1155205) (lf 1155205)) (node (lf 8412670172896167502018) (lf 8855464086054305038408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693645) (lf 101164197134344) (lf 7315693645) (lf 7315693645)) (lf 3375485)) (node (node (lf 954848892909928580) (lf 105564659515436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6375989319) (lf 8855473099850629562452) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 101164465651724) (lf 16712130743) (lf 16712130743)) (lf 11543085080)) (node (node (lf 90067113590792198824411146) (lf 112162400469046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106603593) (lf 137997836304392) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178773) (lf 909828290939273254) (lf 3178773) (lf 3178773)) (lf 15301640216)) (node (node (lf 101167352135846) (lf 15033172026) (lf 101167352135846) (lf 101167352135846)) (node (lf 53332690018385) (lf 1071953476190060592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 130849266335814) (lf 3342673) (lf 3342673)) (lf 918820093004709916))) (node (node (node (lf 1122436) (lf 1117009263874179112) (lf 1122436) (lf 1122436)) (node (lf 44535120453641) (lf 116561923440716) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108085478) (lf 8781532959386884407304) (lf 16108085478) (lf 16108085478)) (lf 12214255627)) (node (node (lf 10404369013426299748362) (lf 8265096202707324796972) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6107603027) (lf 1026938369899003990) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315055288) (lf 101165002522644) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 12885426200)) (node (node (lf 15906218155) (lf 8486511180285328752694) (lf 15906218155) (lf 15906218155)) (node (lf 53332287234073) (lf 1130514566540247052) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 101166881488944) (lf 3490077) (lf 3490077)) (lf 10469310492)) (node (node (lf 4094124061) (lf 8412634137495366893632) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 16844980294) (lf 15504007331) (lf 15504007331)) (lf 3490139) (lf 1116978477548650524))) (node (node (node (lf 94568470126724) (lf 868392) (lf 94568470126724) (lf 94568470126724)) (node (lf 99739700883462732043010058) (lf 8855464088253328293964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 666609714825691148) (lf 1007735) (lf 1007735)) (lf 15033171979)) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 102762974726246480931749908) (lf 16107044954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754267504860) (lf 12348538902) (lf 140754267504860) (lf 140754267504860)) (lf 1080976068271767576)) (node (node (lf 35737416605737) (lf 900825483422728250) (lf 35737416605737) (lf 35737416605737)) (node (lf 9150593986187843240136) (lf 138004682096662) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3408183) (lf 12348801086) (lf 3408183) (lf 3408183)) (lf 7527091322972686172188)) (node (node (lf 140750441873584) (lf 8855446067257749012544) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007335) (lf 7969624018563054534664) (lf 15504007335) (lf 15504007335)) (lf 3539301) (lf 94561892663336)))) (node (node (node (node (lf 106663500726404) (lf 131948912001064) (lf 106663500726404) (lf 106663500726404)) (node (lf 112713432342723) (lf 116561655005256) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 46730922074131) (lf 11543199788) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062970472097464516) (lf 14227816532) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 991349) (lf 828753600296828940) (lf 991349) (lf 991349)) (lf 327704)) (node (node (lf 88859811120685952419553286) (lf 8265006136212335362102) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232641372183) (lf 136354743648356) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 111063023042586) (lf 3260681) (lf 3260681)) (lf 7114276888)) (node (node (lf 1515699) (lf 116555346772026) (lf 1515699) (lf 1515699)) (node (lf 6241755165) (lf 138000118300714) (lf 6241755165) (lf 6241755165)) (node (lf 3211591) (lf 972885277557686334) (lf 3211591) (lf 3211591)) (lf 8412580074508629049372))) (node (node (node (lf 1613957) (lf 13422362664) (lf 1613957) (lf 1613957)) (node (lf 8412670172895966150788) (lf 1080973869248757832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177933) (lf 1071957875511640072) (lf 16175177933) (lf 16175177933)) (lf 3473789)) (node (node (lf 10256777027746147745798) (lf 900814490588217388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 53331750395977) (lf 9150666041026793046100) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117028512710705334) (lf 7969903243938975268876) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1035927976698888216)) (node (node (lf 11544125602) (lf 954863183674900534) (lf 11544125602) (lf 11544125602)) (node (lf 66526963769431) (lf 101164197519368) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543)) (lf 868376)) (node (node (lf 135252279746726) (lf 131948912394298) (lf 135252279746726) (lf 135252279746726)) (node (lf 1585320401323098192) (lf 12348989510) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490133) (lf 8265096193911231774748))) (node (node (node (lf 106507) (lf 14362001448) (lf 106507) (lf 106507)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 909801896888844296) (lf 1974385) (lf 1974385)) (lf 954873077803057163)) (node (node (lf 10478164998020038606868) (lf 9150539918246993887276) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14295916739) (lf 9150666042126304673878) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 7453367392674450538516) (lf 1007725) (lf 1007725)) (lf 1008916274136809496)) (node (node (lf 15906218125) (lf 123157516910646) (lf 15906218125) (lf 15906218125)) (node (lf 103972048137830297584074776) (lf 16844537878) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3408169) (lf 972874282441359408) (lf 3408169) (lf 3408169)) (lf 7379472334386467536924)) (node (node (lf 35738356244535) (lf 954868681233039424) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603345246266892386) (lf 1130534361910591562) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3375457) (lf 9150593952646429409308))) (node (node (node (lf 139275) (lf 819749694074175532) (lf 139275) (lf 139275)) (node (lf 1663170) (lf 126457528238156) (lf 1663170) (lf 1663170)) (node (lf 1007715) (lf 666609716033650700) (lf 1007715) (lf 1007715)) (lf 16107044875)) (node (node (lf 1466531) (lf 8855464070661142249516) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 125359358771296) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248952545) (lf 5369217046) (lf 17248952545) (lf 17248952545)) (lf 1008922871206674456)) (node (node (lf 62126769446953) (lf 1080969471201902650) (lf 62126769446953) (lf 62126769446953)) (node (lf 1117015867454570696) (lf 16845832218) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3391803) (lf 107764488208452) (lf 3391803) (lf 3391803)) (lf 8264961085922410414108)) (node (node (lf 5033746499) (lf 126456722931776) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 828743704423596040) (lf 16175128805) (lf 16175128805)) (lf 3457383) (lf 94565113888808))))) (node (node (node (node (node (lf 548869) (lf 918834384642424872) (lf 548869) (lf 548869)) (node (lf 15235375299) (lf 7822338331533634011208) (lf 15235375299) (lf 15235375299)) (node (lf 16711999689) (lf 7969660047360073564168) (lf 16711999689) (lf 16711999689)) (lf 3506539)) (node (node (lf 5435957261) (lf 819749697295401004) (lf 5435957261) (lf 5435957261)) (node (lf 59928820162629) (lf 131955086458956) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056439) (lf 101164465176588) (lf 2056439) (lf 2056439)) (lf 900805692213133336)) (node (node (lf 1417379) (lf 126455380754476) (lf 1417379) (lf 1417379)) (node (lf 119311307415701) (lf 1080987063388291168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 972885277557686294) (lf 3187075) (lf 3187075)) (lf 1117009263874179096)) (node (node (lf 12886352044) (lf 1008916274136809530) (lf 12886352044) (lf 12886352044)) (node (lf 104576584816600607743361050) (lf 16844980250) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375425) (lf 12348801094) (lf 3375425) (lf 3375425)) (lf 954848888547131420))) (node (node (node (lf 4630618117) (lf 105559156588584) (lf 4630618117) (lf 4630618117)) (node (lf 117111747322053) (lf 117661166649416) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584194667) (lf 792708305369038856) (lf 7584194667) (lf 7584194667)) (lf 3424633)) (node (node (lf 10537312403) (lf 864785692495446060) (lf 10537312403) (lf 10537312403)) (node (lf 1062970472097415308) (lf 9150593983432754987092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147479) (lf 7453250294686092181516) (lf 8121147479) (lf 8121147479)) (lf 963864884028997656)) (node (node (lf 126456052375714) (lf 8265042165009354391606) (lf 126456052375714) (lf 126456052375714)) (node (lf 14497276114) (lf 16107044970) (lf 14497276114) (lf 14497276114)) (node (lf 3244301) (lf 5369282586) (lf 3244301) (lf 3244301)) (lf 123152416636952)) (node (node (lf 30239992635415) (lf 1117010363385823290) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 1130534359763107882) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 107757508804676) (lf 3490121) (lf 3490121)) (lf 7527172387765978988572))) (node (node (node (lf 1122313) (lf 112157300195368) (lf 1122313) (lf 1122313)) (node (lf 98531217821735768226848774) (lf 7896161338824648720460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080994217999302828) (lf 74773099429896) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3892641803)) (node (node (lf 48929945329673) (lf 8412634126500250615852) (lf 48929945329673) (lf 48929945329673)) (node (lf 101553901350691461298487368) (lf 117654858448982) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 206716307144792) (lf 765693303332225044) (lf 206716307144792) (lf 206716307144792)) (lf 123151745237016)) (node (node (lf 11068532859376786292748) (lf 8265105215404137693238) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53332287332425) (lf 1130514566271811592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490073) (lf 882806693443436586) (lf 3490073) (lf 3490073)) (lf 819740897712603164)) (node (node (lf 16711688377) (lf 7896107289032050409536) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 138001863180350) (lf 6913040483) (lf 6913040483)) (lf 3178841) (lf 8265105201110486532124))) (node (node (node (lf 42334217805837) (lf 15033172008) (lf 42334217805837) (lf 42334217805837)) (node (lf 14564270277) (lf 13690945612) (lf 14564270277) (lf 14564270277)) (node (lf 1657386792527724592) (lf 8781623031379431981064) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 13690830859)) (node (node (lf 14832345229) (lf 9150548925446248644652) (lf 14832345229) (lf 14832345229)) (node (lf 1744981) (lf 15033172058) (lf 1744981) (lf 1744981)) (node (lf 14020074998952721350716) (lf 972858889681436692) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 13422362648)) (node (node (lf 3154468903) (lf 8855473083357955145782) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509769) (lf 16845832214) (lf 123709622509769) (lf 123709622509769)) (node (lf 3391789) (lf 96762392526896) (lf 3391789) (lf 3391789)) (lf 8412490002516081475612)) (node (node (lf 1581121) (lf 8412679173491640680512) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 630578716367486984) (lf 1876165) (lf 1876165)) (lf 3514795) (lf 8855473069064303984668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927976698888232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 46734412161093) (lf 112163608428616) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081609) (lf 882780298318888968) (lf 16712081609) (lf 16712081609)) (lf 3342703)) (node (node (lf 1543675923) (lf 864785690750566444) (lf 1543675923) (lf 1543675923)) (node (lf 100344827939109294114947140) (lf 8412679184486756958292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056419) (lf 747674506507796492) (lf 2056419) (lf 2056419)) (lf 1035913683047514136)) (node (node (lf 1876141) (lf 131952938975276) (lf 1876141) (lf 1876141)) (node (lf 972894631594852500) (lf 8855473108646722584676) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3482023) (lf 118753564753942) (lf 3482023) (lf 3482023)) (lf 1026938369496236056)) (node (node (lf 1466419) (lf 112156226453562) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 1130496976098770982) (lf 6241869901) (lf 6241869901)) (node (lf 3506497) (lf 118759604551760) (lf 3506497) (lf 3506497)) (lf 1116978477548388380))) (node (node (node (lf 1122437) (lf 1116998268757737512) (lf 1122437) (lf 1122437)) (node (lf 117111478853765) (lf 9150593976835685220424) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584194661) (lf 7969786148149640167432) (lf 7584194661) (lf 7584194661)) (lf 3539321)) (node (node (lf 117108525670533) (lf 864785693569187884) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 7969786150348663422988) (lf 7986667575) (lf 7986667575)) (lf 94565113888792)) (node (node (lf 162730472685576) (lf 8265060179407863906358) (lf 162730472685576) (lf 162730472685576)) (node (lf 16510542034) (lf 1130480481410842632) (lf 16510542034) (lf 16510542034)) (node (lf 3260687) (lf 101166210334758) (lf 3260687) (lf 3260687)) (lf 1035953265466703896)) (node (node (lf 11437512784544503578646) (lf 1026943867054456890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938767) (lf 138000520953904) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490125) (lf 107758448410692) (lf 3490125) (lf 3490125)) (lf 109961632350236))) (node (node (node (lf 79790579942186610048679940) (lf 1008922871206674472) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 48933166964805) (lf 8486457149184428113996) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929839) (lf 882780299124572168) (lf 62129856929839) (lf 62129856929839)) (lf 94565113888779)) (node (node (lf 1261056275853246472) (lf 9150503889449974857772) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101553901350691461298454544) (lf 1008923971389489238) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17249018041) (lf 828759098391920660) (lf 17249018041) (lf 17249018041)) (lf 954868679756480536)) (node (node (lf 11879686315) (lf 1026920777310224438) (lf 11879686315) (lf 11879686315)) (node (lf 48933972287513) (lf 1130534357481406472) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 882798990822244394) (lf 3375389) (lf 3375389)) (lf 918820090991149084)) (node (node (lf 94905178124558541550665754) (lf 8855337980866691924032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504023779) (lf 16845094974) (lf 15504023779) (lf 15504023779)) (lf 3391835) (lf 1008892084881145884))) (node (node (node (lf 112710479093893) (lf 126450951569448) (lf 112710479093893) (lf 112710479093893)) (node (lf 118760746287240) (lf 123158993305676) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175177905) (lf 6272559594774731063308) (lf 16175177905) (lf 16175177905)) (lf 7114276875)) (node (node (lf 1843393) (lf 8412724198492798189612) (lf 1843393) (lf 1843393)) (node (lf 48933972254741) (lf 15435874394) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 972868784883023894) (lf 2105581) (lf 2105581)) (lf 1008918473160097816)) (node (node (lf 7449468967) (lf 9150666024534118629430) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 138002265882646) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 12348604478) (lf 3211569) (lf 3211569)) (lf 94568469331996)) (node (node (lf 12953526449) (lf 1008911876090445888) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219110) (lf 630578719320277000) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 125351036928040) (lf 1335443) (lf 1335443)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 136354878750920) (lf 765686706262458376) (lf 136354878750920) (lf 136354878750920)) (lf 3457393)) (node (node (lf 14161191059) (lf 94565114003500) (lf 14161191059) (lf 14161191059)) (node (lf 112713566560397) (lf 1008922871206723668) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 76970511777804) (lf 1859763) (lf 1859763)) (lf 105557411561496)) (node (node (lf 56628540153895) (lf 12214288438) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232775721031) (lf 15301689444) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 93463857414170) (lf 3178761) (lf 3178761)) (lf 14362001432)) (node (node (lf 1466515) (lf 13690830906) (lf 1466515) (lf 1466515)) (node (lf 6510321693) (lf 1130514568285077542) (lf 6510321693) (lf 6510321693)) (node (lf 3195205) (lf 130854232637534) (lf 3195205) (lf 3195205)) (lf 7896071240443822080028))) (node (node (node (lf 13221601413) (lf 963880277192015912) (lf 13221601413) (lf 13221601413)) (node (lf 7822338331541218279556) (lf 9150611991234194735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693613) (lf 909828288926007304) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 47830433718291) (lf 7527172396562072010796) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449731143) (lf 126458065109076) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 972878683977744396) (lf 16577781975) (lf 16577781975)) (lf 900819985864507416)) (node (node (lf 90068884478223274941366282) (lf 954863182601158710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426882133) (lf 1130494775062216712) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 101166210482214) (lf 3195157) (lf 3195157)) (lf 1080990361923141656)) (node (node (lf 1107986675685277862) (lf 125351439925306) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12986944728738600517712) (lf 1130534360165761072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391829) (lf 118753564753990) (lf 3391829) (lf 3391829)) (lf 9150503880653881835548))) (node (node (node (lf 13422895236) (lf 14227767336) (lf 13422895236) (lf 13422895236)) (node (lf 48933166964745) (lf 8265105227498765598796) (lf 48933166964745) (lf 48933166964745)) (node (lf 1966319) (lf 74772159971336) (lf 1966319) (lf 1966319)) (lf 475147)) (node (node (lf 1286173) (lf 8412670155297269645356) (lf 1286173) (lf 1286173)) (node (lf 5704933443) (lf 125358687682646) (lf 5704933443) (lf 5704933443)) (node (lf 1007723) (lf 972878684514615316) (lf 1007723) (lf 1007723)) (lf 918844280247222296)) (node (node (lf 130303739125901) (lf 1008906379203444790) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769369) (lf 137998105296908) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 101166881570864) (lf 3162407) (lf 3162407)) (lf 6715389547731715719196)) (node (node (lf 4362575917) (lf 918839884214009920) (lf 4362575917) (lf 4362575917)) (node (lf 1035953273856082082) (lf 16845094982) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162463) (lf 10469720092))) (node (node (node (lf 112160656171140) (lf 1117024657037197352) (lf 112160656171140) (lf 112160656171140)) (node (lf 13691871426) (lf 9150611993433217990732) (lf 13691871426) (lf 13691871426)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947)) (lf 15301640203)) (node (node (lf 2886000675) (lf 123156845821996) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726248130400518164) (lf 16643981402) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018097) (lf 12348686358) (lf 17249018097) (lf 17249018097)) (lf 13690830872)) (node (node (lf 62125695672361) (lf 1026926274868150330) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008925627905638600) (lf 137999849668634) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3424567) (lf 130854232637502) (lf 3424567) (lf 3424567)) (lf 7822239228152575868956)) (node (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 666607513118081032) (lf 16577847527) (lf 16577847527)) (lf 3359079) (lf 864785690750451752)))) (node (node (node (node (lf 872488965) (lf 136347495383080) (lf 872488965) (lf 872488965)) (node (lf 117111478853827) (lf 8265105225299742343240) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133265261609034) (lf 747672309095251976) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424627)) (node (node (lf 46731190542357) (lf 7379562415175108132908) (lf 46731190542357) (lf 46731190542357)) (node (lf 990904631520952460) (lf 8412724220483030745172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958565) (lf 7969741114352389636108) (lf 958565) (lf 958565)) (lf 864785690750451736)) (node (node (lf 88859811120685952352403462) (lf 8855301946572114755638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151174) (lf 1080990361923174502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 12348686362) (lf 3293449) (lf 3293449)) (lf 136347495645208)) (node (node (lf 1466517) (lf 1080980466318344250) (lf 1466517) (lf 1466517)) (node (lf 15101305045) (lf 138000118366250) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 5369282622) (lf 3227975) (lf 3227975)) (lf 864776897476165660))) (node (node (node (lf 73735) (lf 954875276826345512) (lf 73735) (lf 73735)) (node (lf 8412670172896167501956) (lf 13422641224) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177901) (lf 882780298319216648) (lf 16175177901) (lf 16175177901)) (lf 3506557)) (node (node (lf 10256777044238822162438) (lf 8855337969871575646252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 62127843418185) (lf 131955623329876) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 972854491232206860) (lf 2039929) (lf 2039929)) (lf 1080963973643681816)) (node (node (lf 1400994) (lf 8855392018564662329398) (lf 1400994) (lf 1400994)) (node (lf 53332287348761) (lf 138001058430984) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 972868784883220518) (lf 3227927) (lf 3227927)) (lf 1117024657037197336)) (node (node (lf 135252212596902) (lf 868410) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305049) (lf 12348989520) (lf 15101305049) (lf 15101305049)) (lf 3539285) (lf 8486457122796149047324))) (node (node (node (lf 221195) (lf 123151745499176) (lf 221195) (lf 221195)) (node (lf 48933703852041) (lf 1008918473160212556) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 972852292208951304) (lf 62129856716849) (lf 62129856716849)) (lf 1026930672914726923)) (node (node (lf 10478164998020038606860) (lf 116559775957036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 1007677) (lf 882786896194338836) (lf 1007677) (lf 1007677)) (lf 1026930672914726936)) (node (node (lf 1062946280693907596) (lf 8486529194683838267446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103972048137830297449857048) (lf 137999849668630) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3457321) (lf 1071953475719905328) (lf 3457321) (lf 3457321)) (lf 7527046286976412385308)) (node (node (lf 35738356211759) (lf 8855392024062220468288) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603345245797105732) (lf 16845094992) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408225) (lf 123155772080156))) (node (node (node (lf 647179) (lf 7084369473998944649260) (lf 647179) (lf 647179)) (node (lf 1679437) (lf 1080976068272013388) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 666609716973174796) (lf 1007699) (lf 1007699)) (lf 16643981323)) (node (node (lf 1859747) (lf 9150611975841031946284) (lf 1859747) (lf 1859747)) (node (lf 121510330785941) (lf 1035951066711900256) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248952513) (lf 118753161887766) (lf 17248952513) (lf 17248952513)) (lf 1026937269984591896)) (node (node (lf 91880723694654925561987088) (lf 1116998268757737530) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454554312) (lf 16844832794) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244351) (lf 972885284000301124) (lf 3244351) (lf 3244351)) (lf 8412535038512355262492)) (node (node (lf 13624713411) (lf 12885770304) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 666607515802435592) (lf 16711999717) (lf 16711999717)) (lf 3359083) (lf 1116987273641295912))))))
set_option maxRecDepth 524288 in
private def p24462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2ac86210afe078a08fc1a902da00fc095858317162df45bd81ef1c7639ac329811f16f1160e09581a9026f245c0e58583026e07bc49041379c762e6a05fcb77179e2dfc02f80bf02562eec5d781ef026d02fe05f8b7e8c3b37dc0c1415196ae2dfc02f8b5703ce2ddc5e78151025604de01f8e61175e061c0c58e3b1cd211b47288141173a2d4c5e8816701060ae409b415196ae02fe5e78b7709da124c24384eb037e02fc30e816102ce2e645ce813f02a2006c5a9827d179a0a8c5e582830702210230ece6100be00fc5e6808b055a020429686210ab2046c1f5845b17a20fb45e4454381620c4208cc6390c3a121205fce61012600fc5d981190ab6176c2a180bf063a2f225d9c4ed09d605840b38baf173a04fc0a8801b16a609f45e682a317960a0c4034b5783ce2ddc2498487035206fc7498b8b1022017c0b6803f02562ecc0c3818b1c7639a42368141174a2d5c5f18bdf01ee072c04182af1c6e04d2749c1a91d2a3a4c18e8b829d27121c2488e929d2b25442438491122e03443c080ed12ba0eb4749c32f12993a464a881dd13592dde5ca8493090e06fc5bb84911c762e3c0e589170d9602e419789a88ae3146c2b84e6181ea03dc7304e8f83ba1b2a746c171174d38d618e89a88a3f069430b400b87d60492002c3f908b5000e01f80030bb6156c08c800b000a38d2001c03f0a3e150c0014e8b8102078c2978e898c161602728ce3b173a13b4275818b1cd211b45e8841d179609e4728827c9c4f0ad45b64b99975e06a45b145839c762e6208fc0f703c615fc2c186210bb61564298811f01020fac15c845b1c4d3a1e5c681cb174d166631085989d0b072c0f2415182a204ea741c46d08ad148e29180809d0314ac0404e7f8a6e028a73ec093017539ee0e58134870b0e2c16c83ad070939e61d68afc9cef04b42af862a9ceb075c0ba81ec8afb18e42be402d805a0152739c1c1037139ae0458b869cd305640c34b5b9cd639a45ad4e7182b2392a735ce6b1cdf395459a4e6b9cd61cf2736c6270b1539ae0608b5c8a17142c2da4e5f820204fa72ec4c3165b139c31286390c6d157e30c855e8ae725b47348b5b1cd213b4248873d0ae62aec1868e6b15b602e45ae457396fe26fc72f8e5d1cd22df439e81ef16f62cb40c8887509da027c3f581c701d203c45948035161212a46ee80550c462cd4321812b018215cc0d84e6b8e7a39a443a84ed09220c441b18a3f009a00f402a8b349cd306845be44c5893a0b541a8838d0989399e6fe83b88b9f18e42e7458782fa07a22bdc57b0c86161a313c6290c4d399629880809cc7026c0d145b78c7216da730c13f1739397e0f38e5b9cb626fa4dec45f1379397672d897a8adf010c71581190ade2de272dc96d03ba27fa28ac1e90a2a15ea72cc0fb027914de29b86330a31395e5bc841d170937966f28b349cab00bc02a4137826e38de0408e370ac5016e017805a8a37188428d4e438082020472180be9ca7190c2bd4e5183fe0a9a727c02d00ad39365cb83ed17a5149631985249bab12142738dd50c3538be2428e2f0bd5392e01a80748a4714a431885228b47168c285c0810a1614ca724c52d0101391e04082450a5a3916310859e8adf03d409f4003809e000c05d417f80d205fc29286330add390672080808a7f188429f4e438a7e18842964e418a5e150405d4e3f80be01845bc4e3d811a02245a44e3381c638a229dc6310a75155e71985568a0f141c5f04e3b81f604fa71cc6310b3538de319852a9c6b02ec027853b1c6718c428b4e318c6614da717c6430c35180631c86009c5b004400b81129c5703dc08c4bd982fe02042b686310a51141e046817f0ada141c294808105562f62714c03300e9389e15a8bd88c2f03e4091450f8a1e185a712c4ed092208b41854579844e144e1d2830a8a23144c2bc410586ca1352081c103020a126a262c2f30b7a1314288862c9c470e5c1dc45878b0e07aa710c4a50981387e06880dc9c07380c2bd431f8956090418f4e1d8326068a70dc4b5038613520e2c4b509f6071426a4e198b1e07aa70bcdf10039145628a85869c2b0b6c1b28e109c270b6c1d38e1181620c32707c5871c1b190c2b94e0b817206ba30fc61f0909154e2a985b98c5216e22e6c5cd0c86153a2a3c5110a8d382602683431829381e01c81129c0b190c2e64e038c86188a2e0c6430b81380600b801907ad37fe257833f01720c82286c4e70c7614342f783dc9bfb189c31485e09bf7128419a82d305e137e6278839f1bf1016e136805a9bf307d40794df78aae18c42b645418c1615026fac49f07c237ce27385ef0c5218ea6f8c0fd01fe126a6f7c3a1054509a613480568baf18c42eb4ded87420a9a6f5c41b082a12c426a84e9093537a613580589bcf07bc0c5432d8b3618c42d84327865a122c1934de5968e0e045a64de385c20b8c6ef4de189ce07a431b86390b11377e088810b0039377625483570989376e2228dd98922375e1d484f49bab190c31a4dd3893a130c1ee8dd18c4a17b631c85ec9b9f05142b4c4e70ad2186431e4dcd8922372e2228dc9874213d26e3c4d9071e09cc1c34dc5893a12a42624dc383b2076c458476b8f42075c3b54dc185ba0b7c00e41cd89b606440ee81d1039936fe1c584d9075a0b641c14dbd822e04b2260c49d098136ee15f82c514d9) (q (ReplayFast.packedGroup 6 0x14a027c03f009d014601f80508847135c211442189ae108220fc4d7083d0e0e26c838287bf127c1ef40d380be034a036c05d00d9035602f80d4848b0114122406980ba01a2121c045048509260228248848f011412340bd808202f213ac06304e901ae02e806a85ef128417b42f589420bd2179c4a105e5130e24e84c2870f13641c341cf89b6073a263c49d098d0bc625082f08c17370c3b543e1893e0f821edc49f07b50f7624f83dc8c1318a430f45fb8c5217ea2e1c6290b85169631485a48aef18a42bb45458c5215122f7c6290bdd179e31c86368acf18e42b345518c7215422e4c6210b9114e63108538823b18c408e45058c6214122c9c6310c1116462c985908ad7164c2b545618b2615822a4c5930a9117962f385e48bab179c2ea45c58bce17122dec5e70b7916be2f385ae8b4f179c2d345558bce1552302c6190c0917f630c85fc8b5b18642d645f18c3217c2242c643090917fe32185fe8bef190c2fb45858b0a183a2dac5850b69176e2ed860c8b97182c2e5400f8c66003a2cbc6330b2d139e32084e68c7718fc27346378c6e139a31ac63509cd186e31e84e68a1318ec27344858c361212007c509001d1416282800e8aff010c2bf4b45812602ee02080ba870b13641c24b43874e3852082c4b302092d0601e8de88ab70aac2ad4269806209a259fc00b169d2cee0058b4c9673002c5a54b3780162d2259ac00b16892cce0058b429663002c59d4b2f80162ce2576c00b166d26f60058b32931f002c598480380162cba329c00b166918760058b408bb3110427a45a38a0237222cfc043035239f22b1c3bf078213d22a5c4f103e914c6318854a8a5f002c59f42b38082010c5af411b8566158c72a852f0236397c002800b16762d1c27484eb169e11cc298452f801614bc2cf8e550396168c734800b03de2cfa2d1c00b169213b42758b2f05460a0c6f2898e8b3f046c72f800b167200bc0058e5f00aa2ce22cdc0f90225046e159811b0ac7002c72a8b408a9b00bc02c453180162ce45a481cb083a26f2297ce55168d14ae579844b15dd046e71d811a826b002c72a8b388237046c0058135168e2e840e585b117422ec4275815f16aa050c44e40818a5e020209ac11b1caa14c402f800b166e2d2459c8b3b0086023415481cb01ee020429586330a9a158c09a814102862cbc01a8e33166201d404880d701a5046e08d82b3801639ba08dce8302362f2c5e882b3083a38ec5ce42b39d06166c1c08bce8237121c741848f07f6124c08d8b9717ba39340df859e82373a0c1598e3b02362e92291c52300d914a605c8b668567072c1598be3070214a208dc48f090e2e7c1fd85a3023516c601580548b53112c43c459f8b3e2dba2d1cba707da2e3a2cfc1a912d1078e01f80630b46078a2cdcb9517a2123c24383fb17920fb457645839d2227c22c0c405145915fe0b38e2a8adf167431985a88ab70ab45eb4559809a1c82299c25b059114b602f852c8a63058c0b68b908a5b024c0d48e428a3f007c03641e3855200fc0fe82550489047e2d882ca817f04fc00d827c8017002c0458b87017e002c0458bd4817f1244243832f0016022c05f8e5f17462dc45e681cb1c6a2f7a005c00b1706002c05f8e5f1c7e00fc0f1851f023e020429586330a9a2db45cf8bc90126072c06a4529839626b20f2c5330101078e00580bf1cbe38fc01f8bc90a3e047c040852f0c16160472f8b9f03962f5c1c08bd303ca09f40d281e28a3f147c0b48bc88a3f397c5cf41518a5214b208fcbd7055a2f52005c0bf1cbe38fc01f811f0a3e002c5c68b790ab205ac040400b82a2047c05f8e5f090e12445e78b9d17a2002c5b4832f063a2f2c20e8381158d14b65ce816b17a1002e05f8e5f1c7e147c01f8151023e2f445ce816b010209f400581ff178d054628f811f017e397c71f803f0a520204295852d0a5e18cc310860b0a9a167c2ec85590ade054429880d30122024c2ad8b588a6302fc72f803f039614c45d18b61174a2e8412a831d04fa07dc121456f935a072c5b08ba5063a0ec20a8c0bf1cbe38fc28f803f023e14a404085590a5e182c2c080d11cbe14a40a8455b8926121c30b81a10371156628f811f017e156413e800b03fe2e022acc0bf1cbe2d6c72b8b8c8a632d845d2831d07020ec2294c1691d19002e29686210b3e07dc00d803f04a2002c122451f823e0adc1558be08a0f146c2d942b3883a26fa0f1c01b0245054628f81e4826f05dc0bc8830823f001405f411d8a52020208dcba107022bba05fc0bf023638ec5b0411b817e2dcc7138b5f023a2d7402f803f02ce047c5ba845b07d604dc08d855b0bb614c4040808b16e104de0958e8316c5047e05f8b5f02ce2dcc7138b5d023e2dbc1c0841d15e5047e08e8b5d00be00fc13c827d16da09fc00c801503ee07fc1f68b6b00460944122859b0b3a167c31886330c421654284852d0432003c04082e70122020c5ac8b5101c602d208ec0f501ee04fc5b040bf8926121c5bb8151017e06fc08e81a9023e04dc0f1411d96ee054405f81a90926121c0df811f03c605b401f8089023a141c5f1805f02da0acc5d281cb10050ace09f813b0036050413e8bd905662f6a283c03f02da06a408f8089023a078c02f89170a0e0ae474545078a0e3a1c0a0813a823b116c22b83eb08ba187408e41e382da) (ReplayFast.packedGroup 6 0x37f42634f3588962ada304c6090c06108a799c37307853cc611582a69e5f2d746e24f2d830a3bf2795c62509813ca61a3834906662892793c34706661b6a792c33d0df13ae619e8b589d570d5c750417f810a05fa74ac08b1d553a160b48e8483c7022c0f14e1f83aa387a71ac38d1c693a2e2148e9480d7021c035460f82d2183a72ec39f1cb939ae1d48eb89bbb10a45d84b9b884e3a2a5c2c3931735147e041851e96f3017c0318b8500c202fc5bc466f893a37720abc4f91cd504e614c815700f2004c09c466b80c619ac6df866e9e470db41e1465f8c4e130a32ec37306de197c10b865c9e430d8c1854f1f9d16180430984629e3b10dc5ce4f1b886e04bc5ce8f198bda157278bc0f9024d3c5621783da96ab2d54260448389060bc20d9c4670366131a789cf131e2a10c42178a729e2b3c4c589843514fd3c4e213842b085229d2788c8d908662ae2787c39f06193c3651d844b147d3c2e10b821510653c2651d821114f93c1e21783e11cfa118a782c0fb02253c0e3a1804d10f5387e1c88e1e9e03126c1008eff87aa007277ec4ff08e53bee08081389df30e8c27e8ecc9def0ce419f8345154d3bd621a83da8b9b12941e385cd09853bce21a8dd29de30e941884eef849a3182776c38d05aa0bc2775c625071a0b54775457f8afe0ef2770cee11d013bae2db82f09dd311046eb4d4d891612640df441d9b2e363420e8d4c9dcf0c7405e4ee582f23b8e0eb81ec9dc3018407b800e982709346094edf9bb20ea41884edd8c56131a166c50b05993b6e09981cc9db3126476bc48d065d3b561288d7e9da7129c2604ed184aa363a767c25f1b053b3621f84f49d97050c2914ec987ca106a763cc5d050a2fca715c38d1c553b161f384169d87130424286229d830f2421483dc9d7f1254244832a9d7b0f1c1ed4ebb84a235f25bdc2db074a2dea75cc44500e60a9a2a1c3a70a8509d60fe82749d6f35e461a4eb58172045c67643b987260ee266dc43707c1300e12a825b19b53006601824d180135e612a825b1af13ace28b8e3904853ac616982f0981305f40f64bfb9812030c5fd4eaf8b2e08626c3cd8707da365a756c12b1aa93aae28e85a104aa090c00380509c1f383c0f54ea983f2093c1214ea780560162752c1ff04ed3a8e103849a9d432d742634e9f8c36181420f45cd8c4a17b41ed40df8b9a037a74ec2db1d3712ec24d4e93886a3a4a74cc2dd04713a5e1b885789d2b08545d84e9384220f6a748c21516f90bae24082eb07b53a3614785af0be53a2e22583cb083d3a1e222807302bd3a0e01b807a9cfb17bc30a4e7b8736027c70a4d4f8266353a737c09b05e537561e3849f1ba932361b58de4991339bc6468281191139be14182851a0939b624c81a29cd70da46f24e698b7a0bc2732c43b09e939861d482a29cbb0db41854e57879212a46e94e518c4a130a726c4b70655390e1cf836116dd176e22985db1cc938fe24e8e5c9c6f09cc1c14e35869638ae16a82f29c4f389c06281a91999389e5ff80c519b1382e2578e0a9c2b0b4c19c82f29c230fcc24d4df98c36143c2304df787920f720d7c4a9035d37a62be85748a23056c0c441af835e1304288862e9bcb12cc26a4dc38a1e186a2dcc5b90a1132b65c182f098ef1274260862517c717b42f3847d07b92f8631784c2824b04040924bdf97aa03e408983fd03112f7601b807890a3214441f821110692f6e6df833d075a2f5e2e785df07712f5607c812497a707bc0c34bd187420a5427a4bcf9afe096c6c74bcd80322e7c6e080b4979710bc5ce4bc987c22f1e6e884c297670e8c1b082db1c212ec61e483da975f00f431b4ba785060a0463b4ba583ae05e46f0447b88c606ce287862a835706ac23d81b29747097c12d8d068aff179431d4537805215fa052c25d05de014429b80a4974300f400e4b9f87a612e424d4b9d878e0f725cdc2d306660bca5ccc4fb09e92e5e27c8b95873e13d25c8c39f06152e3e1138312971b121c27a4b878bde180a11fc4f709e908d611a8015047d2e0e2de863a970313e427a4b7f87160ee25a9c42916a52df62db85ed07b612041784b7b84620c425bbc4bb03712dd611682db061d2dce116831296e314041e14b6f85b60c325b4cb6905e52db627e84f496d7155431d43b78bbe0eda5b4c5bd0c5a13022dcc5b905e52d9e27f84f496c70b0c218829096c302bc1884b5f86920bc410582a6969f0e345a74b5d9cda07aa0a4c1790291153e729854e96b70e2427a4b59965a13025abc5ad0ba52d4e031806116a52d56313860296a70f242114b518a0213d25a7c2d5070d2d3601b80769697022c0418089195902ee0d480ba9693044c0ca81a280db021c013828900d90f5e1eb849a968f0e9c27a476b82b238ca0f9c1f309e9190e1f3823c8c83383c0f4456588da062229fc5650a7e167a31fc43d09e9072e1d284f481a7072c069463d86c60b6c2bc463983f2090a31bc201047518ce1cc84e680d70a24035415d82ba13d2318c01b0471047e08e811e8aff0bbc05245578aae15fa314c1f9048918862c884e68c3f10bc2f346199be60f6a101c4e70b2207aa100c2030402126a0dec03502ba0a6c03c41b5836a12340de417f80ba05fa291c05d0a45078e15881e28c1f018473d4533811614ca296c16d0a5918361d38df88a3f017428f4053807e))) (q (ReplayFast.packedGroup 6 0x1bee37d833706a21c2a82ac03500f141361c687209517413419b83510e251bee37d83451515414e46f83510d69413e827834d20a30d44373504f943a0d6438446f98792374a36dd04f0db60d341ac86f88db7413c50e83510db5413e19b83411439413654883450e05341682690511a09288e827873d069e0ce4511504f95221c0c1a18a18866b413c82886e7066a1c5a828c34f0672289a827ca1d152a0d0c384504d95261c1c1a18a1a9a0b1b9419a87149a03341460782551a01412e1e48e92a09312a44b850478746089c189904509de038c153504587460f0a821c02d04dd41061e4841ea07f02c4801503d8952406281dc0b919f140e610585cca06f2a54253901a9ffb3ff47764e6f8b6e39ba81ac21119b540ce1d3830ca0631c8c1a28acca05f0cf41ab870e9d73127475c4fbf89ae0e3c7df502d896e126c77fc3d31dfd40ae21e8227053940a6572801ca04f0d14396502586a21cb2811c4a920354086110831096df0b6c5b7831106c6407e01e8239203b006c089501b879210a46e94edd9dba0f7280cc4292011405e19e83570e1540561b18b6ea02712a48045011887a0a9a807c5670b113b762f88edca00f401c263500d886e10a446c500b86a20cdc38650098982401e3128df78bda37da802c5c10c45400e0e481a2a0030dc45164fff8b7a3bb26dec5f50ac236f27fecf4b1bb93fee5ab828e9ff32b9c1c68aa89fef0e4c1c58a9c8b4f169c2f94ff585023bd27f9c3a91fdd3fc62f88df697af0eb45eb4dbf842a29525ebc38b067e2f5c6df4cf3818233ca589cb13084e10b421488fc9fdf10f411f4fed8172013406683bd0bd315242f44feb9e3204c2484c17d12113a8e1e584ad0896045c1f74bb19d4609f217ac2f51e962ec27e9c273051d3d9e10082389ecb3d947b34f55893e3d527e8c2171dda3d2c1f04f89842e3e22508cfd114220cfc36c4a1f9fa6287c19c86dc9fd3143c2c64fe785c2377a7f2c17d113d3f8e0eb8f6f09cd3f8615e83bc9fbf05dc2314fdd85c2126a7edcdc512b906ce161817703653f66138829c9faf38c42ce4fd5838638727e9c335069e1c327e8c33b06aa1be254bc9d103ae230201bca97006e03a26fdc2d9075a37fa6c6c2bd1b1918460bc84628bef17dc3084a5f841e37ea282c5050b2a086a525ca5f14952a5e03c80e89497292c524c39507162922525ca4b071e2a5a7dbc4d71f6d23167e8842b085a23127e8ca6b087223c27e7ca6f041e28c27e6c349069a0d4436e4f119e22109c21688da9f972aa41a98a1c9e7f2aa41ab87089e5305d40f44a2f945e3ca479f8fca945f3f3c7e68a2e9f9f2a34553834114293f3619b834d143d000e67c8d391876356466b8d7302da06a40608089000528be517833515a13f2e549833b14353f2625484a512d13f1e15e83b688430f2c225842095930f9427a471f8e3e0cfc5644fc586ae0cf41a986da9f873f0c1a28359143d3f0e36e83410e192bc626c84d715e13f0613983b69f7f18d47028dc69f7b3ef4215842d11a13ef6485843915053ece7d9842d084e243a1dbc3ad076e36fa53fca7f085610b421388cc9b1b0d542bf4d81885a109c4444cb99b1a36041428cb89f7710ec11f4fb9884e10b44794fb789b22bca7bec4d91ef93ed62c481ec9f672c9c219890a9f5f0e4c1c58a9a94ff3ebc53f843912113ec61cb83950f693ebe218843311953eb62e185d096272c4c219842f11f536be254896c96272c4c21b890898c336bc6d9825118c10e0e16c83829f570eb44a64ae589720f5424d47d58faa2b941c887dc8fab0e2c1cb87d49f5301340674fa1892a122c7d04fa7874a01bc11982a69f4b0d4c7cc83dc9f470e2c3a847998f320e2c3cd4fa182420fea7cfc49d16b13e7610583109f37082c5e34f999ba213027cbc4a91de53e5625b849a9ef310a47bc4e198aaa3862534ca69072a0e5c3d84f93873a1d4a534ca69073a1f627c8cf9114de0e743ef4f91872a0e5c3dc4f8f95fa0e5453c4f8d953a0e3c52a4f2d885610a452647bd887e3cb23ddc7bb07160e443de47bb952e0e5c3dd4bc788522f1c5d84f8b886e179a7c4cbb11cd339a42f947cf87361f3a7c3c38d073229827c2c435042e32b23e7c38d07261f3a7c1c38d0732299a7c0c03d04753dfe2528b589efb0b546564f7b842e2df252fc38d07320e4c52f4f79885a22aa7bbc3a107853d667ac85f29eeb17dc3114f73878e12946e94f71897206ea7b7c5911ce932b62508cac9edb16fc2a480ce9ed702e42df854901913da601a807a9d4708147514f6588523d927b3cf67086e10d44654f6791f610e45394f65885a10ac4634f6380ce18ec2d782929ec300d403b4f5f885610a45344f5d885610a453b4f5b885610a43d84f598b7a0bda7abc4350b992e0e5c182f69eab135c1e484290a193a7e26b83c908523a7a7a9c4b107f53d4625b83fa96c30e941198b609d73129c75c413f802e04fa1dbc5cf076d2d7e1a48b5f098d3d3e170801c96bf0ea431285b716bd394626b83cb094a04647284f4d85ea3d2e2de85f296ab12945aa8b9a9e9317941de4f478bce3d1631284c69e870b142bf4f418c02184c2304f2786963c9a79fc33d06a6284279ec2e3093536de57b8b25148a2b8412083ad1b6d3cee5be86249e73023408f4bcf979e30ea2eece050bb93cde04f84c49bfb) (q (ReplayFast.packedGroup 6 0xe5c2f350cf885e118a6e8cdd107bd2f262178bc8a19b38e42ca4e178116385a5aec4a916b92a8655083570e011c961a483510e49432e1a483510e5143261a8870ea10b00a48425063a0c61cb2863c4b9037d43160ee8de189b607446f0414583a60512861cb7d1e5518c60098630a18300cc03d50bf857e119a6b2c25b1ac942f61d2823106153f767ee801c835b045c0d650bb807e01040228c10a17300ac03c50b79b6e07fc08d50b59c860e7c1b0803b061538de16c8e36a16712a426150b1874e0c42790c2db1e4142be0418052a08312b408b90408a2b07340ee8514a15b0e9418950ab89420e6c2f350a9812602f2853c4bf0835429600f8050a143004485041cf8322073a851c06100be3242850c019047104060808122a13f166c84ec193038200e40d1509b8082010c0d8509986a241e284bc3ad16fd42561cf84fd1e450bde1cd809f05ed31de217849f18ee11dc23a850c91bb02c470e48d59eda0bda194c499091a0ca2352c8d50d560d2435246b391ba23d41a586b291ab0d5c1a888d4a1270e94153509188921ef2847c1c11c3942361c881d50bcd3d1e24e839d03b23d1a7a0cf41083d422e01e832ca11307542bf4b15962a10d45405087887a11140c641038206049a754c2b51d5107f615881fd0485029601080a4a10b07e412782ef0431420e69c81a91ae535de6bb83ed1add06b60c881ac9be737cc77a5081886e3b7283fc497091206ea83cc39b1f3d41ce60e83ed186941060c881dd03593cce1d08f329d2b0aac74a4bdb87162f6a815c429208139061d2902a8f771f3c3dd4bcd80362f32713c0411c810a860608e26853f0a84279829e9c2f096c0118050805f00bc70b4f8b893e3e2a5f1c49f17c541c61c78508a0db17b41f0505982fa378252fc39914bd08de01d823696bb2d74261455387220b5404f82f30aa6387a66bccd71876030467c4fdd833641aa7e7cadb16120eb45794fcb83ba07a279ec497091206e2073c10f01cd3ae61ca8eb89e4f09ec08d4e219e4e28126f7c2e10411353e25d8fdc973f044483942a583262e7a073cd4f01ce0cc471082a509fa0f0a152ceeb01cd0516099814481cf10ec15280e71e7a37b46f7822304f93cf621d82a516da376613c811a9aff08c415343b787160eda152c2a51a9f388405880e701d12d6616f8dde9497089416e8310854b0a941fe80eb161a38840738a4b08760f9c1534a4b95820e4c6ec4a49896e3cf2152ce21149210ec07383e7054a0dfc6bf80e8949303ac26383fd1c42039c21d83e707c639645258193054e353c5ac8a4920e1292e1bf82a7098e18b42f28fbd04f608145254d7f8342393c6bf4a4b949639547e78b390936416425184db1f95292631785910c5a179473a88671492212a7f3c39307793f3e4fb89d113b229265248fe09c430e9c1d18eeb1c4203ac1d483a707120ff46ec4e2187520e8c1d3838901d60ff426386250c5a18bc2db85e50b2238847e79079118239d441e40318062015a6ecce211fce3762832c17502613df60e8889c9bb324445448ac11efa2bda035c02700d535fe65b8d8f1afe2f3c1448a0e865b07fc00e40e7865a13fc6ec80f101cd376621d83a7016213d424883e70621039e19684ff1d4e10ec01a810f01ce0dfc03c84f516723764243832b145d1b161a486c49fcf41945444f299476045c41e4db784fa046a196c43b07ce0cb41d380b106220c4c24882db16da0df24c7cdb720d63f9a4c1c1d71e510dd661d8d59025634e2196c3e71d4e10ec22e810f06ea2db4088810b027a2cbc19688b9834214ba196cb371666263c1968b3904b20bbc4c18a19026622e2196cb3716660ecc1bd80790ab60c5413f8b3503f20934121832d058d401613e829c9eff41b44884f27938607744b94e9b893a3d1a6dbc1931d35353e4ec89ff116a27dc79389d113020af46a743759dd6043c1fe8fb71fee0dd445a89ff13c228144c089fd03a610b42508f7e86eb3fdc7db907b06ea36dc24e84c70c4a18bc2c8907f120e362c2529004a0ff075c73a85e720fb10b443a507b86fe0c9a710cf271c4141e67f088d11cea212a6b3cc2d1ac609446b34fcf95ce2aa47e78eec9efb075c21c8f7c99ff33fc66c507783a6075c4c050739bbe419c83950758972066c24d5073814e068a838c141143a2a5c51f8a3b146229141c984d7085a12947cf506f83ba26fa7fcc43902993f16408882103ba20c27e1cfc51f853fde7fb8ff8a0db2ca409989c2a0d712ec79e5069814e0072833c195032e00725acc89d11ee244445a8fbd09b60744524849d1f922d620cdc1990335394624e8e50a00b244446f88c111d2241c26082d3200a0c7a6c5c8f711da0eb4474419b833600720f1c3951fc105be6c78d8b1a72361461d8d9502de0fb40f14fcd94de09cc5734fcb83a23e7a524c39314913cbe0ee81d11e5d2db61d18b6c9dd73bac7e68fcaa0b341644da4db79b6e2c32832ca45041e2b02793c9d113b2083c4f04eeb948a2b041a38b0c9c4328144fe89e113e23bac7104cff99fe03046224a119e4e2842831c721075a1c5a830c0e709e939860398e60a0bf0e8c5c04095812a025c24d5059931a265c82c89a0a0bb25c40ee89c0a0b30af482c4b0390ca045c581505b894e129456c5059841e0d1c6d6505787462d427c6c721069e28b2385cf831f19) (ReplayFast.packedGroup 6 0x189c2f2909714ba0d8c507829114f20f242148fa485230e947db8389052214240878fbc8aff09cc390827308560e7c1d28fcd093a0c141c483310afe254484789f103b2363475c8bda8aff09cc1c4842b073e0e947e684a90cde3e7c312862d1d1a17b42f28aeb077a0f247fa40db873e0e9479280db0afe10ac7db83890662265c518836315a6129c7cf839f03b623dc087900915f9265e7db8f2501b60e7c1d2857f08560c141c48331132e3d241b18e9b03b2076c4f688e9211e043c4a6901315ad3d26198830508563d24254892b211e3d1c4e84f4987123e7c0ed88c1021e402451c4bdb945a0d8c56549978856129c5ed899720122baa4cbce8d1d7115fe5338a6f141e0d8c5ed8a5c81b73edc1d280db0afe10a47de810f14f115fe1cf83a514de0c141c483310afe29e41e48fa50bbb0cc425489351d36076484789d88aff0e94533849d07120a4431d8f9f0baa11e41c380d1132d0a461d281db021e234206dc49d1f6e0c141c4833108560a4415e80db0bba2bac2bf8e8d83b6043c476429188560e7c1c484f109e60a4415f8b0b1d1a2bf41e482111d2617ac2f985ff0b5e107c149844900ce11cc47b81851e8e27da746c39f05220afc585842b07fa2c147a484a50712076c7cf429188560a422eec42b1d190a461cf83890bba0a3c148821100ce2bf47a4c10f11ed177624e85ab0b5a189c30d81d913ee423c7ed40db9f6e0e2419882bd085612747b1829101b611e47a484c081b710ac2bf80db077a17746e34f638b5a178c1de4f258fd60e7c79287f1074a1ee43eb82730fbe3d8c3d7836317b61f327b1cf250fe20e7c1d287b90fbe0e2419882bd098e3d267a4862c9e4b0e943dc87d704e60e7c3ef838906620dc41b287af1f8e1f32746c21107923a347494f0183ae05340bc817510f13bde8338db7093504f600d813c9d3b0d247cf4e8b984a355c12d8d529d130e947f74dc9887a13f46e44b5d83ba2d72742c2171de908ce1198ef09cc311f46e9458189e20a9a251c58109462b9a064c4c70192151c3164789886e0f7430acf6f0be9128e25184a7159612a44a884a515de185457581931cc211dc3c48f510e422bac57984291d0a28b41b38ebe9d0b2bac1ac8edc8f131294577872107ea2bac43081150f1212a44a884a515de04840c984a7159611dc74e906b153a00741a8810d210223b23c4c00b0f122bca730c3d31a9e0fec005811515e621843c4cec11e3204ba30ac4a515de185408a88610e4210045168359009a131c315855f025d18562528aef079e128c1fd458195ce12a44a88193094a2bbc2538acb0946185457a8af30e421e2454e8351098e18942f68e611d0a2bac74585809d0b064c1e7898e9cc32bcc7308367145a3a2c1fe8aea9cc32ce4202854c8f130d8416d8e43216a2e4405590b71e01185625489510326129c5658449093a2bcc21387211cc228b474281c113e221840be84630c26185431384c706a22a7431e8bb314ce1f5c3c490d49d0b129457783f9094612a40db89509cc31c841ac8427094a2bbc25489510892128c263862b0a1e118c73081c113e205f44304e6183260fe40dd4bdf8326070484781f5036e00e45ef4de783fe09f23c4c1d903a21e22661c39b1985335e1cd87aa9987027c2dc4aa19dee330c1a8835715191c963928aa099873bdc5688ef706962a4a63fccf719aa030461c433398fe1cac38383330e29320666b8c811986031c6054c81818a030c5fe4c7f98fe402c37e4c7f86923c9263ec18503e931666d6825b18b131e61c7842b04e63fec71b4c7585b642f2639c1db08723d8a210c427084131c611390ac98df0b4c10b839905e131b610583e098d7075c7c547c38f860e6c1cb8aa698d311147304be5852e3a9231cc617211e061a123c3eb048d16a65ea861707fa427a029c25500a5164e2d488748adb164c2b6462985560934314458583323e84572452d8b6a0b22040cc79010231a2003c051000e091228ac24d0c71020663e82ab010231b472a8be518d631fc63a808b063a14b2229c1d10a29020672a8005190231a40408be4824b0e7c188408198e60104040808b18f9020663a817118fe0ae4635805f01020794744858518e2114c1f58129024a06947428c6e98e311746f38c7108be31f279cc45f1e712e861008ba080a7022c0294e1187ee38426d6d10118a209546d65101849a094462f50ff9c3a43f601c80b4a1f71bc43d88a61149a154c4c850f9886e10d44684a9f86a20d5c54f50f793fa26ec0ee8968a1eb25944fd81dd137143ce45a90f1911a077444e4e8f8d823a3c36a4ce59b8a2592359c3c707e11a9635286b2974f2e9c66f4c7b98f633941428c7c98f70a241408c7aa1df0fec20b50ed807a08f2875c09f0ea943a64a189a103ba27824d4c9a9129a07744f650e793a207640e88784a1cb075c0ec875c9f7f10ac7df4cbd84e6019c65e4f9585b63e52871c2c307791556169833705e5037631d855501b9380e16a809f05e507366e28e0303992e5627e8b94a1c308b479050df873e0db45b950dd86da3c3a74fc49f1d3d436e2228dd6974b10cc5d24cd38182334a0bfc01f02fd4366183823a971f0dc45c750d7887e08fa86ac4d708560e742f34f999f3237723e1c7c307261f724f7c7d7072e2b9a3ccc799072e0e444f750d389ae109c7cf50d183b6)))) (q (q (ReplayFast.packedGroup 6 0x293e25d832b1d7e124424c8a4e921b05d40be890c955f127c2508aae994b129c7294c8b80c201740318ca699130db463fc39f06252a866e083108ff305e43fc42a583f20a92527cd4f1fb90cce5508332854b011415b8e46840b0814152432399120c8c64582891a1525ae2228dec905f21dc3ff8179105d22461ca8f928c73334c618411d80be04722cfc319215114f65058a4f042a29c229ac96b0f21054e1d68a2681fb0e741cc87a881ef076c44840d3855e3ce205dcac106962c32034ccf700d238740d180d301fa05040a98d491a3e16c463f8d7101ee048c69b406999aa32d40128cf7011e02ec0a08d1f01b214d46ab808500d114d605d8d1f1c3a050467b814f0c2e14d46a48d3701ee35c205dccd5196a009467b808f0b3e355c31c8d370a6a35c405d853d1c623294051459f827632d466a8d490b3e329606c8d1e8b3f050c0428cd5004a33dc047806980d2149c29c80a30a6b395463f40d39c96395466a8c390042387406b8cf718fe023c0518d1f0a6a14ec29880d31a6e167c6b840d3820235c40698d488adf018402e8ca484eb09d42b781fc9d6f0e6410b8f591d0903760ec80dc91ff3adc53b843911fd3ade21b8435119d37a61a585528c8307743209040839f073c6f4904082d7136c0b5483b885e20ea2bdc1dd0af6073a70fc3551f51386670c8e1e998b0d247154523810e148a5ffcbff018a33124b5c96b0f49148e14185229d670b6c5c845238552148a754c39704053a4e0ee82029d1b2cac43d817d1409073e0ee81ce92d707743c0496392c610a44b54e679cce1ccc214873a9ccf10bc213873082db1bc421786f482d305b40b48d2a9ca712a44a64e37874a18fa257c4af12e5382e2538aca8c2310cc3084a11886a2842701c38d1c0502de1d380b6828b10b40a24dff871e38da359c4a50d650ac61b6904684eb0ac413a4a15873e285228ac2ab0a2937f61d984a29b630e948104b8f874a2e3a041c083214936b600f90ae9b530c5c7544b7586c62dd26d3c4f91e65360e07180da9a0b0174851400386ea000a150c4291f1106ce21c81b2808f011c1504c4b886a3f4238fd0170e3d2d8e36d8d0495cb0e545b1419983322b923c1c7831b5a095c129824f189d1e0e3c18c4b04ba096462b4c4b9b4e097c62547838f0636a2057ceb71b0502a605780a91dfd36361d08d03888208a414e4cc389fa3dda63ec26b1cd531e61ca82170692430a62ec3571bfa388a62ccf3b098d31361ca90e297b70d941924b83887e2d1a064c0b901912dae31a8e53039d06b625681ac951b399c7694a6f874e3c8230ac6151e39287e073841687730d2c1dc4a178322382a2dcc4a10b7128561b7830c88f711ec2614a1187323dea4cbc4a11985263e25b8324915f076c219850890a30d1481d484583b2416241dc1d90a11205e05c8c868f0731646d8475b89fe31f23acc5ed0b6e0f742708e148dfb2c94595844b165115a62148437115d05360ed8067073a15a40a64673893e128450b466f8816039a307ca9506a21c5a302ca11143e285437e8343151917ee01d90d88a9f03440ea81dd1c3e153c0e745ef85ba2d622eec3c71d090c9616d83248ba3064c4c745c389b6064408c45ab89f6071c64645a79cea205a2d2ca4514620cf4513457f8326126a29fc2d3094e2da2210c4210eb607443ac442183ae074c3c143f183b6076445443bb83b6075444d43b789422e0a1d7cc4f05063132191cc891a050c7e18f83231089005e009801701690c8e428831f041e20ea18fcf0b10a10bd613e829e858307744e8405380a60aac75940f781ee14fc307429182661082147c21705e9099626c8391085e05aa131c0971e9d09860c98213854a40a2106c43508562c5a0b5c1d516d6387a06dc03300ed02de1d280db052202dc0b5820d04e62bdc1b28aca841b0e9406d80b702d60e7c1068ae1161a0d8c52282bd04f215347818c5c841b0e9406d80b702d60c141cf837106ca2b4c51382bd0e2e03cc0e3805b18fd05ae544836514b902de06d8305074a0e7c19880b714ce2a2453782d9075a1bdc7ea89351bfe170c2f09096816f0e7c14880db016e05ac139820d161a2f5c3a1420d86e228c45eb86e682d7400457b40b785220c547928305073e0e24198824b04ca0a3c1be80b715ce0af47ea8951017233dc0e380f2816f09cc16c831f075a0ebc58280b7070e03444da40b7895609041e586750ce610ac2e885d30b4a170c2fd86050646107c21180b702d6219c026826104c60fc4106821305823b8218fc2d91c6e17442e785c30bbe0c7c58282bd07750a3e19883150e42418c39c82d91c6e3eb418f4265862a0a4406d83a5073e0e2419882650e5a0af414783ff0e42418c39a821118f10a3e15e8fc115ed0996125842b062a0cc41be83ff04ca3f3457e8211076e0a3c15f840316150ede1e485ab0bde3a4a132c2bd076e2bac1e4821110c2013413285a71de90ede13983b68523036c79283a5073e0cc45848a8315e62ca41b88365147e2b6c15e83ad0776177c2e7838501a226fa06dcf251f6e0e941cf8389093a036c5848a8315e60a442ef89bf211a10d47de810f162d0a461988fe1212e28fc1b18ada81b712747928fb7060a0e941c4833101b615fc33784c70c4e0a4453c84290bb919be19884c1073e0e947e68fb70afe299c24e83310c5a) (q (ReplayFast.packedGroup 6 0x24e68348938955b266c1cc899093b7425c7f748d792722ab446b8edb13b5433e55883510e69414655b83510e7122ae82888ab0f3924ee4aa834912751c8e54f8722a197076c44e50c981623afc861c1a3216b08bc10f9066a10712dc1b183249f1312641954f7d92ba0d244a149139f12419c0d1487fa0ee3df445a487d90fe075c0e8887c90ff244c0e9887e90df21bc1cb839d125d224644887c507321ee2448c39b073a2952421c89110860e5c3a74f798852242a4fccdc50c5e16443128fb703d2420c63590f28bb70ae42ed488793f2220c214888693f310b421b89608ad315a47bc89f8a15f10b458b500d834638b487e486f8eea0e543be482b9f621f6a40cc21713b1203e80688d7085a2ab2304c1910c111fee437880f0ff620640e6882a96b312dc16d83610655292e1d380b114962d6418648b7a15e22dc21588bca15f10b421c8a0c9fa30e5c3d74a339f8228c43d790d1118122ee7e888bb085a28ca530c7d1071e1ec2455c1db115528f61c88a6092fb25f40e881d7113125f645881d312f926ce58389f512b223cc0e689b2917f42bc51e842d117d42be2138433117942961cd8754a147076c0ec87f68e8b07540e98744a12f07440eb8892a11b43d46b9508393f62c5c48089b9039b04cc0e65069871a253a58fc30f15420e7c1be4aa5812a02d2481c903163d0b8e17190689207109c21989028e771cec21686b08e0b432c55283570e092dd61b18b751c4a02ac82c508189ae21d258fcb1f085a2412838cef5062141ae3aa81d9106141a625d832a82bf3d840af50599bbe0f442e84a8f875a2c12504ca0921922a3a828c1d703b21d9a7f7c8ab03a625da4bcc8ad03a625e2447c357067a1c42391c72306921bfa210c4211fde07540ed888ea08f006c00a8112a077241c0e989baa05b0b6c197502b8326070484f81b69ce7064c739502987260e644215027893613b41864fbf81a23efa810c1d921a9405e1068a78979b00545e65003868a0d644c24ef581663bd27f8c3a7092a02a41864fef83b210827d4c359144d183e3078337068a1c22569cfa915a60d5c38b4fa9867a409a7ccc1c111b93d2e26d8f4a949f005c527414d8872053277ac0ab0039265e169899694130d1419b86fe940f135c58b47ab83b242aa170c2e120591e9e50487a70f5503f677a80fd140d3cae10b83e09d6706bc5224bf18416170e1b08eb28af7076c7c541af925612a420d857b035e3f0451c87af17e23cac7cc8a31072e170c71f4f9989fe0e7c7cc833107853e6651c84a91fb53cae50e90510f5e28742548f2b0b6e1b9c7018a2c8af706bc49590e70af626322e1c429147d15ee4e887af0af6034451641af835e3fbc7d4849d131a28e44958a3f09520f2426086250b860b441d380b10622082c7cc4fef835e24ac2548a391dd63f6e260862b147e10a47f84f4b83a63e2a0d7c0f1058224ac0d78fda976702c48018f0e835f26344e881af14623d2c79741af931a1b9c0d78345176506be0c881af01722ece5d98a269fb724ac4c68a39143a27440e88fc1147e10a47e3838d14593d46801830c9d8f140c6eb4cd788923d425f8c98d03aa1eba509c3a91fb51ea666b8a130f5128d67f78bf11469284e1cd839114250b0674c89191d320b044ba4e99931a07744954619893e18626decdbd1e39205e03388168c1304cc3044a8d872e38fa1c3c33d1519037e06f83869b130b6c8164d7d9b820c32504c391073a28223d3c38f0f4d35ee04c8233003932d618882df85be0b74658c10d1763041c00e42f9874a126c5d882f905392fc67f7842714650e061d380e884eb0e0413a4285850a2fc4141828119612fc66bd828919650ebe1d78ec705020a245f84285996a36241428d7c9c1f0c446a482db06f928de0588d491e1e00f474c4a21946e1b7c1a28a20942f07747078a1688a704cc2295013833a1dc2801c0b12005402e24a83faa007126480150099e3a05d46de500182fa3fee0ec81ec9feb085c36b4a8d875a2a327f7c429085e28f27f4d0e50f26076c44f4ef587360e643d34c798732085c63c847708f239a477a4fe194223caa7eec20b1cd53d161a88f449fb701cc0744fd1886e10a445e4cd7871a335a7e6c351132d342e6858ec09f8f12a471f4d0b9a1617d268fc2731a3d3d165088f449f83135c51f4e8380f63a0c01983109f5b289c1a286e69f5328c47a5c3570dcd31be7428f4b18dd18467728fe90c213e962208dec9f3f10f46f64f938442144a7c4c0ad20d10ebe1d78bec98ef0e5c63b421983f20862064c34501912da623a847f16d13dee22085a29edf361469c83ed1b293d8e21a8f0a9eb313fc7324f4f887a2d9a7a4c351013e3ada79dcc1503523112758c3391d613ce60be90ce99e7043c20d4cd199e63342660c0c7018a3302799c44b0c213c960588d489e471294213844b08f53c2e26c90709dc3110c82f4c79886a31e26f9c435078e37ca769d08319f13afe0588e6d21613ae625884d49ca713f42394e47873e3c8a718c39f078537de2148df69aaf074c0ea876c9a9f0f9c20d4771807a2d223aec1d303aa1d722fbc87d03b61dc2226cea30bee118a15dc44d057611826a4c3a7062515561cd809f0aa9347e6ee8b872055342e2b581448c530a24013824d03f218a4866821a993301740318c9899ab243c669c1751405) (ReplayFast.packedGroup 6 0x11c6087858284471fe42c184a9098218bc2c8862b0bfa12fc409810f103a088c0be8ea3112a07b2111c7f91026014c2c1810f103a063425484bf039211c4869883f173e088c3678de30ff60dfc72684188ff70f4420087fb1bde09c45aa46cf897e07241bc88510d9d2076029897d11b5204e3fc858300a612a4260862b0bfa135c25f810f031a22c440e88131d4620a46f189fd096e10044efc37f065522560e4889508020dfc54b804d0a9a30ea414c4bf03920de4412c8511ab205dc4524813905220943fb881303a6258a40ec9df12fa3d023fcc5830feb12fc0e486c88d9f1fe46ac46c99d7e08945cf45a796ba20722c1d03d222e12a4260862f0b22160c882886d02fa43d40f44583a07a2c6c029c0530d92043c2d386cf0b06076425484c10c5e16447508e7521e1160e0ec84d716ba3a843fa842d1f8e0e442c146cf89521304312857d0d9e3b6c3c846cf821e1dba2d3c0530d92043c25484d70f4a390c21085a70d3e1b3c21690788b4f12a4260862d0a8e014c364810f0b4e1e945568e431cc210b426b8421095241e44f04e61913e228c026809f019d390e25f81c900a61b24079843b03992ab625f81c90952130407987a50876189434b87f7214610b40e68b691049235e72183611c9e30ea364c053097e039c2d3c40b00a511c60e881d70fe9014e254903d098218bc2c8805313f62d74238405380a612fc81e84d7039210fc2d384fd039a25dc364838907423f1c21590fa8d9310fc27a90f51775169e02980f2839b0e7c5ca910d222a2f02029c4a9097e40f426086250afa072488b80530ee2169c0e69119178107364ed84d716da37242128fc7155a073446b8399118d169e25484c10c5e1644312857d13b61b2473084718b4e224a029c4bf0392014c88791191df1014e81e911703c612fc0e4911d08e20ea402989aa88e340f425f911703c644740868107039211c40d18279092e123424c89131f1212fc1bf8267041126ae76c81a2933712641974471895212fc260911d0c4a16dc04d8053071211c47158f2f135511c626b8f2d133607447e34053833e029c18a810d020e10fc0e4908d21ea244c1bf8bbb03ee0b84133826d09ea3c5c6b68d6f186235c42388d2f0046014c88fc12b1aa1447625f81c906f2423288dce6b065a31a20f5c5b7156238ac57541e3895212fc260862f0b2218b42f286250bda072481f8ebf219204342499067041608840d790f51df2078c0f5477181621dc475f511980b614ba88bd03d13f54456134852ea2270e5c74d511184da14ba428c4bf03922142887cbc11df144365ca84910a5e0c4472e8e4e96d3027c1cd8b6921551f4e4f787d2a21344244db48b1885a109c4584db187220e3c3dc49b39382073448748db89ae12a44d988db12c610b439d8db111313d0626b88b1136610b44b14e9d8ea23f1a730c1cd03ba3aac47746c98d5a3b6c36441a789520f2c2258e51034e0fba4d2c1d903ae1d5a471c8e31db626926d8c1dd1d5515ee26b88a50f2e279c2bd839113c5065624c8194942f074450b41af897e06ba0e7c1d1039d31e61a48c78895f129c257478788ea1e1a2d4c1850b51326602f8c98955f12745574c7385ba36c25afc39316bd2f6e2598bda851f10d41474b5d83a22d724d8c39d18e5258e1c98e9c81a705940694961884e3d02029c25500a51e1e26e8e60814b031c05242a187320a823b0c963085e109c4b040f78ec2075407b47618f0e074c3b0499193221e360ed81d30f1926be0ea87569323225c0ea876883c707444d88ddd135e078c4c849b183a226c40f19106a2171a140ed869e87e30fc43cd510983a2139427189b113ba31e45be8fdd132522860eb81d1112d1e56884879503b62282884c1d703b21d7a883c9d703a2264a4eec99d03a227724bdd10312f607543cf510593f607444dc500b8916402a881c1d903a21e32880c43f172943f610e8deca1cb12dc24b83faa1c725b44ff8b5d137d43660608e8ea1a3125c246845707f5425e100803b04791ba610a82110dd13d9e7db8e9a98db04347b34ab9a05e39724cfc935073a1e02242cc6d1d7d0ba624e83c9178e0ba4242493f8da6277c84c87a091b7277c49f8ab911b607344cf47c195460e5c3e04faf95620e6c3f24f9d83423e741f049ef9f5e2c2249bc9ef07160e443ef47d1872238fa3bdc38b072e1f423bbc77707360e343bd4777926e0e443bb5031893236c40ca4fb18efe0e444a742339f8e254a0cac1951dea08cc8334a91a0de07a2531ca9101721c0a3e9cfb71f8d1ed653187d3071e1ed2531c391073a298a415cfb110560e74535502f845e087c77a8dc121b940a66528e3e8e93074c40047458e8a1d240ed87f48f170db442847678ece1e2c0ed88928ecf074c0ea876692ef40a43c581d912ed27ce3ec81d913e540a60e881d50f39213e8179030907f40a44278395107d41a655d89a113c23b6c46f4a478dd20d145234fef81563c4e16e8dde94c3089c65a45ef816217bc8584a3d8da621444f5484186da03c45d9415982b201e20bdc42503963c4a08fc17b023d1d46530839d14791d3e420874f071e1d42420c39d072221024a5c94b0f820e643da494b87360e7452846bb92920d1435d46bf92960d1435f4f8799ea031461849799df207245dd489592f2075c0e8889495333e1c526838f1531))) (q (q (ReplayFast.packedGroup 6 0x31ac1c88ac2879b003c1ab8359068a012c2548331097e127426186250bda0f34066857b0b86082c6ee89fa879b272c4f2863d1c26274c1f890d50f35078e10b8d1e8097043c02581cda0461cd2025c10f001e012c1a881cc8097043c0078359035e12a402584c30c4a17b41e6849d03c6076486a844f0b8618f41058ddd14f1113e007834520462b5a0f1c4a9098618942f6800f079a0d140f184d7089e118c2e1863d04163d6c6ee8e9c88c7406c3e4444f8952130c31285ed079a078c23184e3001e0d140f184a90df21f22025c10f001e0d640d784a903c6003c1a283cd0096130c31285ed093a11c486a844f0b8618f41058ddd13a9113e00783450952279c214844e88e3130c31285ed09c6113c231c5c3041637744bb444f8df2279a025c79700961e721e6c00f079a0d441ab8aa8879b003c1ab8359068a078c0878a310952135c1e6844f0c7a3d7c7e3838914d23e6c790444fa0362b321e6c4e30df227ca1dcc42b0df10a9637583410dad07a634583410d0d078e08781e903c6003c19882a50772399c72b873487733be415dc491090e0caa152c4bf001e0cc4066860e83d312a425f800f06620334087901b0e45078e087800f06a212fc19880cd039b408c558411986a22782066c3a701623d42029c9e521c2272a025cbf1178d003e007896d001e1cf402580cd001e440c871404b801e12fc0e480cd0096014c08c84a9098218bc2c88e751e5e225a08cc8a1095213043178591097e206c08c81dd039a3aac43140538096033425484c10c5e164400788a100a604648378983121207a208cc7fd10e6206c0bc8fca80a712fc0e4800f09521304312862f0b2203340258053034e228421e887505762db43e984e113f205d44854053834e014c08c886911f6260c0ee89b68233078c50888cb132607744c1405390a623644c181dd1339012e087800f019a012c029811883bf10bc58b411f90d210bc439411990ea12a4260862f0b222c9c0be8a9080a7012c00780cd0952130425f81c903a2014c08c89b7001e2774039844503a21394271862516fa082c6f69108823312fc0e4800f0096014c06681d1136e003c25484c10c4a046450891068233003c4ee404b801e12fc0e4843f079a012c08c8b17086a2a0c03981df16122d7c16a8af28233012c22784bf0392003c1e6843f08ba0334254811f00e6077c08c8b0883bf003c55d411f89521304313849d054a047c5398f0b15d1047e25484c10c5e164431685e50c4a078c5088a6b0cca198c75583b9072607b41de81df055a3a4408f42a5893a29447858a9a83c7214c5088846809712fc00780cd0096078c15284351505113e25f81c9001e0f3406684a90982189427181d1054a44221e6cef90577396c5dd42a58952130431285ed097e072424281e2839b10ec5b680e722222f020d3c6c90ee104664b1847f16bd033600789fe809702c4818903e801f003c360800f00960aec15284c70c5e16440668811023205d47fd878082331d5c8008888819b0a94263862f0b22003c02582bb097e07240d380cd1cea003c02582bb054a26948798ea0819b10ec2638625134a135c3f9842d019a073408c41a7898e18bc2c88887034e0f340ba82491ff61dfa1e6d00711050aee025800f097e072415284c70c5e164440883cd031a0aec73a8889173e05f47918015110a10044408057009a309215dc811079a360426b87710576131c3178591111205f443e81ec879b12fc1e6866f110d0f3625f866f09ae1dc444682bb83ae092449c8e9a854b003c4904249885a401a111c17d12e1069e803880c823320243d58746819b202c88987468097043c007804a80a74324853404b898e18942f68ec112c9003e25484c10c5e1644029800f009611c436a80cd0d260764604869c819b12a4260862f0b221a6c73a86b08097003c02580cd08e212a4260862f0b2204640be8ffb1dc61dba08cc4a9098218bc2c88ee5100103360258427001e160c02984a9098218942be8471019a10843d28b6920d103360c684a9098218b42a38627097e072424e80f30232069c20c80cd02ee356402d8c25009a2742066c89f16b2013406688a4834f135c3a587f7115e0e444134119873e12a4260862b0bfa0db411690e117221e2c2008cf905a2069c4f4404b80a612a4260862f0b2211c40258b5d023107de1e78f948233169c73a88988097003c02984710c16160c25484c10c5a151c26b87a11162444c4fa893f105a12fc0e4804b139e013446b89eb019b02e4066404b873e0db48708a3c801f160c25484c10c5e1644007804b0232043c77286b48233003c36a404b801e014c3a0400f8b06014c25484c10c5e1644315850f0bfa12fc0e4800f03ee109c238818d044605f475184631ab2113c02584011dca0464460404b883219e4125826d04ce30946aa8d5300960a92111c471001e12a426086250afa200476d882083ef003c02984711365003e11187f90b06014c25484c10c56143c2fe8625097e0724238818d1162280c4188ea30d9e1fec20c800f02ee274408ccb9f009a005402b8c24801f0c5426b84bf0392127432588a30c9a227c5cf82bb009a006400a81f700ae14bc61a88a705c2092416a84c5031e1674050809d02320f3400747fb86ce10046ac817711591b3e25f86cf08020dec41246cf93d222b405c817719e1) (ReplayFast.packedGroup 6 0xf5473986171ea516e627d81c703ea062408784148ae7125c10443d5892e0f4c1ea85499dea068a230d08f21fe12e404a40cb81de032a0efc0b912d1072e0bb8d0a819718140e581c1038e11840ef85b90ae6032c3a187f10bd221ea0efc605144a1eb450d86e5125239ec04f8f6a81971cac3ee886503be39ec04f804d0b7e152406545b98f861c1c5538a93128221541628fec8ae71c5456887cb0bd2216a230c60510ee290439f87ed15ba2af4026809f1eda39ea0e5c4610396291423081cb06ee18146c782c51619072e302837709f6072a230cb2b0c0a0ddc27d84d5091a12c40d186631485077e39580b912b505ee6bc824d1865014e4ff84611652071c20384fb191a077c198840d09aa122c24381c51e2e15cc2bc873d15b60cfc0bd839f17222d4402984468ae715cc39e833915b5077e0e384fb191a077c0e28cf90e7a25b405c8ada83bf2c9c3f581c709f632341b8840d1576077c2ec8adb05a616e44df45d9813e1cf22b9c93d0ae6298c67645b98736136c0ea85b88ae724f44298117156515161288d2688c327fc2308b290662071c27d8de509aa288c258841509aa12340d180b309160f9c08790bd0a9a01ec294c2790f060a14506446193fe010459441e981a215ca020cb2709f6071c02081cb89aa12c422a8d951e1a10541f3854d179d010651f81c709f607a4020908f213a064c02d82fb01560c1429784f507ca084c20a417b8e4e255c57f88631d6a2b3a020c1c709f607a4082864d039605ec0208b09072e1faa0bdc761085e05ec733852915a901063268b0903d215140a081c709f6041432682c500b60ef42ef85e31b2233dc61c85cf0a1e01042308467057202240b290630cd601345ec4545838e19347db899116120b145df8f428397071c27d81e9020a1934087805b0a5e072c2a283890bb220aa0e5c425039629fa2a2c99100b61a045e18b65177a2cf418e8713009a21620f4c64d038e07a433287031546286442982c5077a17842a28e1f013601a2332c64d0cca043c51f84a103d22644340843311e21da435788971bd223aa340cfb71e862c22332ca3f0c9a199457c88690e621f8c2f4c2c5009a027c7f385e9019d19960f4842f1f6e19944df81d50fd51996250861b0be208541ed84811959193627d81c70c9a135424684b1034628fc331cd851c9e105461d83e71da919360e3815706de192c3268703127a28645318853009a016c605464d8e7a1fac4df855315e5192e25a8e728c17027c153c3c71d6d042611883a508820a9c01a8aa1021201d22d3c7c507222a722cec39f20860c4a2c1c6b5068a23a22becad7068a1cd22bdc35906821c3a238ca59068a1bc2231c463073a0e3c3b144638ebe0e44461413f8ea60e4442f40fb9d0e39ac63480fb027e422a227c20b13610a960ba8d0a8467232c46c88e514be22f20f4c7c107260e6c3ed41cd9c56026c509419595c60e443ec40cd9912014e083902e809706540d1400f80961cf4025800f06a22aec029800f06ae0d640258b09147e170c105839f0c7a420c8708a8316423d5c58b4053801e0d1456d804b80961b04025800f06a2250c066800f06ae0d641a2804b0662014c0f48233039a0e7c870892a839b31d426b877d10de24bc0ec842b039908ce1ac834509ae1de449181d9128a0e4420586bf084e40a20f4c91b123224740d7c39f21c1014e066800f06ae0d641a2804b066224840d780531256170c105849d0c7a420c7e484c3178e18943bf90211261014e26b89530efa014c21481d90712073671f84a5131e25520d7c3450ef206bc1c88944835f076435d842909ae40a2066c00f06a20334025894280a7254c4a389270852420c790903912a9012e0d780530096135c0e687090d6a075c216904d1f8d073636a81af80a6012c00783510952130c312857d20d1014e02584a909ae003c198849d00a6073422784630466130c312862703d231d415281af1f8d0a96216842b0d4507a625484c30c4a08cc198849d08e207a486a82a5090b42f41188fef215911c611984d7066238941168471085a3f1c1c4830b1fde2dca238c4a90986189411984d7093a1a0435386a921aa0cf41c886a30d563f1c6e484270e75118e2278053009612a426b869f0d0a442c21687d10da1113e3fa81cc87e30cc4525423383b2075c34041cd80a607320d7c1af21aa0e4437641af8d1a3c2c34440cd801e0cc425f80cc80a7012c25484d7001e0cc425f834506b20d5c0d7805316ba08cc1cf83f118ea438445b8bb31fd21e9c71f43f1801e014c5ae9003001e012c1a2835906ae06bc0298b5d04660cc41e6d0df045a3fbc5c8423389ae0cc44d18c75118a261c11690e114de0e247e381d903ae1d92029c1af001e0d5c1ac8345009612a426b833100a60e7c11990e113a108ce25484bf093a22944e389e3081627ac2618627019a1e5c1c888ae80a7135c4548053085a0e241d383f11c7d06be0078359009612a426b8331097e127426186250bda033411983cd0b86082c6ee81af115618f47b287510bcd0f3600784a9079a130c31283450096408c2be88e2846712fc0078331019a12a41e684c30c4a0d5c1ac8345009612742278233117628ca119c4d70c7a3d9423188ab14d208ca231c4a90986189426b8bc704163c841c48c6b1f8e07643b2444f89ae003c470884f0f8e)) (q (ReplayFast.packedGroup 6 0xb342368e3d16610bf620b84ed074a0bf420e901e81ff004c0e381c11d66000c00981a1038e05ec27f81c10ae20c4465a849105ba38dc27a827b1cb20c0408a8f69075e21ec07f8742875f329426083f70c4a18ac2f6855f025e01342dc4301892a122c18040ff809a0ebc540893314b602e407f45b98e6a1ad481a86f68ae3004c00181c7073e0df43c1441d9c221ef20bdc01302f6071c085841a87ef130431285ed07ed05ee009841d02f5144e37186d705861b7220ec1c71a9d0fde43688752096212a1eacc41049a310a191cdc1163d05ee00981a1038e000c20d811102f637041be830e8027153400942ff807a07fc2a442bd8bc215c2112c2bd0e520afc377410987ee307207fc3230f6e26544678a65026603446744013821203fc0018013073e1404112803d05fe1aac661901e85ff0c1c2dc81a309263992112c0130a02089430b80ff00060e7c17f8b910916124424a84d5172a1404732830188d243ba17fc0ff0026000c112836f015e3acc1cf843b221901ee680864d00f5089607f8003002604248478225060e330c1f3901e844b000c0c980ff00260e7c28082251cca0ff4243828597aa06da112c0130212140400182251722122c5ef42258006004c1b781090413427c340841681ff000c104803d0d5604240018013041200f41128b490226067c18080ff1bd508961cf83070346124c833804b16a2089422342098006004c1048b910916140426a839f09223b245a842098006004c1b78109073e1aa4719841b07b20f9420c8b5107d62ccc59b88030c522cd203dcc131821004e001801306fa01ec1f382850156377c001801306fa169459c807b07c60f9c14283d509fe399417f8e3704f2082211fc783047d01ee1ea800309fe004c1be85a5167238dc084904700f600f411c407b8026105c084800306fa0a14059859b0d021552009c3d509fe0424001801309aa10242458487091a411c74481a3016608e403d8f05061609ec3c181530839004e1ea81090812000c2dc84c90a26054c59d80130812411c59d8e8904f6044c05980350d52396420ec41d08da183220ec41d197228322f1c3ed1415004e0098df105f62d22289c4090b7202ba1eac3d50832144c34683e70d4d16962f185a48d57042c11285488d1b144c35187830b4a08fa2dcc03d060e2d22289c37d07ab16e400141098212043c3ad84148213000c08483d50eb60434083854903fe37045c8836f19e50f560848003020e04342a481ff0a2606141ea45138006041c086854903fe3704346851304f11526833854887ab041c1ea908f0346048c86843d582b6041c0868dc107aa043c0cf8deb06fa0c145cc8b3516662cdc1268153167504263ad8108857b0af416286f48d5339b4188410982121aa428081f48d530424346810f0d4f106c351c4fb1d711a361be84fb03e9178e7e185e2850b39b4187410982b606140878003083613ec25884d502120c1c18181a309262e62084ce71030a043c14f90a7050a0424507468b98a22fd41448c5e8b5334e40628cec8ae336147688c3a87ef34cc12a8d3680a7181402942f580722a92172cc531dde316a11fc1531b2508ce5e78eb2830700ec11d40038a9a000c11f82f504660fdc0e08183087610f411a85548307000c0c18efd05ca116a294c52902563342294cccd018233ba172c00303063bf41fb819d047e0bd41198b6316720ff47088e2d208e0b92244c2350f050fde00184ff030607d2119c4ff038e08ca17ac23f0306000c087810d09122d8c20b8b390f7a0fdc1f982f50a52067431b85558f063aca294c4ff03e91226001818309fe071c0fa423f81de0dda0c1c00309fe06140f7846f0b5206d40c1823316c62ce476986c1190200e400b811307fa0f8c25e8aa48467102426a848d2019060e1bd837708120efc8068493047d013e00f816f02c2013a0b7cd651ad103de6108d4104b6350a05ac3e701ed014e1ba883c809f022409581830ae2013a020cd7519f606a469d40038a9a05bc020800314462ce40f380b50836043c7bd805314fe252c5118fb7098e3a6c31285b70f1a08ca230c9911ecd0bd60e08460816b010400181c709f61354245848d0912068c6f58039016a043c1f380191c660bd429440418006079c198804106f503de80e823a8007153400140cb8032005405a40038006070406590a7097e0dec5b18b3907ce0f94087816f1ef62d441c48ca5097e2d8c26086250b6e189c53f837b09ae1e0c24e85090eba03dc3c289850aaa1b0a0b7c0cb214e043c1f384bf06f61e0c25f8b63098e189424e88bf1465000e34580cb214e044408584bf08320f3c1bd8b63167211840918457000602d400c827d02dd1a2e06590a70d13043c0c4468183263dc2335d08b03fe042c11d4153945a054c518401f8042007c040466597da2fcc1268bee8cc730a41268c2a8c9b096c1288d0882f70e7c0d083e5062212445a84109819616e42a6841b02120f9c0bd85e9966e2ccc1268b3482f70e7c2808ac8815f02bc0bd8ebb1871012e18382210095042608485e38bc60d5419d87148bc71cac1a18ad08bc3178461c82531869178612b8ece8213178c0e0854d06fa178420d85e9034204222f4cdbb1e06317a2f1c37d0a9a3c0c61d45e18e7e2b744b78877017238222ecc3e70f0516fe7868a428b73071c2dc84b108ae) (ReplayFast.packedGroup 6 0xeea2b8cd99187e095c6ce40ef81de10bc356424f84ba093c620455583a6075c4bf450d9136074445943f3893215ca1dbc3f30a1a2c62175c61b076e32b42f882ea8a9726d44fb81dd12b9151655f8f35157508fe11f8b048a8707643b6450d885e10d454244979f8e259220ecf871ae50fde0ed81d70f450fce218842f14ed0f8e6e08ab882db05b421884350e650f5624f850c877731141288da0875f1bf46cb432385aa3752180caff06922aca17ece7915d50bd61a88a46817702ec3a1426384c610cc218842f118d098e13188fd087229d2131c435086e233211fcaef075a2b62110c0ef0d6106ee5868af7075a2b82082c34506ae295a077c433086e1cca001c54d0005012e2cd81ba802f041c0868912800703ac00140138c7233d2001c0ef002614bc0098003009613ec2598105002e423c84e8f3d1549005e0258013002e1d6c00184b3081213ec082822082a700f405a40178026012c27d8017021e08fa00bc4150026000c02584fb020a098c17a81a3002e04340a942f58006185c22b90e484c713ec11fc18903e907de0c9900c82df355c1dd878e8097012c83d80028097012c0b783a51e9e10620b7c3a51e9e000c20d8b7b033e07da025c013000608fc847909d032612ec02584fb020a2a940dd83f517a9012e0258419000608fc84e908f009605bc0c982f4847f08fc27d8013009607d427d8003020a098c0ad82fc84c7000c27d810504c610541f282fd87562e62131c4fb0c2e12cc08283ff201a125c2b283fa847f012c20c82630026000c25b823f0346126417e423f80060c041e78039033e042c11f43018096106a131c04b0832004c131861700960c040d180030836043c2b290e48603000c025819f05eb07dc20d426380260bd40d1848d0932098c17ec9df00050bd60258419000612dc131804b08360f3c17a42638096098c009800305b6106c1f3854b0621098e0cf80ab0166000c0258d890831013e0c981b88097012c00980030966102427f8105009e0614110c99b201905be1bf8a4e8097013c0098185009613fc001837f065240341d58e648097004c00182db00963b5c0d1404b800613fc05980ab05b60cbc193848d060a3994025404f89fe004c0fa4047808e013c12e825f1ac5013e61682591851011e0b78c2e8027011c078804f0026011c0e3800304c60dfc0588491216208845b0848f090e3bda131ce131dd62ce2027cdd90027004c02383a91e9e071c001804f0026011c1d48f4f04c5004e023801305fa071c001804f833a0444085804f08310bf60e380e68027004c131c1c70835004e023801305fa13fc766901e8027011c00981c7000607bc078837e83df0b6c2a1404783de011a0bdc1db00ce3fe20a9c4b704c60cba023c003008e1244243832e808f000c0ce804707ca042c08881c7009e05ea023c1c70382011c75990b70bd1011e02381c7083613fc0018dc91c6e41ea023c0ef008d03de07b83d504a2096c6cf40f79b3630fc12a8d98809f0f3c11f4047833a071c001815306fe3bac59c80470222042c1f183e5047e05ea023cb3902a606840ce81c70382000c20b841b08ba011c083810d0f7a0fcc11f4047846a185c0f390471ed209dc0278eb301ee011c095816e82a706840ce81c70006054c088810b07c60f9c1f28aa109da3e540bdc41908b63bf20a9c00305b606840ce81c7082e106c25b815316de0c441598c6c82a713cc2768e111df9013e610868b180e3cec3ba86b9013e24b2023c15301ee0c040278047018205ec40343018d163cec403423f94920b8400e42339806337c1288ce084130ad41568c56837b096c12a8d6083673004602417b98f62e9c66e40ff84b61512072c429084e21aa029c0190475012e20b8dd91b11000e2a6800301e2000c02984fb038e012c1bb83a701623afc0d1849309ea06f40744053800603fc025c00300a6071c27d84d5090e12340d1804b07ca03945cc404b80a6071c351804b0829054e6868ba31829014e029804b1a9d014e0018f2501e228bc11f81f100063c940788a2f1672014c77487830096000c79280f1145e014c08781a102f6054c6328d0f0182339a0bdc6d70dc61b9436e869903661a820b3c1c1213e1a02029c41b009708240b3840900a6000c104816702f60bf40e380b10096068c80f849321ad082602980030466082217ec3a7075208d2119c4ff038e13542048487091a3fcc0d180b10469082602984ff00060824073823301620bf418642338006039c02984ff16c608d459c863e8413014c00183a70752039c11a405380a6000c0b381c71d7e05ee078837682cf000c07fc0f106f9014e27f816701fe000c75f80f10c0a2ce427a846f1d9a3d643c1817b0806386c78b805282f71e0c1048eb282cf000c0e081c701ce155207fc003074e0e8c1bb80ff0006102407340ff8026000c1d383a30c0a13fc07f8e1d0346123426a823281ff039400140138f06071c0e08eb2800715340bd84ff0026071c00181a102ce03fc19885a5073e3c3c18982fd89220b7401e8e370471059e08583e702220c8a07fc013033a06840bd84ff038e000c07f803d05fa059c0838ecd1b820acc1108d7a85673a9408d41678006004c0e3817b01fe00f420b84ff1c5a407c2cd8f051dfe09fc71b82b315da2cbc5bc8b3902ce0df41d98b35166e121c22e82ab07f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17b42e08450830313fc21e82271dbd05fe1ec8089020205fc306833d207a07a20bfc00307523d3c72a8b390772411c6db4101811203c4080817f021a041c001808903e243241d380b11b822a8480a820b194a2f2426186250bda06047ce41f18726040426386250bda3b0419e4181886a2a1a0bfc08901e20404044817f0dea0f64131833d1cae3df20bfc08902020f641318edd07921bd419e4101897e022417480f1030218942f6800309ba04041988705066610bc0bf84e903e2041c086830112260ca41704101800604040bf81f383e2041c08689130032446a0bfc4450752376c5c683b906550406078800309ba01cc22281410752079c06b8379020231f459c84f503e207cc65b8c3b1ab205fc6b944dd875202c453043938e4e3cfa080c4450752000c1bc8c7d167213d40f981f11d0e04041ba42e9811203c4174429190e20a4441042e98302188c312808900060e4c19882e908c3089c79242e9897e1a947be8353095206447a58fb707de0ba44f743938302188c2e086250bda000c1c9863d08a33b0456d873d12da2c246fd8af28727060431283ef07261184228888c88c317b47608f4b137d1146254901912150e4e1c989ef049223da1f7c5ed1d822aea180cb9d1d820c020c0c4c7098612a40c0417f82c605fa1dcc2671cd50d4e36286c913310cf63a88a8283d324d47a28942830325747be8353067a24ac31e894c82cb10dc1ea40898112003a064c1c90a9102260448003019211e42548ca50f0218f43bb894302ca3df426386250b6e0bcc04f86c082cb12a4652863d12861b0448b8dfd06a2154a064c4c30c4a17b4760808902ca000c0c083a5044e18f465a809b12da1cf40648ada83031fac55d8af31e6e1cf20b2c18103d2406c0b241e988ee11d4254888d12ba1e042fb8437072e0f520b2c181000602240f4863d15a605944c887eb161231dc593416583d2060400180890c7a2b4c27f8e37126e26fc3f5816508c107a64c8818103d20ee43c38e3f0f9e1f145468aa88773137427085e083d3130c31285b70bda060400184bf07b21eec202870303d20ade21b871283d31a943b788ed1c061ad20c0c0030a02060426b84291c8e406c23c84a90f0217dc4a18fcd0d810606001850112161fac6d7843703b61e1c0c08e471575060684c873c82cb10a421b81e911d504fe09f83971f45022600783b90112138c3ba40898e2a1df421784290006079c3b681410772212c49a874b095210142618a7d0c56045c1e3855f0bfa0fbc096812f0d66059404482b708a215b40c0476d87721c543b687950f151db61dc87710ef21db41ec82630e2a1df23b8c3b90e2a1dc43c5d0f90ef91dc62718f730ee10ee61dc800e8f0b27f40ec87e88efb3e44389477b88421c4a3a9c1db07a90ee638a83b90ea61df423b83c909861cf43bd8b268ea725743a98b088efb10d47798edd09520d5c360477b86ae1ae21dcc3b90ef3101400143b9886a3dcc7e483b916411dd649a84a91ba60f2454147158e2a24d4254901b15051dc646481db0f651db63dc81db11a11c5638a800e8b3b0db42ce47158e2a12a400184351de6130c1e486250bda0f8410b87b50e262644083810d07c62aea38ac003086a267c38985f7020e04341f1871485c300641704769842e41b237fd0cf1d35197e24e85890b16197c2f346f1873a1c4a374c6f10dfe083c36f45718dd215c23b2c2dd1f251d8e6398d7a8ec3075470c475f833e404a3aec339132d037e1c880de8bb705c42ed4757949628da147c399051d1d4e1e48f96829b05dc0a64751961231e455d474b886a10bc54346bb8d761d02389c7870e251d1e10b821114391cfe0e989008e771cec1a283410dcd1cee7d4871685230a4443a42f5948e0bd419b86ea8e67099c1e1472b822e2ada394c9a90582090487b465f88ea197a393c34920491abe357888c8e2b1e044a186c11e920d4423b8fe08e1f1c3c86587908e271a2c71f470f83a607543b74703956e1c0c558470785e62682381cf1d11bd1aee1a28ade823f1aec41740e581ca047a100c20121d91be60ec8ea88d772434500890d0d75051e0bb81468a2710cc28943d79be20f5a117c0b1196a08bc10f8bb08deb02c4376c3a70dcb41540744159806a0562362c3570d891b7642080028da3112c13989608c9b193474d46cf9eba2c52326c64d1c7d1b261a886c68d7f29ec21a8b0e8bef17dc0e989ae8d7705dc45946b98c5a179462646afa1663dd475141ad9d7a06b42f546ab8496000a354c1dd10891a9e10b8df28a9304340838548870f06544a9894f070e2522304c42d0c1106b670681ac8cc703440e7451382ee11ea0cac77b03290eee28987a303aa25fa110c3bb044106f66b381bd0cc505ae1c8816a8d430d8c16d90c3061d144e0ec81d10f1d089611285128d1b10dc3af457b897e15ec510411982321b52345c47707a9169e1e383ee8ae7169c1cd85728d030e6c1c888d28c9b1294254893a84432bec21988ee81df03bc1104543893a0d4416a8ec287ef0fdc45983f70a8518fe21e8639844e424a314c2171e9a3a12306c6f70e1231e439645e18986189471f8f8b085e243a2dcc3991f091696039821d12d515ce1c687d68aab2b843a180b912e514362aa850c8ae31b647fa86de8307032c0c143bb886e10bc47940b381660f8a127c571049e) (q (ReplayFast.packedGroup 6 0xf1c3ac85f901a6169a2fec0c119d917de1568d3a8bb316c464e45ab84fe3a92285cc1d091f385c28b8e390a2a34ca154c2691a71050e1548d348063092c69b81091a6609340188d30827705040a1813b1a55001e155808b059216cc722851b000d12260bb8dbc87f3101c00143db9fba0f6a196c3a7016232d2146cbad1bc10a1e72f81c1036905862d58002816b38840f490f4800b13f41e180b5059e00142018e1b000627441d187af107a24ac5168a3b0cc62632002c2cf016a0014522415f895a25ca05ac4fd1c62330c12580b50a9a058205ac24b09fa38c42a6810f022202d43c1400589fa38c46618287000a13f41e183a31c6211b40af800308160a3404490ce851b13f4145c1c103e9057e66184fd07860e8c23684f31c76057c1c48fb708420a2c14682cf880a116a146ca391eaa28fa145c49d08160ff42bf88b71659001623684fd198638c40028287849615342ec816184961222002c4fd198638c4143840b000a212c436885718962182002c0051caa0a3427e83c30746330c0028f6108ba0ecc1ba81a102c22d2c1968cc309fa0f0c1d18f61076611740b08b4b06ea06841fc4161985e2fd4632816118410a1e27e83c30746330c0028f611c6211741d980030a9a131c312862b0b6e157c143828d051630bc0978bf518ca0586042816100860174156850b059d0a2e27e83c30746330c2a6828d1ec20a2c0d0845d07662d2c247832d825632bc1968d6a891f330c27e83c307463d845a5854d051a0a2c0d0845d07660fe66a28c9f065b0ab416785b30a3614a4041428d9a8635a40958c5e850f3f0441988350e9a20e44118f471dda0a1c1468cbe85173f046c78cb706ea20cc3a6882305163d1a170c3e70469049e1cb83bc824742bc480401b802a0164091811b002a006400d832d0bd1048e00a80590036049c0918457091e121c59f83fb0b7d049e2f182e11d66100c495801500b2006c0938f2915d90b862048a2b01ce1eb417083f88bc7000c00743f987f2194a2f0c4331fbd16060e180fc803f095400f457f8986129451d401f803e014205dc393017513a652e8a7d126a3ad4425446b800607221fcc40b0a990ace277858080af07a425c805681530e9c01b8d4880af02c402b83a70dca02c40f4819300ae041c2fb810d1b82082c81983310566126c1e283f880af015c24a83c51fe202a41988ef104160fe66e884c680af11ac5b083d903d217841fc805718d2044a1fcc46b0afe07a202bc43d16c211741f584e90bc6397c20283f908e6015c5978b370a5e2cfc030861d0bfa39ac5e945fd966a01145f28b3b1006021c2ed45e387b20fec05f846d04fa3a1c82345e1803636dc0cc446b83d210f47d38dc1024212446eb846b2015132e1e384370ea50bf617e8ad6866b08b42f7424186da31c211cc03502ba044a0b6c16d0d3e05f40ba86b082db05dc0ba86d281fb000c0e484d3000603f4249848f0922072412084b10472409c0b642399c9e26f430e8b3516720c6c4d4416d8a9a187459c82c11d1e0d3c87440fd8006072412083ff0342000c0e480fd02da0e9c26784d309ea40cc79282dd007a08e414d80e882db000c0e48241096206745d780030392134c0d080030a9a05b20adc15b031903f600181c909a6000c07980030392133c7188003039209041ff854d034203f48238f8102db1e0c16086950dcd03f600181c904820ffc0ce854d08060684258810d00a618dc0018783046a3f0487382c10ce60cd430680fd0d2a1b8c0b686b70d0e1aa436143359f821b344e689cf138a1e4c4e3842f0eb9090600182410a9a18743948b348483000c0e485fd09ee06841208ff3066a2e0c37643358006072426985fd000607241208ff3066a08d42a6878300060cd416085fd039209047f982350a9a3c5c26586050bc236746228d3f1b4204ac6ae815908da32ec6d18da50512178a265c4f720890c3600180f28483000c0e484d3033a000c0e485fd066a09041868e89214218c42658ba0861b08d46e480f284830684001824118fe03ca120c00301e606842a680030bfa0cd46e482410582439c18686958d2a33fa186cfc10dbe1b64370830d0dad1a565ff80c701863032306c8350d32201441b831f01720ce468345fd866a10522fbc3a71969014e27c8dca80230044029433587ce000c0e484d300060724204854d0f0611540d081110216093c2df80030669093e6e0830e8483093c29a8e8f21ee43a44d48241013e0d3c671433585820cd46d245e18d3220144118815142e20da1d7c45503760eba0cdce1d0072066c2e845b987523d3a2b6c69b0d2a05e434b404f896a013a2a9c4b505090f4622a8b3e85cb0b94630419b87a212ec0cd81b885cb0b9412a825b1b5513762198dc31fbd0a46400829110f10a8e19682a288ff10145ea41b78976064c0db447d85aa0a3a228c4db11390bae24f82ea850b064c142404b83263874056804a84673fcc11a41b3846606ca19ec2d50b710c3624f83990d4d0bae175847d08fe39a41ed43019512085c56042e98e8e36fa170c0d11315098e1d2829c845701c4115896a83e30f641ef83e1078e10bc35f41e98202003a0bfc3a900de3cc2080c08901e2040427f8003011205fc19881e9074e02c40c0830d07021bd4248815c83d30e4c0bfc003011205fc1d380b1202a329426086250c46) (ReplayFast.packedGroup 6 0xe9c117416d871e05b20a4c1d7029100a60d281e88043008401441fd893e1a9a0f2c4d90a8507861a88b688333135c3044171866e14fa0b6c42b1fa50526219814882d30e64314415f807a19aa0acc3730005006e00d8f2682a30f9c2f7414f9606256a0a1c5b7039904ee74f8df90502186208ec231074a37048384109886618ea076c2271c8e38cc15940db99aa21e206cc16d0ad9035678b805881a7134c6124029804a00a45f640bd84523e92059cb3b1e9d028e1e486188127089c058859b1a9a3bc2048c1991de9022e6f685b104dd01b6204866e8087027c46a40058812102c00283a101ce043c036400580ee10ec27e8043077e0014239810f030d010e02183fd09fa10ec043c45b08e5010e205854d07ce0ff427e845d076638ec2368bd502b239940a88b33166e2cbc4018aed0512156c030808700860b32041d11f186101de205800280db0f9c725901080d7033408380b280b3045c003405192e225a4225896c808b30f40958d5a807f41cc61e403b9e2e001a019c44b02fa1132018cfb911e210cc583402b8aae36b2013c4a502bd008e42b872b1285007e1a58e8e800f34cc6768023003e34d46998ced000e00c40fe4007800e332c04780270b4215040154023863a34ea006c257063601440068516803f34dc6998ced008a009c0118d31003e307470b85170a7600ae7738d3a803f007c2ec40238066007c64e803f005634ec69c8007199634cc18b802300ee09fc14b8d371a6214548669084804734ec69c8d33000e332c6888091003e327401380d7004600ec698403f9a7609c469b8c1d011600fa00fc0071996344406c801e807f34e469a80071996307401080271a6e097c02885171c7200fc6988da91a6500fe69c8d37076a307412f82ad004e001c665802100a214842da85ab0591007e0038ccb007e34dc0038ccb004a009c00f8d3900d6016460e8e7f010501665a0805880d7094c699401f80d6307469b8087000e332c0128065004e34cc73f801e80d709a402ccd371a6201ac2938539004e001c6658025014601160038ccb007f023c676403b852e2d340ff801717b900ce1338d3701a634cc12982a90211008e6d48fd70a6d001e6768d3b1a22001c69c80270b3e150428e806d004634c40138e171a6d008e69b8d33000e34e402c802704a6008c2d9851b006634d401d8c9d010601b201dc29701b5008e699803f008a001c69c8253055600ec01183b3005a307404582c904fe190a022c059019500ce0038d3904a6391401981fc807f0b9c69980071a72094c02c80230766009c5c980450126307401f85b30a361724041835f193a12fc06d83e7044e372420d403f800e34e4129803f029e3272049cd33000e34e4129803304d6289a022c007064d00fe02c8d3701b6001c69c80230766022c12f8092800f008c0168c1d0766009c5c98d33008a34dc08482ab011600fc6988307017a09fc00382c907d616cc28d8083193a0a6c1d083e71702105a05ec03f1a62022c02c80230766009c5a68237193a07fc0418d350a420a0c29640459a6634dc0168c1d0556011401fc05900460ecc013803f1c2e141c299409384fe0a5c0a182c880b303b4011c0231a75003671c853b0486003405e402399da008c69c83191a6e0ed401383270e1900fe13f828901b63272011cd37004600fc022c2671a6100fe0368027007e022c70b85170a7614c469d82ad19da344469790a901262d1408e81e10d8e0eb406a40238046009c0228d3100b2393c60e8377062a123c69b40599a72008c30280451a62009c18a8d371c9e142a022c059004601143028d3880b3008c1bb8045862a34cc02c8c1d008a15040138d11215233b202cc03b00b101160138e951a6d008e6998023062a34dc0228ced0276393c60e413b804e3a542a090a91a21008e0118d391a6e094c0228033144d01160118d391a6600cc69980451a62092c0118d391a6e0b9c013851502761682022c24b004634e469b82e7044e09ac60e8d33008a053e01980270106147409dc5cb06b60ed469d4033862e34ea011cd3705ce0c1c698813b006609fc011806d805a3072011c06d004e008c70b85190b2e0864699413b9a6e0c1c698806d01a7009c373403380660c1c6988d37004e0d8c3758289193a02c406d4033860e34c469b82e7004e0c54019824b1a6607e409d802d183a008c0698e1682770c1c6988289008900ce69983071a620c1469b824d0065034e75785188067009c5c986d706fa08941448c9d0066435c03c40459b063272013cd37008a009c2d88ced004e2e4c60e85a901820f046658d831b9638ca022c0270b6234cc09d8ced1a760c74688805f1a5e03cc1558045004e3074084808b0182332c6c18e330ed609fc3ad8d2d01a6058c69e8e4908b23914123413b804e038c665813b0bfa307209dc5b1004f009c698814f19da344469d8c9d1a66042418e813b1bce34d20a7c027168234c209dc28304e9009e013806d8496096c2a68c1c804f327472a80270bee307401f808700ba34bc09d814100da1494740814f02d104ee2fb8289010e04ec2da8d2f183a00fc02e81e502e2159469e413b859611740c440279caa307464e8d2d0276166472a8c1d1a5a3274013813b8512149c09d851e804f34b460e803f0512009c02e8e450bfa34cc0fc82ab048a086428a821b0956))) (q (ReplayFast.packedGroup 6 0x4364040407d80020e8c3724037812600041d18da7006e024c6d3800120be0e8c03f80e8801301f4004805d00c22fa465580a5194501fe1b980d700fa002402f80612172003409c8cc71a3234540528c16801b01f4004805f00c634a460d8cc9014a3492000d05f001a01fc00080e3052a326203fc00d016202b482f806300ba01841f4823504760a5414d813d194d0036006854d00be0174030807f192232545f38efb030e323c64b8c9304a204ac41e407f9b0600342a6905f00be018c843843d00fe0da42c080ff0532347207fc05f00ba32545f38c9301fe0b2a03fc43d210e038c02f805d193632545f38c9304ba0b2a006c373208500061b9802d1b0601f4000807f00be017464d8be7190603140068c9682b3056404540938cfe071c1fc864b025219e432a80590c9100ae2a984170056024c2ce88dd01e5024e015859d11ba154c59281e713762c440498b048057092c70e88dd050a121c2458553164a06941848307043e089c0bd84ff08fe2d9c72a8ecd000e0a1c02b8e831876352c65b846f06ea00aa0bdc2b70a9205ea15bc4fd1c6105ee0bd8a7c827f064c5bb40938fd20ecc0448093156e27f439284c70c4a423c2db809b198a2bba049c0890562223c0ea84db222610a4590406f897e04fc04981e9056e10dc0a0835f0c4a17b4037413f83d204fc21b814107b23dcc3f484b92056108449b8712812710dc0a080931f221c3c389435f898e0cc47098ad281270adc05883a702821b92037c3a707b202c407483e100de082c0498e0e856f3fdc21b81e906be423c04d82b703a60d4c2638edd0c4a12042db870686bf41dc15bcff7056d04fe06b808903b610dc0a083d90e260e5c0c9813f0382427c0448f731ee22c1209fc1db086e1c4c1cb8391027e128c261413f8c5e164409f8e750f3105ee0bd843506be0d840ed86f086c305ec3ef8435072a1dea1afc17b0ede10d41ce877a82f7240443689fb0fca05d473a900f02f50d161a8834510990d6e6678cf101823092193c361064d0d06079826985b609a425b832e84d3021c5a182b108d6021c5a1826901ce1062134c0b105b6021c1a09033216209a45a1852f05ea10421a0c0b116860ac40e489aa863b2c0408b8958810f420c0838337043e3bd480a84f109e61a8416d90b5045a0c7415883d7096607241a08185010d0d0619b821f045a0c7416d90b507ae12cc209433786c63954137431d86c6121c19242f589fe2e0a158c4bb20590a4613382e2848f3954297422f878e05920f8c4af15c1022e0e3808a838b0f9c5d741058a9a2ce2045c22f020a022c27d84d5090e1a8c6f281c503e2000c78b840d048e0a440788dcb00d60ac44488bcb0be616f417a80d5129a1e043608e7b12850bd642e869d1c2a215a148c4fb000610340f881051bca0714148886d102221744338bcb0bd6170434e8dfb10c10a4635181c51e2e0414148805912b90a46001840d0d46071478b8105056213ec26a86a3038a07c4082808b091637945e585f301aa17942de8f17000625345c289430af21b04274833f1899091e001840d03e2041435181c505222594408888d00a2091a148c003081a1a8c0e28f1703e204141588bcb0bd617fc02c829085db111c5a842b192ca016443641f1838a1a8c08289711e2e016443c41058d46041455b84fb0006103420784d5091a068c0e286a305da03c4158848b172201ac74b820b21820bd40f8895f0fc21cbc47c881714e107c60f885f50ad621c453e87e9120e05dc0bd42f592ce29ec3f38737102e2412176c6a3160a0ac435181c512d21ce405c833f19f10ac627d86a31bca2b62082c4fb0d46379456c86a30116000c20682b116222c1407887e9073604142f985bd1c2a1ce2158cb850b7617c458881059d822c82045c4fb09aa1234731405795a6015c198860f020a292c087870e80af0414002808b09ae015c39d86bb084e38fc200905a820b15f404581050c1e2b4c035873a820b0f2426b80570b0605942c1860f03d2075c0828f990e1d041636a834513d9022e39e834515b5015e02b833705da0e3c0458331063a04141a28a5c820b1bcc37584a705ea2f1a02bc08b06620c7417a8105063a022c19b82b11f5a0d641a083d909c212fc2e6871100ae106a19bc08b0662041418e83370562292c2bd433781160cc418e8a4b05da0e3c23842f584163c92176c2ed020a37f426186250bda3b0456383450e390bb6045831d07e22b141a2871a81171bec1c782f505da041419884bf14122d8c220822901150bb65458105206e0bb41c68dfd178d0c7618e83450d260e441a28720863b1f341c88aca820b24dc7e18ff7063a0cc419b834515860e3c2308104866f3fdc38c838f08c21bba18ec4bf07161c7a18dc9371f6e362c7e7842d1d36076c18bc7df0f9a0eb43eb43058b622d046f642cd859a2fec61742cd998214a2141c6850d061a44141868e859720f452181771fc904260e984db02110b261b283710b010ace26d81d11d250aa60ec86211ff50a5e0e88c08850705f4320408d91060404445404784963a2c2c08369008d02165a5808d010a2fca13ac49f0c3d09ae21a87688067109c01942479e3a39f42f0424389f20dbc26a8bdb0b0108de1b782370eae1d3a11bc84b073a1d54118c36f01620334054422f881e000a112c1c30aa508667cc86dc83ff) (q (ReplayFast.packedGroup 6 0x1d8a049c193012612e40dc4093832606e425a8ec480ff27ec40c89e0808f0dbc0454029808e2bdc0148a2d080e011c57b822500fe011c57b8029080e28b203fc86112a22bbc03f89f1008e2bdc0148a2d135a07740e890410aee162c2c3840f15e9011e0238029145a02542528aef012623b4037840115d5024e04a84a912a2382c23c804715ce00a4516810f010e2bac54e8ff701260d244f884c7211e39bc3124095812a029206bc10d1b8102560148a2d012a043c4768861005228b40bb840115de3c8c579404790c237f406b8af501ba27c40be84c30c4a159c023810f11da2bcc0a289ac814b130c31285ed014a2baa06ec0dd00fe254206ec0dd15d604440148a2d02160f8c54e886101ae2bd408788ed02ee37f484784c30382026c315855f0262002c7bd819b0e1605c456540d7800a011e06e8aea8053037c023824b005225440c9886115ee035c263862b0abe1c84026812f022a431c20b402981be2bac023802915ed037e430804715ee035c263862b0abe092c390804d0006043c4f8906511d9011e4308721009a1aac4f8804715ea05f406b824b0a9a062c0694047880621842ac804715d6218457780d7049608944a88117000627c401d854d012603f454e84b309a60b6c59c81031841011e12580030812043c02340d381a630ba06bc33104961c847c6835906862a7457b8acb09660c92049c09301ae2bda049c86101260b9c1ec80ff145a085407180df0fae28b4390804d09a615342978233186503fe207809281c7024c430821501be038c2dd85f107be0f1c2018aee81c70cc410a82f70e41037e27b84031c362bbc4a883c7022e0f7c2fa85610ab204ba06bc0dd15ce0d2406b84c681bb37f426180d78c4a17b4052cec115e5024e1738af501262bdc43080a509ca3fdc6fe84c30c5e02fe2c88c08814b2bd4430817d01262bdc21780bf14ce02943eb81d90cbe3fea05fc09315ee31e410b84a3178e2bca052caf510c205f40498af7085e1c841a884c718b218bc10585911cd63b8c47640939f6e2bd4430817d085e024c05287d681272bd44308af3079205f4049842f05ce02fc7fb84f9135a342c4768dcb07b6002c7f540bf95e63d540e889ac816f05f413a8fb4814b076485585891ff5024e5338f8315ea10bc0498a2d10c205f485f86131f1a3a42023c04711d9024e57a886102fa299c10b8f07080e14aa023c9f10282063457a80470866075c430817503da162404980f303ae21840ba804703da16242f68433014a2a747fb84a1015b3edc2f340a581620b241d383131496082c1f08aea81272eac5d485e701e6069c7fb404790c205d4049886102ea070c4a8804715de00cc57940478e4210cc4308407145a0ffc0268aeb026215742f6854d07c2082c02340938e4213e4430815701262bbc258840709aa28b4026854d01a5024e1f5855315961c844a880b919e101fe43081a500fe2bdc1fc807d022e2bba03fc00310c206940808aeb021e23b403f8093012b102c57a409382ee39dc859407f834a0404575800310c2045c2008aee80fb071c1fc803a80f301e415c82ad1b6901e66d982af1b71018e1c884d9010e01840688063163a06ec24f839f06da42540668b2b013610bc06e8b711409018e06880d700c22e2c5c48063163a03cc88080cd1656026c132406381a2348404381c10aaa33aa030c06301563c4c0304063845a04440858aa1016e093a030c22d066e102c200822d1cba06841d7405f894218ca02ec1d309b900de0eb822e801b0d443654001800219ea004c20b06590006004867b0002017c00686030c0e189c2ea84c3098e19dc23c84a500ae19e401b86671b8e19c201bc3310002100463a8661069a19a2006c001001a018c02e806100f2109c33b842308ee130c3128567029200da03cc67d00f219e41fe867680f3018c03083cb084619dc2168037821e1942006c00d006e01f432c4037800242cc32a400d8cb2003401b800100f201f602f806103820a1c6894079820219da01bc0770cf9003632c800d0002040401b400d8c4a159c00686590c4a17b401b842f0c022d4c3278b7900be018c84e81c1211e041c5ce83dd0cf20f1468e84b9012a081400e40378c4a159c33b810f0ca2003602e8061086600340a581d30c8d003602e8061028d00267608b8716a50006000809300be018c02e86710c8a19640ec80090cd20b5406f40098cfe000432280930cb20764338805f00c601745ed866d05b2037a000c67f0126000400681c30012017c0318d1c801b195c004865900be018c32a81dd1a4500260048e5900be018468d867500be018468280091a2e2de41da8d19001a418414c8079002a09da006c05f00c2134468940098012326405f8d0500132de4039800909ee2e0c7fb805f00c6017433886670cd22d3c2e985ad006e0a4c10b800c806f10d4006c10f0ced002633a807300be018c02e866700122d0c33e86710cd22b945ab8b4e8013017c031805d0cfa19c43368ae516ae0e12000c4f9074600045bc815d09f22de486d83a31dc20024645856f09f201740308ea5194632a41e1824d06e6197432d400996f2055482f400196f213e406b809320be000401b807d1dd201fc72c800905323a9c14d800c8013035c02e80810a9a322c5e8800880ff3f5402e806106d215342c08b491cb200d45f48c851942) (ReplayFast.packedGroup 6 0x18e4042829f09d6104c102827c829702c47144149844e0e9418983110916124424a849905f210f422b414785d200da0a2c0af006d04fe1aa8036827b082c108859d006d03f601080fc8277023c01041399fba0f8209bc2bf006d04be10a803681db03b4120412d822e01f204bc18509fe0a2a00ec107213a025c00e812d0382423c0c98247179904b608781c10eb604b204bc10f0c960704847909d0032025c72a852f0eb604bc83a8412825f38041fa907e825b192c20941258d1a1ec2090c20d14f23b045414119834a003a08ac0610041040e203802081ff096401b40e7842e0baa06ece2112f1023e1dc8cc2806f04543d7800313a200dc06e808f0806290c0818a3901fe13e4073883d0a9a14bc27a83891f8201ea01bc00300420b0406e858101ce03fc259836902322e5c3738003022a439c06e80371f821ea450e84a1024225d44c48103080628d4101412180060454873812d0242049404f87ae825b0374001883d006e3f0451489c90206100c51c80b71485049608a800313a2153c3d74121822a008400189190ee6249404f87608233124419541158042000c07f80e701ba417c160854d0c39040e1ff80dc81ff008400189d1011e037420180ff022a28e424f883d1256290c0be842f218a263207fc1031fee3a6407f4115820603747e0840902a2043c5218ff7143a23042508e991749040e0f380f281ff03745a180b10a9a1b9c2c08012811f28ec01bc00313a200dc08a80211256023c51f810307d6039c06e8fc1107a045c019803b148616042a6840909ee09a407f8a391bae28740fe8a0e822b000c4e881d11319023e3d7811503b2023a08aca3f0796040c7e08115147210a41ea4115821e00de06e80370812290c04788c102f2075c0f3810307d63f0422a85bf107a13740c68bb4806f040c51c808f1f8200dc460410387d6008441e892b022e0084001838901ce037401d85810a9a03fc27a8b8109a23fdc5188e131fa103fe160861c81cf20f407380dd09d613cc86b8a43000603fc0be89d081ff039c221800300420b0451c849f088a10940478a0f131a378407bc38f0051039e00189d1118228fc41e80e714720a944c640e789e603742758fbb1486000c0c682cb00420b041ff84551e1a357a071c3c90275037e0018021001d037601085e31489036e356842d0e6100c601883491e2102b626c83910bcd02363bf808d1f6222ba052c227053d0256200802081270034312849d0159003626380570562038c06f8029014a0254263809306a20e3420087410daa003486740938802025455f809301b6130c23b8ab101ba1c2c2b98445045601cc2d28ded04163c542f68613156202944f08095157e131c19882e310ae3bfc00e8f390242335a06ec0a5012a2afc55889e1098e003606e81d10019037621784c308ea1a2a06dc0a5098611dc26380db01c600a41c689e111be413c20090cf0f12215a06dc0e301b6037405284c701b6075c08c40e38986129482884c681bb130c23a8477098e037c2008165219d036e82984c6814b024c0e084c3094a131c828904f014a03c420081f6814b130c25284c720a2140423c80f1001a00a4198849d01b60d4455d87c503aa3efc0528a5481b71cf434981d51f7e1bdc052cdcd1c99025626184a5094e025456c84050041025606f8405012a13f426184a5098e037c7239050812b131c56982b101270e4c263400d801a2682042c4411afd0006000850480f3036c09b88b502fa2002010c08500f2043c0108a3901be015c06e8a2680f3008406f8a270126000c0428057094e070c54b80a506fa01e451c854d07ca2ce404a8fc1117e140c5ad8e3e814b008406f8a27010a129c04981c30006029425c80e71486106c16588bf08f60f3c224811101c60fea073c021000a28e446080df010a015c0108249147d021604981c30109037e0108a3f0042037c51c809303863b042f8862b148a131c158904e81bf037c1e783fd0042000c2a6810f031a0b2c59885d081bf000c04981c30832105c052809581ce03ca049c09300723872049c09500420454027883d0006037c20b810f148a15fc315855f025a024c46040e3822a038c41e40df8972064c04a8e550a5e008407c83f50936370409f8a27022a013c41e800301be038e2cd83fd059604b45228561094e2f8206fc13f009e00840878a39144e291436d80dd894e3f6a04ac193009e02547b880a4812b0c3402781931ee2287c20c409382ea2742047c00313a102160108a4480f710bc24f817d055101e603788c0804303740d080e301fe037c2b1809507d603742a680ff0386024c0d284ef09e60f9420d845d08d210fc2378585036606f411c808502063bec85d807b01ee00040b1808f00420b942ed812f0182389c15a80788207024c06f809507ca03740e1841b08d2038c08183fb092a0494197837a825f19941048c5518c6308c1448eca812b037406f81c3012a03740e184168207122c25d812506f503fe2a680930bd1037e06f80e3812615343c140df81ba070c049800306fa0dfc0f780f281bb024c2a680ae814b105c04ac0050831024e04981c3012a12e47624095807a064c1f38095002218dc0af811a812b0f9c04981a10326029408380d7012a026484540a5807a064c2cd81be812b024c1f381a10326041c04a90a102362e8204ac19301ae)))) (q (q (ReplayFast.packedGroup 6 0x12e025800d0c4a0024503849d1fee179c07589da809700343178591003a10947b283a9027215a427f81c1171a012a09cc0091cea240208ec9b7085a224a015c009140e12747b28f8f0bcd0076015811d003a0ecc06f810f0122420400a87451086200442584391d360d5c34e411d801221b4410810f0e92043c840801d07663fdc42b8801069241f474d41018816037a074c40101bd01c620585e2803b0074433800f005620c40028879021e01c404a887080e30034315850f10023ccc43a401d80120074433800510d90076433801d001201be087886c803b0074004886d01be21e434e81af1002215c2198351098e1894078875503b6078200ec0df003a0db41e6802a803b1a741a2801c80570024436401d898e18942db869d10ba215c73d80f10ea9002601581e9001a18942f680091d82189c014801d093a25ec7b1402b83d201c401582dd00de02d60e08548801300740f4800d00e201bc31285ed086a00241f0402b83d2007421a807107b212fc00682b10c4a17b40c983dd173a0f1407480b50056104a074c071003a10d400686250bda040407483dd078a2e740c98f9d09da0e2424d871309721e12080c3a71f3a2372074c01d086a003431285ed1d820f741e28b9d1642032e0c981c1016b12e4123849a803b07a400e8101150501ce07782f480e307a400686250bda3b0400e807102122a0a038c00d07de189200ec1e900de111406f8015003a01cc065908f00e203cc87e8e71059e394a038c1e9003a037c00a806f00e6032c8478787001a18942f68ec10c4e01c40144073843a39aa00ec1e9001a18942f68ec1003901c63f58391164e02d44ff401d81be00741d0806f002a07a40748071088a401401480df001a18942db806f0416047402b8eed1575007603781e900e60072074c0df002a01bc22281e900e603a46f6801d81e6007403740e980de043406f800d0c4a16dc2f6820b023a0f7c1f08057090213841788aba80e7005c03983a901d104761488bb082330d240a14101801a37dc312406f80de04041ec81c1213e06d2037c1e9001a18bc2c8806f023221fc03c81ec823307a400686250bda04e2044c4a9111901be044806f023a07a443f81190052042c46f406f823a07a4006862f0b2205242f6806f01be092c0aa813b1cea212c135885682ab01bc6e48cdb04fe01bc1d9843708ba082c7cf85b1166e2cd415581f9058e16cc7228b9d0489047608e815d02aa00a20aec12500dd05560f4800d0c4e21fc24e8f6311a10526312800d03d104ee06f800f001a18942f6810313c209ac76089d6824b040c06f4119885210dc4854089811221fc06f813b002a046487c800d0c4a127405680288233037c09d801507b2046421a81248233127443f8089001a189c09d80df002a04643dc413b8112003431285ed02760524760879e829304ec3b78089001a18bc2c88e750ea904ee044800d0c5e1644312813b029239d40aa908118d505561cd8856829302243408451001a189443f849d1ef2179a09dc9e1073622d400686251e96260209ccec113fd047600a80de82333c2c014410b871a024a084c4351e55040e1b680a881f7083c01b40ef9caa14bc08d827909da01cc074c1a101d103b61b9808a81c3069406a8b24815302c481982df0151032601482fd1bfd02d624f883a8167270c0878b1d016a02fc50281d1016502fe09d80dc816b00a405f8a05016a07444e140bf80e602c41c040b5940a2b0405d81430b1207b40b980fa8167281443d8b2b085e04e4055c0bf0be900f63c1826f006d004611a803d00220e8422282a2814b00547fb4091866a037a046c10304490216016841c802b00541b8808b1b4e2e3c05880f2802b005405a809103d202ac0148227074a18f465280b30192213c0ca80a5098218942e78085088a0a74138838315ad0216652884f0982188c2e086270c4a2c6c0428195093a00a426c8767011a179c56b80ef1bf60882064c0b50c7a02440558015044e0e942008441090a043c25e83310216044408e8dc11542098c103819f063609b459d849a8167102c31f85b10c7a02d400a809103d202ac1d28085014a02ca048c0b5015600a411383a50c7a1f543a1806103762c34570833f15c20324212844502de024424f8b1c81933f645eb40b5816a13bc72340b5844e3974248836d0eca00542d180c901d902ae00a8841066a0e9411380b106220b441898331002a18f401480a5015606040748073016a2c341c581f115c22cac58e85551222270c190849f0b8a042205ac1e919ca18b42f28b7f15f9029605281ba8157072405a8d74814b07a417e409189b2179c2ef8b0d1c461fc2042c119070d00667608b28802b005422286390b62089c31e801904de0db41b88065021e104c1d28e6b010a2cec7a780f2810b00a41d28cb5013606ec11f82fd062e00341c886250bda15445ce84e301c1006600a84450c7201c42d883a5044e32d400c82df06150066055819305f622e41094015802a006413e8e40803300541d2801904fa340a00cc01504fa00540a48227074a0a7405284eb09de006404283a51f4208e2042c22701223bc200cc155082500566398e3305ba005400c8155074a18fc31c808509d609842094155880e08920a4c149081e101c22a414b832607047b84149829205540a5863e82ab052411383a50296) (q (ReplayFast.packedGroup 6 0xda0cac25f006d064e1a18036830f0cec01b4185868e00da0c0c1d10c81011e023821880c31034030417f87b215c20bdc4db16d5012e025800282f3008408c4171813e05720b7c029072201b20b2c211006d0326047809d0df201b2057c03708d60af418180ae80cb059400140318192019401884350039059616787bc81c302541d2808880030004070415f80022c72059c001016502fe00080be8033000400c41158002045206ec00101b9018e000806280c30004030415d80021d0a0a7c001029d05560008b24829b0004180414980021b3a0a1c001077504ee00083f6827300041db413180021552093c0010a190496000816e823f000408f412380023a32090c00111fd047600086fc82330004710411380023dfa088c00115e1042e000835c820300044d340f580022b42074c00114a5039e000893281bf000452d40db800229b2067c001128103260008864814f000443d40a5800223d204ec0011409025e0008b2a812b000454440938002270a048c00115c1023e0008b0c81130004560407580022452039c001111501c6000881e80db00043f840658002212202bc00111cd012600087fe8063000442a402b80022ca200ec3950696039a007c00112e500360008910801305d448f4001800203a400680010122003c006802b000224dc00480df003a2dd482d401d801a000406f80150039003e000810f000200340488001001a178c00a800f1f9200ac7c8801d88163edc53f870f1c7d003e03a8000801b0004074800d00563fdc0008fb7001e002403889030061003e006802b000200740878fc900e20124485800f121d01267db8fc91fee01244df81d31f6638fa024cfc91fee10b4007864d03a62702018d03b0c99003e02b86ae801b00ac024800d0c4a3fdc0078001093a043c0e0908f01363edc01880a700ca179c039806d005101ce25f86a503a60d4a036c0df0802115400686250b6e12fc71585451b2a2f1482c837880cb043c7d94031801e00047db908f0136043c0158049001a18942db8ff7093a1c3c2f38031013a3c42024c1010001003e000810f01be003c0068625005612740248065002a102c7fb8fb708423ecc2f3406580920004087802b0202003c53f84211f22024a024c001005602447fb810f1f6e003c0068625093a21fc2f3806d1f6500ae0008005005611040048fb30092037c20082291bda0194078800f00f2003403986250ace3c040448a0280930024015800101be044402440758802178a039c90b121e3c8c483402b8002043c0148001000a00ac00680750c4a242c468890f0c0209cc5cd8095120d00ae015807280eb0004002807503a6270403a81d7003a0004039800d0c56157c0bb8131001602241f29056811300044ff8f23012a27f203ac00100e63ef404980910e1501ce7de80290e1e36c404980291b621c3c0008fbd1f6e001400e8073093a38fc25490490f02053449a40738112118c71f40578896144a024c441045201d46f64009821e000600480010fca01240048901162e01cc02b82db0002281c24e8029011e3da453c904700ce09cc06f827b19660d8c0d0844f061d023e050808f00e6012400a80970bc502861c8802880af015c06f4097801a189c0048a07093a048c284405780ae023c03980490002411c0048a07002a3d948898f69005209ec58b890115fa29e41b68cbc811f012409c4073809200040048767001201cc0478a0700121bfa047c00100123eba039c0490012048a024c0010092023c00686250b6e002455887e50e6a433c039408f8012012455880010fca25942548735219e130431285b700e7380c014404980020074024806b01bd0126024800915fa1f9439a8c5d0012037c04382fc809300243f28afd072e2c5c24e8ab10692131c312862d0b6e18042f2804914f2405c86a89770e6a027c17b8127189a0bcc1408b1b0902424420f404980122bf455880df04961f9413f87350692131c31685e50a8e18942db839700123174701809f05ee39ec09380cf05e60ab402482d704360ec42eb85948003023c0048001012e2c5c58d80730012259485986250b9e03c457e80df00520284558801504d229e40648ad6814300244b290b30c4a0d2408c86b914f101ce004808f01e200348478f990c4a01cc04d81ea813b38ac0144097801226e4004890103a62c4c07880df0012281c0398e9b014a3e3a047c001003a003c006862f0b2200244fd8b1b052e26e2000c0091372023c0788000811f025c000809d001200343128a07093a037c0478125153202842f381d113f502860049016813b002401489db013a048c06f80150012042c558409d801a189c004849d1eca0494785810b1499025e000802b81e2003a000c0df00122bf4000802b012e00a400686250b6e17b40048a07093a0e2c083810d00e6027405089b9156207440e681210bcd028600489fa813b0cb41d380b104ce35f2039c0090662015c70987228057003c01480730012259458b89b91562064416a8e51080a2c42000c00901be092c015813b084a13847b2811d110e036c13f801502fe12a40c88a9f1b8a00a440781e50c4a188c26280a1013a0b542db8e0d05e2426c0fd811301ea000209dc02b01be0024503804b1fee125c09cc0090e7e26e2025c3a701620054372402b81be0024006862500963e6400a89db0055) (ReplayFast.packedGroup 6 0x219a007c31f1ad900362a6803c800b0e9c000808b073e03ca000c00f021e003c0008005002e0062000c001001e018408a800d023e06340e480311aa1005e000800f00c2006a007c00f0002021c0158017034d00ae0498001001e04440af800d065a082c0238015020602740e880290056052406d80a2808f003c00080b1020e035c819808706fa003c006802101ba106a00bc01701f9006e0d3808701f9005e7168016801f024c007809500da006c023800100c600a200dc00f008e0124006811102be127c0f380010062008400d9101019101260078049001a050c09c815f093e05bc08884e70b22003409181ec8093003404e4047801e0484006813b02de057c057809502be000409e8018806300340bc400f812600c400080150042003c036800d0286057c24f81e502de05ec01ac0d1005100c60068001002a05e200cc0f3001b0004001801500c2057c00681c111ba044400c8167024205541e3812502de0f5200cc065001a0004001806100320b7420983d30195006600680b50001005e000801503fe1bd2006c00100060054006802b002e0184025816f02be127c0888149024a18d47028087012200a40008087037a37fc04a40178002000c00a8061029200340af849f02ba0194083801703fe432405880d7033a026200bc11102de00040438091012a01b40478093037e0cfc844400d8002021c001813100d60004023806d0006005404a80cd1ed2003403380810342321a000c017011212840538019001a00c401a8000802f005c00180490032057c0538001001a05dc0498d0b00550126000845d0802047201ac11100ba024a018c017000211747fb80e900be057c0158019001a029c0e5809280330224087815f0002006404a81090be616bc1cc814d0126136c22e801703ba37d40ea806d01e206fc015802782da00a200ec2d50051006600c84a10111006600e806d02de024c0ea811103ba186c2f8810f0032057a00ec01701de07cc86d4001814e025c0598057000202fc05d400180020ccc0008017211e026c7fb8065004e2aa405280f500ee0b4c0af909f003a0bca013c0890002005c847809b00ca00340488077170a057c84f801d8b7617c478e814b02a9000603b801700ca000484f81b6800301dc0af801700ca04447fb800303ba411c00e8125201a063c202875f20ce05540008035004e09fc01490110646038200ec0171caa14bc00185b9080a000600b806502ba01dc0af80310c2e001c0ee814f0002033c039801d00e900c600b8065009201c40e9803081770004007407780ee005a02bc0b3002e025c032805700060d9c07880050652403202bc097002e000c032808900ae06940ae84050179015e00780b3012e015c1238dc880af005c04b8065000a411c84e8f05005602cc044815f047a02ec02b810101be04cc10b8d46817700ac04b800502be005c06682d3051e0252059c089012e02cc05d40bf8ef2005a05ec00502be05541e3800d014e003c0488117067231bc78d80950016372205dc4a1002e070400181dd0222003c049808f03220014202815f005205541e38b9d05aa009c71740b382ba025c1a580b3013e02ea00ec1d3003a039a05dc0170382000c036802b0176009c20281548177005c0328093038200340998e59026a005c2dc809500ca024c007800d0942000c05d815f080200a40aa82d5033102ee0a68ffd005102ce00b8003080a055400b80b302ba0194036800d005238d42dd85f11e3a19bc0af40b382ba024c6f4802880bf000c7bd80bd080216c408e83d0802f02ec04b8089002e01b404e81dd02221eac2c49001014d005e0ee80bf002e022404a809d012604440e8805f0b2230240534017812602ec05f801703ba0084015811302aa047422a80b3023e06342098bb701ee09c478f4113804210040af80b30056029c0e5800c81ef11046c68ec6817f02ec04b4017812602740078017017e03a607b81e901d102fe08c80bb03ba07245dc81231bc1005e08c80bb03ba005c059811f031a0a3200bc0bb1fee02fc08781c9002e169420d40bf8176047c0068453005502ee0498113024e02ec77c80bf1bb102ee09380290226043c0af8111013a022405980bb012a074419e41278052044c0878aaf03ba0224036817102d5044e04e812703d60014557800d014e05d4044811103ba07a408941eb801a044404e8ff703ba022405384a11fc507a61c680288227044c6e741e7886a043c0af41dd83ba057c0f2c42900550776015842d03b900de2698b39080e2cd401b8b3683c32a3c56c40af80560444051408783c20c9c1a08bdb015e057c04382b1000611ac0d3816f02760792057c3e7010e2f6c0f382b105b60c442a680ae83cf02c41f380870b860c320f0c003010f01848418bdb010e057c1b181551c26079c26f81e083cf2f6c1b18e1302de057c0aa83c7002a021c090802909b20f520f2cf55005507860b7800d099601b20ccc273079606620eec10f0019076e09b8466837f025c161808e82ff0b540b440ed82fe1ba2066c0cd000603b4044800301da03c40ae809f00d903360669095000503361cf809b0006005486f90dd019a124417641bd811e0eb404840db87160e3c06d410b8496042a01bc253006d06ee12a80368373095c01b41b584b600da0d9c25d006d01360268036835f0d3c01b419b858a))) (q (q (ReplayFast.packedGroup 6 0xc604380fd0005004600b800110620044433869d007621b42048879007e2004772858f0bca00c40a888571fee0d2c1de840d033500fe037803b802e20c4008801f1022127c020884b008e3fdc01d803e8083005c24f88310022219c00f8811072a10d401fc2b3104100c600b80f30023420400840278342000a008c001002e01044368027007e212c00180110d3a00c40b28581010e3f1442b8235035e3672018c001002e21d401f884b008221b421a849f080e012442b80450462009483588790062038a024c03f008221b443a884b0002101c20780290062078a020c001081a0102022c001007e08da020c00107fe21c42048879007e212c09b887507961b44014402780020da442e836f10ae0b4c198803f109621d401382a110d9009e000803f109621d434e836f10ae0e641b4885d06e603ec75885bb0b5a102443c8137004d00fe00b800110620044023803f10ae101c02084a1008a0c1441090811f8a074430e820320be4292022c017106210f42228879100200c4308403f8002005c02388570d3a004400183a109f206bc2a6858106d23f1459c8dcb007e10f484380791ab900fe000801700223f14001858106d200fc02240478002000c04380150b010116000854d0d3a06bc59c8cd920be43aa020c001081a103c072403f800200b430e8b80807710a443a4021802e000400180210a9a219c2c0854b0e5a01340438aa909a600be0d78c44804710c40ed400f90ae005c000801f1286003c18a89e103b2000c07e8709080e02e40118039035615dc2c58587005d00e600b90e8805f103c55f400f8142003c5588001081a0084000801710ae2a54206840913c207642a690e9005e05f42c3858d0a1e00641b483ff0a8a11542328c49032a3692017c00108122afa00fc08d0001003e42b801713c2003c01484d900f5003e00f8aa90002003c0e18029002e00044f08943157e100c55b86631341007e1d9801981e6005e00081c7000700040468002800f3124613845f1885000e00f801900061ce467a801f0032001c0ef8ad8800f00bc00f8129000e005c000840f02c2000c0c58e55010500be00f801910e1007e0008407002d006600c80178006153400b8c308033007c00c4025881e000200fc001081e0fac22a401987d604a400380031aed005e6b781bb1ae1002636a817d0e81000e000800f001205841fc84fb0032000c13881f50052005c017801f004a01f2017cad90d7a2f5c4aa40259b0e11b422c401f9f56257200bc001001e00240b0802900320fe40948041002e04b40f040038002002427d81f50236007c001808b06e2003c01283ab09ea103c288402580020024001808b09f607d4012876b04ce0a7a012c0010012000c04584fb03ea068c0cb840f0312099c1f98cb0803f03ac00440198c960002004c001009e00040048019081a153200dc3ff000100660008e8f00123f1400c840d00990066004810f000200242048fc5031a43cc00d8c24801300047e2800f0a9600242a6852f003243dc201801f1352061c01c8e8f009a30ec266803b01623afc0d383a7020e2ff417f8141168e08e40ad802f186e42ec5f58c3902c60094291403b801e03ca01cc00f0a96002400f89a9030e15347e28e8f06ee013461d401f80123f1400f800121ea002404390e9025e003c2a581850a9a14bc61d8c33099a08d4079802ba1b6054a00cc0010012153429790f51f8a003c1f5841509ee006404390e91d1e04bc0268c33046a10f46eb80f280330fac0048018803f01347474009801e152c00489a9010e43a400f8001080e43dc78b836b081e11647b7401384462482004c00f0a963a3c19f80090002101c2078f171f8a00ec87b803900aa1164009804507da3ab4839401380260002004c0011d1e00ac20390f7081e3f1478b81a30932124c24681970012043402a84590316001c017812b007d00be6ac805b06b500267e2818d208e43cc017800906b500ae000840721ee03547e2400f8002011c00884071e2e1034207800f00563f1487b90f5000e045c02490f310fa24844b8804b81563c72024c001002200ac0078047080e43dc7e28f17000e045c20690f5078e055c4d484f906e6135424684871b96068c04d806b21d20b4c0b48934808f0004007802b0022055c27c854d13523f142978e8f0326013461d836f21d2011c87a812f1866054c6e582e0808f0004007801100563f14747804d0a9a102408783ff031a43cc78b90f7184a0164004c1770011003e015800e8063164c438402b82b20002007c0011caa14bc007802b06de30c4018819f00d206ec6b740318002132461881c51ada06d46b8402b986235cc0dc8d6e801f0004008800f0027103c0c54011800213e470d83730041003e00084f9001e043c0188013010a0dcc2a6852f077e2b22007c04700260004023802b020e13e4042836f06e615342978dcb1b060044024800e808f000401584f90d3a2eec6e58047005a0126000819f1776020c01d84b1080e090c84b8144808f000401584f91776372c0d18499091a285426a8373046a03b46b6402b8056004c018c69d0002354406c84031e2e001c041840f0a99004e72a80128057381c07c802b000e00b4041402b8002411c34e808506e617ec00083730a9a051200dc17719a500662a6802100063f143948e8f009a30d200bc85d075a) (ReplayFast.packedGroup 6 0x1a402c84ad022e122402d80af00da01fc1cc82a70bba284406085f30aea16f424181b0804f00440be80270056075c025402b8022007c44681811139009e22e8011003e02bc0138093126a284430980511e71009e008817d006606044df40238022007c032801b8d8200cc39e40078016031c0038011003e01a4049803300e5001e008801f0696001c022895d00662c22003c011078e007c03c801d02d2001c0368059088a122402d40078022001c00d8445010d006e008801f126a00cc5414009800a00441e3801f0006002c004801b002e01744b887412012031c48780af004300a40bf8a868037005400040098002002400ac02500ad004e01287408013001400880030016185400b805d121e02bc5438b27003a0a82002c003000a005c5914005809200440048013000a16246044005801a00445888005013a284453e8031120e2c840e589ba802701240e889ba801300340088b11000a012404e87390016031c00381d7120e02bc0148b2108fa29f2003c02909b20e3405b4005801a000404e80491622004404687e907360094591842f18122f8c2c44003802e005400383b3003e000c0088005184e008400440078002018c012801f08b20104094800100260094008801f00c6022c60f80070639004e00d8023002600ac006801f00060cc415d806f181a009c04d8bf7016a303c1778038805701d400040158002009402040138002018c0108013001a000401281730022007c0168081002a020a009c0010042000c06180250022007c198806317aa009c5fc82cd0352004a010c00306620082011c00100360c54001810b0b8e14ec00f807d181a007c03e83152152306200dc01b003e000c198802100720ce40444021804e1a5200dc01f000601f462387170632303200ac42f0029005e0128000802b3fac5ce4003800600040128c45003e00040088063005a020422c812918ce3084225811712d9003602f8001803e153400a845d0022005c01c807d035e000400d817d0d120032000c01508ba000420a401b8036007c00b8081002a1174008807d009a00e40d780030a9a1154027844b18cd005e00b8065002e1b2c00a801102fa07442c3858d0a1e008c37b801508ba000420a80170d960744008802b0942136c2a6861d003e025c048839b174a00bc01080530d6900be015839b002a004400b86cb03a2161c2c785e5030a066c1de402b814a005e2a6861d002a11740018011009a00ac6228069007605f4613806100a6310c07f8c3f021e02a200ac54d003e00540348017002200b40178066802f01940348037012a153400f808f00fa005c0d7804d014e02a401a80850166027c0018c06806b011c03b40158002153400f8015006a020430e803d007e01dc050403d803e005401a80810e7200de0388010806b007c01b8035002200b40388740806b004404a801f008604bc01e843d0a9a007c30e80ab00e21b2c34986c1006a073a038c54d005d010e2a6801f0106028a01ec07d009a06bc01e807b03d2010c04280af008f000c08240378a9a007c01c805d0c3a10f4055800e802b005401b805d012a004400f803900e2024c0238099017210d40d640378a9a007c01b8011005a000c0158740806f153400f8095015200dc047807d002e01340d780a78006314201bc0950152153400880a7025e30fc0018d9d032a00da053c54d0147000c0158734802b004400f80810a9a005405080a7012a013405180a91e1230fa00ac01f0102153400a8095015202c461f804d0e7102c607d80b0802b007c040854d002200bc39b4005800a005201dc005007500de0028036802f001400b40b9800a051a03fc00500fd02d60028200816700140c14097812e3ba2058c0050a7900e60028038815f025c86d40ab812e375a054c005046901a60028068807f001401f40a7800a1c02052c0050e11028e0028aaa8143001455a409d800a2ada04cc00514a9024e002894280e7001455d4071800a2ac202ec005157d011e00289a0807b336c78c9064801f001400740318b6e0734014402da0ba015a006c04d012500160188003000a0034189802d013100be02681af00063112015c04d005d005603e80390696022a006c00d00320054054400d800a01c4399400380ba000a000c0630062000c00080630a9a006c02e823500790006031854d0002000c039805d001a3ddc00c400d8006011c031800d00e600aa006c00300ba018c00640018002000a04dc19d00050266001805d0079003e00787c4812f01cc001403f801e1efa01bc01f007e00dc6cd8c4f009a01f201bc01f002e368c0d98c42802f00e409780828013005c0044013802e004a000c0370001025620480008127034c000407f802e01fa048c0170505014e0298000811f005c7e2408d802e1e12045c0170a95022600b89a8810f005c43f4085802e14d2041c01721e9020600b90f680fb005c747407b802e43ca03cd05f000101de7f9800080eb369c0004073899e0002038c4f9000101be259800080db005c4ec406b802e1e92034c01713c1019e00b86d280cb005c36a4063880e0002030c0170319017e206800080bb134c000405b802e22d202cc0171241015e00b8a0280ab005c4fd404f802e27fa024c01713f9011600b89f68083005c0c5403f802e153400f869d1f8a310c6d180c519f900ee0d7813f1551)) (q (ReplayFast.packedGroup 3 0x400c8015000200640098019000a001c000801b078e000c01287ee8007000400780030016027c00b800906962c2c03a80208013003c75b8009150d006e000801100364024012890e8037000400f802512e1006600280110006002c0038023003e006c008817d085e003c24f801d0032009c2ee82170be63ffc014401d802205f4217849f0006031c00e8019004f000403a87b903b23fec01480ad0b11007600783c7003a05a2011c001001e0f1c032806b013e008c1a5804500ea00a40bf806c80470044032801f00b2122402d806b001e182c036800980a60062003c00d000a004400f8003001600240118007004e) (ReplayFast.packedGroup 0 0x3954000806300020014001800d0022007c4b28055004a2c6c0198b168007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24462 : (runProg 6 (evenMask 217) (s24462,get4 s24462 0) p24462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h79 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s24462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z1694 65),Z5650,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2695 116),Z6740,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3803⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5210,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1925,(R Z5748 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5302 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2171,Z5844,Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R (R Z7265 u75 75) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4863 u76 76)⟩,⟨⟨Z1206,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1206,Z1206⟩,⟨Z2310,(R Z6264 u77 77),Z2310,Z2310⟩,⟨Z3610,(R (R Z7745 u28 28) u111 111),Z3610,Z3610⟩,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1743,Z5674,Z1743,Z1743⟩,⟨Z2741,Z6814,Z2741,Z2741⟩,Z3854⟩,⟨⟨Z455,Z5236,Z455,Z455⟩,⟨(R Z1973 u104 104),Z5769,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6973 u95 95),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4772 u76 76)⟩,⟨⟨Z958,(R (R Z5442 u63 63) u127 127),Z958,Z958⟩,⟨Z2212,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2212,Z2212⟩,⟨Z3359,(R (R (R Z7359 u28 28) u77 77) u111 111),Z3359,Z3359⟩,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u126 Z2388 126),Z6472,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,(R (R Z7778 u95 95) u99 99),Z3647,Z3647⟩,Z4988⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5140 u84 84) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1773,Z5705,Z1773,Z1773⟩,⟨(R u126 Z2815 126),(R (R Z6849 u95 95) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3879⟩,⟨⟨Z548,(R (R Z5257 u63 63) u127 127),Z548,Z548⟩,⟨Z2043,(R (R Z5788 u63 63) u127 127),Z2043,Z2043⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7042 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,Z5471,Z1076,Z1076⟩,⟨Z2250,(R Z5996 u95 95),Z2250,Z2250⟩,⟨Z3427,Z7608,Z3427,Z3427⟩,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨(R u90 Z1421 90),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u80 Z2499 80),(R Z6556 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3716,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1842 u52 52),(R Z5726 u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6875 u104 104) u111 111),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R Z678 u16 16),Z5278,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u121 Z2123 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3191 62),(R (R Z7153 u99 99) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4844 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2269,(R Z6188 u75 75),Z2269,Z2269⟩,⟨Z3515,(R Z7705 u99 99),Z3515,Z3515⟩,Z4927⟩,⟨⟨Z1564,(R (R Z5616 u63 63) u127 127),Z1564,Z1564⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6688 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3760,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5092 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1706 u99 99),(R Z5655 u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2703 116),(R Z6753 u75 75),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3818⟩,⟨⟨(R u7 Z340 7),Z5219,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1937,(R (R Z5752 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6909 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u82 Z897 82),(R Z5307 u117 117),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z2180,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2180,Z2180⟩,⟨Z3319,(R (R (R Z7273 u75 75) u99 99) u104 104),Z3319,Z3319⟩,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5527 u93 93),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2348,(R (R Z6281 u77 77) u111 111),Z2348,Z2348⟩,⟨Z3615,(R (R Z7754 u28 28) u104 104),Z3615,Z3615⟩,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5120 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1750,(R Z5682 u109 109),Z1750,Z1750⟩,⟨(R u62 Z2777 62),Z6831,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩,⟨⟨Z473,Z5240,Z473,Z473⟩,⟨(R u7 Z1981 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6977 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5452,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2238 u75 75) u111 111),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3382,(R Z7384 u77 77),Z3382,Z3382⟩,(R Z4886 u76 76)⟩,⟨⟨Z1358,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2394 126),(R Z6493 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3663,(R Z7799 u99 99),Z3663,Z3663⟩,Z4992⟩⟩,⟨⟨⟨Z155,(R Z5146 u84 84),Z155,Z155⟩,⟨Z1791,(R Z5709 u109 109),Z1791,Z1791⟩,⟨Z2825,(R Z6855 u95 95),Z2825,Z2825⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5263,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z2052,(R Z5794 u109 109),Z2052,Z2052⟩,⟨(R u116 Z3105 116),(R Z7062 u77 77),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z1100,Z5475,Z1100,Z1100⟩,⟨Z2254,(R Z6012 u104 104),Z2254,Z2254⟩,⟨Z3439,(R (R Z7647 u28 28) u104 104),Z3439,Z3439⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z5590 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R (R Z6576 u95 95) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3727,Z5023⟩⟩,⟨⟨⟨Z268,(R (R Z5179 u84 84) u117 117),Z268,Z268⟩,⟨Z1859,Z5732,Z1859,Z1859⟩,⟨(R u116 Z2905 116),(R Z6884 u75 75),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z5284 u63 63) u127 127),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z2141,(R (R Z5824 u109 109) u117 117),Z2141,Z2141⟩,⟨(R u126 Z3195 126),(R (R Z7176 u75 75) u77 77),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4849 u76 76)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2274,(R (R Z6200 u75 75) u95 95),Z2274,Z2274⟩,⟨Z3531,(R Z7723 u104 104),Z3531,Z3531⟩,(R Z4933 u117 117)⟩,⟨⟨(R (R Z1628 u28 28) u64 64),Z5620,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u82 Z2605 82),Z6719,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3764,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1724,Z5663,Z1724,Z1724⟩,⟨(R u116 Z2713 116),(R (R Z6757 u75 75) u99 99),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3826⟩,⟨⟨(R u1 Z392 1),(R Z5225 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1948,(R Z5757 u117 117),Z1948,Z1948⟩,⟨(R u121 Z2959 121),(R Z6920 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4748 u76 76)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5312 u63 63) u127 127),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z2187 u122 122),(R (R Z5856 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3337,(R (R Z7322 u28 28) u77 77),Z3337,Z3337⟩,(R Z4871 u76 76)⟩,⟨⟨(R u57 Z1248 57),(R Z5536 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),Z6408,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3619,(R (R (R Z7760 u28 28) u104 104) u111 111),Z3619,Z3619⟩,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1755,(R (R Z5692 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u62 Z2786 62),(R (R Z6839 u28 28) u95 95),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3866⟩,⟨⟨(R u90 Z485 90),Z5244,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u7 Z1990 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6993 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4781 u76 76)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5458,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3388,(R Z7589 u28 28),Z3388,Z3388⟩,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R Z1365 u28 28),(R (R Z5568 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6512,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3689,(R (R Z7823 u99 99) u104 104),Z3689,Z3689⟩,Z5006⟩⟩,⟨⟨⟨Z163,(R Z5151 u84 84),Z163,Z163⟩,⟨Z1822,(R Z5713 u117 117),Z1822,Z1822⟩,⟨(R Z2849 u63 63),Z6859,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z609,(R (R Z5267 u63 63) u127 127),Z609,Z609⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨Z3116,Z7124,Z3116,Z3116⟩,(R (R Z4830 u76 76) u109 109)⟩,⟨⟨Z1105,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1105,Z1105⟩,⟨Z2258,(R Z6036 u75 75),Z2258,Z2258⟩,⟨Z3452,(R (R Z7688 u28 28) u95 95),Z3452,Z3452⟩,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R u62 Z1504 62),(R (R Z5597 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2541 121),(R Z6600 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737,(R Z5030 u109 109)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5186 u63 63) u84 84) u127 127),Z292,Z292⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u116 Z2922 116),Z6890,(R u116 Z2922 116),(R u116 Z2922 116)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u80 Z800 80),(R Z5294 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2157,(R (R Z5833 u109 109) u117 117),Z2157,Z2157⟩,⟨(R u126 Z3202 126),(R (R Z7238 u28 28) u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4853 u76 76)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R (R Z6216 u75 75) u104 104),Z2282,Z2282⟩,⟨Z3547,(R (R (R Z7736 u28 28) u95 95) u104 104),Z3547,Z3547⟩,(R Z4952 u93 93)⟩,⟨⟨(R u80 Z1651 80),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2637 u52 52),Z6725,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5110 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1734,(R Z5668 u117 117),Z1734,Z1734⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z6770 u77 77) u95 95),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3830⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R Z5232 u93 93),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨Z1960,(R Z5762 u109 109),Z1960,Z1960⟩,⟨(R u121 Z2963 121),(R Z6926 u77 77),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4756 u76 76) u84 84)⟩,⟨⟨Z938,Z5431,Z938,Z938⟩,⟨Z2196,Z5860,Z2196,Z2196⟩,⟨Z3352,(R Z7339 u77 77),Z3352,Z3352⟩,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R u121 Z1276 121),(R Z5544 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2365 62),Z6452,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3635,(R (R Z7769 u95 95) u99 99),Z3635,Z3635⟩,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5130 u84 84) u109 109),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1761,(R (R Z5697 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u62 Z2792 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩,⟨⟨Z503,Z5248,Z503,Z503⟩,⟨(R u7 Z1997 7),(R Z5783 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R (R Z6998 u28 28) u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4802 u76 76)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5467,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2246,Z5984,Z2246,Z2246⟩,⟨Z3415,(R Z7593 u28 28),Z3415,Z3415⟩,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z6533 u28 28) u95 95),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3710,(R (R Z7831 u99 99) u111 111),Z3710,Z3710⟩,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5161 u84 84) u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1829,Z5719,Z1829,Z1829⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6865 u99 99),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z657,(R Z5273 u117 117),Z657,Z657⟩,⟨(R u57 Z2095 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7141 u95 95),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4839 u76 76)⟩,⟨⟨(R u82 Z1114 82),Z5491,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2262,(R Z6104 u75 75),Z2262,Z2262⟩,⟨Z3501,(R Z7693 u28 28),Z3501,Z3501⟩,(R Z4923 u93 93)⟩,⟨⟨(R u62 Z1516 62),(R (R Z5607 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2560,(R Z6652 u99 99),Z2560,Z2560⟩,Z3754,Z5036⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z5742 u63 63) u127 127),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6894 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5298,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2164,(R Z5839 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3302 126),(R (R Z7253 u28 28) u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4859 u76 76)⟩,⟨⟨Z1197,(R Z5516 u93 93),Z1197,Z1197⟩,⟨(R Z2291 u76 76),(R Z6248 u77 77),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3579,(R (R Z7741 u28 28) u99 99),Z3579,Z3579⟩,Z4957⟩,⟨⟨(R u1 Z1663 1),(R Z5639 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2646 116),Z6735,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3786,(R Z5064 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5088 u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z1695 65),(R (R Z5651 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2697 116),(R Z6741 u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3805⟩,⟨⟨(R u7 Z335 7),Z5216,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1928,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R (R Z6901 u75 75) u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5303 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2173,Z5845,Z2173,Z2173⟩,⟨(R Z3315 u127 127),(R Z7266 u75 75),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1207,(R Z5522 u93 93),Z1207,Z1207⟩,⟨Z2316,(R (R Z6268 u77 77) u99 99),Z2316,Z2316⟩,⟨Z3611,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3611,Z3611⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5115 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1744,(R Z5676 u117 117),Z1744,Z1744⟩,⟨Z2744,Z6828,Z2744,Z2744⟩,Z3858⟩,⟨⟨(R Z461 u26 26),Z5237,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1974 u104 104),(R Z5770 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,Z6974,Z3018,Z3018⟩,(R Z4773 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5445,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2213,(R (R Z5867 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3372,(R (R Z7364 u77 77) u95 95),Z3372,Z3372⟩,(R Z4883 u76 76)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5552 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R Z6476 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,(R (R Z7787 u95 95) u104 104),Z3651,Z3651⟩,Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5141 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1787,(R (R Z5706 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R (R Z6851 u95 95) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3881⟩,⟨⟨Z550,(R Z5260 u109 109),Z550,Z550⟩,⟨Z2044,(R Z5789 u109 109),Z2044,Z2044⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7043 u28 28) u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨Z1079,(R (R Z5472 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2251,Z6000,Z2251,Z2251⟩,⟨Z3428,(R Z7623 u104 104),Z3428,Z3428⟩,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R u90 Z1424 90),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2501 u104 104) u111 111),(R (R Z6557 u28 28) u111 111),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3719,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5174 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1843 u52 52),(R (R Z5728 u109 109) u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6877 u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4537 u117 117)⟩,⟨⟨(R u80 Z689 80),Z5279,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u121 Z2125 121),(R Z5817 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3192 62),(R Z7154 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4846 u76 76)⟩,⟨⟨(R u7 Z1137 7),Z5496,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2270,(R Z6192 u75 75),Z2270,Z2270⟩,⟨Z3519,(R Z7707 u104 104),Z3519,Z3519⟩,(R Z4929 u109 109)⟩,⟨⟨(R (R Z1578 u15 15) u63 63),(R Z5617 u109 109),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6708 u111 111),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3761,(R Z5043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5095 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u116 Z2704 116),(R (R Z6754 u28 28) u75 75),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3823⟩,⟨⟨(R u7 Z341 7),Z5220,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1940,(R Z5753 u109 109),Z1940,Z1940⟩,⟨(R u121 Z2956 121),(R Z6911 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4742 u76 76)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z2183 u122 122),(R (R Z5851 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3328,(R (R Z7278 u75 75) u104 104),Z3328,Z3328⟩,(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5530 u93 93),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R u62 Z2351 62),(R (R Z6284 u77 77) u111 111),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3616,(R Z7755 u28 28),Z3616,Z3616⟩,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5122 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1751,(R Z5685 u109 109),Z1751,Z1751⟩,⟨(R u62 Z2780 62),(R Z6832 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩,⟨⟨(R u90 Z476 90),Z5241,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4777 u76 76)⟩,⟨⟨Z976,(R (R Z5453 u63 63) u127 127),Z976,Z976⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z5872 u63 63) u127 127),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩,(R Z4887 u76 76)⟩,⟨⟨(R Z1362 u28 28),(R (R Z5560 u93 93) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2396 u109 109),(R Z6495 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3674,(R (R Z7800 u99 99) u111 111),Z3674,Z3674⟩,(R Z4994 u109 109)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5147 u63 63) u84 84) u127 127),Z158,Z158⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨Z2826,(R Z6856 u99 99),Z2826,Z2826⟩,Z4201⟩,⟨⟨(R Z570 u28 28),(R Z5264 u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z2053,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2053,Z2053⟩,⟨(R u116 Z3106 116),(R Z7097 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩,⟨⟨(R Z1101 u18 18),Z5478,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2255,Z6016,Z2255,Z2255⟩,⟨Z3441,(R Z7648 u28 28),Z3441,Z3441⟩,(R Z4908 u84 84)⟩,⟨⟨Z1461,Z5591,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z6580 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3729,Z5027⟩⟩,⟨⟨⟨Z269,(R Z5180 u84 84),Z269,Z269⟩,⟨(R u116 Z1860 116),(R Z5734 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2909 116),(R Z6885 u77 77),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R Z4607 u117 117)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R (R Z5288 u109 109) u117 117),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z2145,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2145,Z2145⟩,⟨(R u126 Z3197 126),(R (R (R Z7185 u75 75) u77 77) u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4850 u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5503 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2276,(R Z6204 u75 75),Z2276,Z2276⟩,⟨Z3534,(R Z7727 u111 111),Z3534,Z3534⟩,Z4934⟩,⟨⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5622,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2613,(R Z6721 u28 28),Z2613,Z2613⟩,Z3775,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5102 u84 84) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1725,(R Z5664 u109 109),Z1725,Z1725⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z6759 u75 75) u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3827⟩,⟨⟨(R u1 Z398 1),(R Z5229 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1949,Z5759,Z1949,Z1949⟩,⟨(R u121 Z2960 121),(R Z6921 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5418 u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z2188 u122 122),(R Z5857 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3339,(R (R Z7333 u28 28) u77 77),Z3339,Z3339⟩,(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5538 u93 93) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2360 62),(R Z6412 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3620,(R (R Z7763 u28 28) u111 111),Z3620,Z3620⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5127 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1756,(R Z5694 u117 117),Z1756,Z1756⟩,⟨(R u62 Z2787 62),(R Z6840 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3868⟩,⟨⟨(R u90 Z486 90),Z5245,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u7 Z1993 7),(R Z5779 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z6995 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4782 u76 76)⟩,⟨⟨Z1032,Z5462,Z1032,Z1032⟩,⟨Z2243,(R Z5964 u75 75),Z2243,Z2243⟩,⟨Z3390,(R (R Z7590 u28 28) u99 99),Z3390,Z3390⟩,(R Z4891 u76 76)⟩,⟨⟨(R Z1366 u28 28),(R Z5569 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2454,(R Z6524 u111 111),Z2454,Z2454⟩,⟨Z3691,(R (R (R Z7824 u99 99) u104 104) u111 111),Z3691,Z3691⟩,Z5007⟩⟩,⟨⟨⟨Z164,(R (R Z5153 u84 84) u117 117),Z164,Z164⟩,⟨Z1823,Z5715,Z1823,Z1823⟩,⟨(R Z2850 u63 63),(R Z6860 u111 111),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4319⟩,⟨⟨(R Z620 u15 15),(R Z5269 u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u57 Z2086 57),(R (R Z5801 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),(R (R Z7128 u28 28) u95 95),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4835 u76 76)⟩,⟨⟨(R u82 Z1108 82),Z5488,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2259,(R Z6068 u95 95),Z2259,Z2259⟩,⟨Z3454,(R Z7689 u28 28),Z3454,Z3454⟩,(R Z4914 u84 84)⟩,⟨⟨(R u62 Z1509 62),Z5601,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2547 121),(R Z6632 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z5187 u84 84) u117 117),Z293,Z293⟩,⟨Z1879,(R Z5739 u117 117),Z1879,Z1879⟩,⟨(R Z2928 u104 104),(R Z6891 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z5295,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z2159,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2159,Z2159⟩,⟨(R u126 Z3207 126),(R Z7244 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4855 u76 76) u117 117)⟩,⟨⟨Z1182,(R (R Z5508 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2285,(R (R Z6224 u75 75) u111 111),Z2285,Z2285⟩,⟨Z3572,(R (R Z7737 u28 28) u95 95),Z3572,Z3572⟩,Z4954⟩,⟨⟨(R u80 Z1652 80),Z5632,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2640 116),(R Z6726 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3782,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6773 u77 77),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3833⟩,⟨⟨Z440,(R Z5233 u93 93),Z440,Z440⟩,⟨Z1969,(R (R Z5764 u109 109) u117 117),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6928 u77 77),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z940,Z5434,Z940,Z940⟩,⟨Z2198,(R (R Z5861 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3353,(R (R Z7340 u77 77) u111 111),Z3353,Z3353⟩,(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R u121 Z1277 121),(R Z5545 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2367 62),(R Z6456 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3642,(R (R Z7771 u95 95) u104 104),Z3642,Z3642⟩,Z4984⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5132 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1762,(R (R Z5701 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u126 Z2809 126),(R Z6844 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3876⟩,⟨⟨(R Z514 u15 15),Z5252,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z2036,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2036,Z2036⟩,⟨(R u121 Z3060 121),(R Z7005 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5468,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2247,Z5988,Z2247,Z2247⟩,⟨Z3422,(R (R Z7594 u28 28) u111 111),Z3422,Z3422⟩,(R (R Z4898 u76 76) u117 117)⟩,⟨⟨(R Z1391 u75 75),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6536 u28 28) u95 95),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3712,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5163 u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1831,Z5723,Z1831,Z1831⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z6866 u99 99) u111 111),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4471⟩,⟨⟨Z660,Z5274,Z660,Z660⟩,⟨(R u121 Z2112 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7145 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4840 u76 76)⟩,⟨⟨(R u82 Z1115 82),Z5492,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2264,(R Z6108 u77 77),Z2264,Z2264⟩,⟨Z3505,(R Z7696 u28 28),Z3505,Z3505⟩,Z4924⟩,⟨⟨(R u62 Z1520 62),Z5611,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2581 u52 52),(R Z6664 u111 111),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3756,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5744,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5299 u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2166,Z5840,Z2166,Z2166⟩,⟨(R u126 Z3303 126),(R (R (R Z7254 u28 28) u75 75) u111 111),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨Z1199,(R (R Z5517 u93 93) u117 117),Z1199,Z1199⟩,⟨(R Z2292 u76 76),(R Z6252 u77 77),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3589,(R Z7742 u28 28),Z3589,Z3589⟩,(R Z4958 u109 109)⟩,⟨⟨(R u1 Z1669 1),(R (R Z5642 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2665 u99 99),Z6737,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3787,(R Z5068 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5090 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z1703 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2698 116),(R Z6743 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3806⟩,⟨⟨(R u7 Z337 7),Z5217,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨(R u57 Z2948 57),(R Z6905 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5304,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2175,(R (R Z5846 u63 63) u127 127),Z2175,Z2175⟩,⟨Z3317,(R (R Z7267 u75 75) u104 104),Z3317,Z3317⟩,(R Z4865 u76 76)⟩,⟨⟨Z1223,(R Z5523 u93 93),Z1223,Z1223⟩,⟨Z2318,(R Z6272 u77 77),Z2318,Z2318⟩,⟨Z3613,(R (R Z7750 u28 28) u99 99),Z3613,Z3613⟩,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5117 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1746,Z5678,Z1746,Z1746⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩,Z3859⟩,⟨⟨Z462,Z5238,Z462,Z462⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨(R u57 Z3020 57),(R Z6975 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4774 u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5446 u109 109),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2236 u99 99) u111 111),(R (R Z5868 u63 63) u127 127),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3373,(R Z7371 u77 77),Z3373,Z3373⟩,(R Z4884 u76 76)⟩,⟨⟨Z1341,(R Z5553 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R Z6484 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3654,(R Z7793 u95 95),Z3654,Z3654⟩,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1788,(R (R Z5707 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R Z6852 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z555,Z5261,Z555,Z555⟩,⟨Z2047,(R Z5790 u109 109),Z2047,Z2047⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7044 u75 75) u95 95),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R Z1098 u18 18),(R Z5473 u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2252,(R Z6004 u99 99),Z2252,Z2252⟩,⟨Z3434,(R Z7627 u111 111),Z3434,Z3434⟩,(R Z4904 u84 84)⟩,⟨⟨Z1427,Z5588,Z1427,Z1427⟩,⟨Z2507,(R Z6568 u28 28),Z2507,Z2507⟩,Z3722,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5176 u84 84),Z247,Z247⟩,⟨(R Z1844 u52 52),(R Z5730 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6878 u111 111),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u80 Z691 80),(R Z5281 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z2131 u109 109),(R Z5821 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3193 62),(R Z7158 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4847 u76 76)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2271,(R (R Z6193 u28 28) u75 75),Z2271,Z2271⟩,⟨Z3521,Z7708,Z3521,Z3521⟩,Z4930⟩,⟨⟨(R (R Z1579 u15 15) u63 63),Z5618,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R u116 (R u82 Z2599 82) 116),Z6713,(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3762,(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5096 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1713,(R Z5659 u117 117),Z1713,Z1713⟩,⟨(R u116 Z2706 116),(R (R Z6755 u75 75) u95 95),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3824⟩,⟨⟨(R u7 Z344 7),(R (R Z5221 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨(R u121 Z2957 121),(R (R Z6912 u75 75) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5310,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z2185 u122 122),(R (R Z5852 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3333,(R (R Z7283 u75 75) u104 104),Z3333,Z3333⟩,(R Z4869 u76 76)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u62 Z2354 62),(R Z6292 u77 77),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3617,(R (R Z7756 u28 28) u111 111),Z3617,Z3617⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5124 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1752,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1752,Z1752⟩,⟨(R u62 Z2781 62),(R Z6834 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3863⟩,⟨⟨(R u90 Z483 90),Z5242,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u7 Z1986 7),(R Z5775 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z6987 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4778 u76 76)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5454,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u111 111),(R Z5890 u77 77),(R (R (R Z2240 u75 75) u99 99) u111 111),(R (R (R Z2240 u75 75) u99 99) u111 111)⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1363 u28 28),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R Z6497 u95 95),Z2402,Z2402⟩,⟨Z3675,(R Z7808 u104 104),Z3675,Z3675⟩,Z5000⟩⟩,⟨⟨⟨Z161,(R Z5148 u84 84),Z161,Z161⟩,⟨Z1819,Z5711,Z1819,Z1819⟩,⟨Z2828,Z6857,Z2828,Z2828⟩,Z4203⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5265,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z2054,Z5796,Z2054,Z2054⟩,⟨(R u116 Z3114 116),Z7103,(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R Z4826 u76 76)⟩,⟨⟨(R Z1102 u18 18),(R (R Z5480 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2256,(R Z6020 u111 111),Z2256,Z2256⟩,⟨Z3443,(R (R Z7649 u28 28) u111 111),Z3443,Z3443⟩,(R Z4909 u84 84)⟩,⟨⟨Z1469,Z5592,Z1469,Z1469⟩,⟨(R u57 Z2525 57),(R (R Z6584 u95 95) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3733,(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5182 u63 63) u84 84) u127 127),Z270,Z270⟩,⟨(R u116 Z1864 116),Z5736,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2911 116),Z6888,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z2147,(R (R Z5828 u109 109) u117 117),Z2147,Z2147⟩,⟨(R u126 Z3198 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4851 u76 76) u109 109)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,(R (R Z6208 u75 75) u99 99),Z2279,Z2279⟩,⟨Z3545,(R (R Z7733 u28 28) u95 95),Z3545,Z3545⟩,Z4935⟩,⟨⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5624 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2632,Z6723,Z2632,Z2632⟩,Z3776,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5103 u84 84) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6760 u75 75),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3828⟩,⟨⟨(R u65 Z421 65),(R Z5230 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1956,(R (R Z5760 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u121 Z2961 121),(R Z6924 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z917,(R Z5429 u93 93),Z917,Z917⟩,⟨Z2189,(R Z5858 u117 117),Z2189,Z2189⟩,⟨Z3341,(R Z7335 u77 77),Z3341,Z3341⟩,(R Z4874 u76 76)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z5540 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2362 62),(R Z6416 u95 95),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3632,(R Z7765 u28 28),Z3632,Z3632⟩,Z4980⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5128 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1759,Z5695,Z1759,Z1759⟩,⟨(R u62 Z2789 62),(R (R Z6841 u28 28) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩,⟨⟨(R Z488 u76 76),(R (R Z5246 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u7 Z1995 7),Z5780,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨Z1044,(R (R Z5463 u63 63) u127 127),Z1044,Z1044⟩,⟨Z2244,(R Z5968 u77 77),Z2244,Z2244⟩,⟨Z3412,(R Z7591 u28 28),Z3412,Z3412⟩,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2459,Z6529,Z2459,Z2459⟩,⟨Z3696,(R (R Z7826 u99 99) u104 104),Z3696,Z3696⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5155 u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1825,(R (R Z5716 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6862,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z625 u15 15),Z5270,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u57 Z2089 57),(R Z5803 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u122 122),(R (R Z7132 u28 28) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R u82 Z1109 82),Z5489,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2260,Z6080,Z2260,Z2260⟩,⟨Z3456,(R (R Z7690 u28 28) u99 99),Z3456,Z3456⟩,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u62 Z1510 62),Z5602,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2548 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1893,Z5740,Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6892 u95 95),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨Z2161,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2161,Z2161⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R Z4856 u76 76)⟩,⟨⟨Z1193,(R Z5509 u93 93),Z1193,Z1193⟩,⟨Z2289,(R Z6232 u75 75),Z2289,Z2289⟩,⟨Z3574,(R (R (R Z7738 u28 28) u95 95) u111 111),Z3574,Z3574⟩,Z4955⟩,⟨⟨(R (R Z1654 u94 94) u95 95),Z5635,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u116 Z2643 116),Z6727,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3783,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5112 u84 84) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1739,(R (R Z5671 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩,Z3835⟩,⟨⟨Z444,(R (R (R Z5234 u63 63) u93 93) u127 127),Z444,Z444⟩,⟨(R Z1971 u104 104),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨Z942,Z5436,Z942,Z942⟩,⟨Z2207,(R (R Z5862 u63 63) u127 127),Z2207,Z2207⟩,⟨Z3355,(R (R Z7356 u28 28) u77 77),Z3355,Z3355⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5547 u93 93) u117 117),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u62 Z2368 62),(R Z6460 u95 95),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3644,(R Z7772 u95 95),Z3644,Z3644⟩,Z4985⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1763,(R Z5702 u117 117),Z1763,Z1763⟩,⟨(R u126 Z2812 126),(R Z6847 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3877⟩,⟨⟨(R Z515 u15 15),(R Z5254 u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z2041,Z5786,Z2041,Z2041⟩,⟨(R Z3069 u127 127),Z7023,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4808 u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5469 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2248,(R Z5989 u28 28),Z2248,Z2248⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R (R Z5581 u93 93) u117 117),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z6541 u28 28) u99 99),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3713,Z5014⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1833,(R (R Z5724 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2878,(R Z6869 u104 104),Z2878,Z2878⟩,Z4475⟩,⟨⟨(R Z675 u16 16),Z5275,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u121 Z2117 121),Z5814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z7146,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4842 u76 76)⟩,⟨⟨(R u82 Z1121 82),(R (R Z5493 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2267,(R (R Z6172 u75 75) u77 77),Z2267,Z2267⟩,⟨Z3509,(R Z7701 u95 95),Z3509,Z3509⟩,Z4925⟩,⟨⟨Z1554,(R Z5613 u117 117),Z1554,Z1554⟩,⟨(R (R Z2582 u18 18) u52 52),Z6672,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3758,Z5040⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5208 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R Z5746 u63 63) u127 127),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2942 57),(R Z6896 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5300,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z2167,(R (R Z5842 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u126 Z3304 126),(R (R (R Z7260 u75 75) u95 95) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4861 u76 76)⟩,⟨⟨Z1200,(R Z5518 u93 93),Z1200,Z1200⟩,⟨(R Z2293 u76 76),(R (R Z6256 u28 28) u77 77),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3591,(R (R Z7743 u28 28) u104 104),Z3591,Z3591⟩,Z4959⟩,⟨⟨(R u1 Z1672 1),(R (R Z5646 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R Z6738 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3789,(R (R Z5069 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5091 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z1704 65),Z5653,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2700 116),Z6744,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3808⟩,⟨⟨(R u7 Z338 7),(R Z5218 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1936,(R (R Z5751 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u121 Z2954 121),(R (R Z6907 u28 28) u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4739 u76 76)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5306 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z2177,(R Z5847 u117 117),Z2177,Z2177⟩,⟨Z3318,(R Z7268 u75 75),Z3318,Z3318⟩,(R Z4866 u76 76)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5525 u93 93),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2320,(R (R Z6276 u77 77) u104 104),Z2320,Z2320⟩,⟨Z3614,(R (R (R Z7751 u28 28) u99 99) u111 111),Z3614,Z3614⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5119 u84 84) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1749,(R (R Z5679 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u62 Z2774 62),(R Z6830 u95 95),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3860⟩,⟨⟨(R u90 Z472 90),(R Z5239 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1976 u104 104),Z5772,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3021 57),Z6976,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4775 u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5447,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u111 111),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R (R Z2237 u75 75) u99 99) u111 111),(R (R (R Z2237 u75 75) u99 99) u111 111)⟩,⟨Z3375,(R (R (R Z7378 u77 77) u99 99) u104 104),Z3375,Z3375⟩,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨Z1355,(R Z5557 u93 93),Z1355,Z1355⟩,⟨(R u126 Z2393 126),Z6492,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3658,(R (R Z7798 u99 99) u104 104),Z3658,Z3658⟩,Z4991⟩⟩,⟨⟨⟨Z141,(R (R Z5144 u84 84) u117 117),Z141,Z141⟩,⟨Z1790,Z5708,Z1790,Z1790⟩,⟨(R Z2821 u117 117),(R (R Z6853 u95 95) u111 111),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z561,Z5262,Z561,Z561⟩,⟨Z2051,(R (R Z5792 u109 109) u117 117),Z2051,Z2051⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7056 u77 77),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R Z1099 u18 18),Z5474,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z3437,(R Z7644 u28 28),Z3437,Z3437⟩,(R Z4906 u84 84)⟩,⟨⟨(R u90 Z1433 90),Z5589,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2509 57),(R Z6572 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3725,Z5022⟩⟩,⟨⟨⟨Z267,(R (R (R Z5177 u63 63) u84 84) u127 127),Z267,Z267⟩,⟨(R u116 Z1858 116),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6880,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u80 Z693 80),Z5283,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z2136,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2136,Z2136⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7167 u111 111),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z5500,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2273,(R (R Z6196 u28 28) u75 75),Z2273,Z2273⟩,⟨Z3528,(R (R Z7713 u99 99) u104 104),Z3528,Z3528⟩,Z4931⟩,⟨⟨Z1606,Z5619,Z1606,Z1606⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6715 u77 77),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3763,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5097 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1723,(R (R Z5662 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u116 Z2709 116),(R Z6756 u75 75),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3825⟩,⟨⟨(R u1 Z389 1),(R Z5222 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1945,Z5755,Z1945,Z1945⟩,⟨(R u121 Z2958 121),(R Z6919 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5311 u63 63) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z2186 u122 122),Z5854,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3335,(R (R Z7287 u75 75) u111 111),Z3335,Z3335⟩,(R Z4870 u76 76)⟩,⟨⟨Z1235,(R (R Z5534 u93 93) u109 109),Z1235,Z1235⟩,⟨(R u62 Z2356 62),Z6404,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3618,(R (R Z7759 u28 28) u104 104),Z3618,Z3618⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5125 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1753,Z5691,Z1753,Z1753⟩,⟨(R u62 Z2783 62),Z6835,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3864⟩,⟨⟨Z484,(R Z5243 u117 117),Z484,Z484⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6988,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5457,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),Z5956,(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,⟨Z3386,(R (R Z7588 u28 28) u95 95),Z3386,Z3386⟩,(R Z4889 u76 76)⟩,⟨⟨(R Z1364 u28 28),(R Z5566 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2412,(R Z6500 u95 95),Z2412,Z2412⟩,⟨Z3677,(R (R Z7809 u104 104) u111 111),Z3677,Z3677⟩,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,(R Z5150 u84 84),Z162,Z162⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨Z2829,(R Z6858 u104 104),Z2829,Z2829⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5266,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z2055,(R Z5798 u117 117),Z2055,Z2055⟩,⟨(R u116 Z3115 116),(R Z7118 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4828 u76 76)⟩,⟨⟨(R u82 Z1103 82),(R Z5482 u109 109),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2257,Z6028,Z2257,Z2257⟩,⟨Z3451,(R Z7662 u104 104),Z3451,Z3451⟩,(R Z4910 u84 84)⟩,⟨⟨Z1470,Z5595,Z1470,Z1470⟩,⟨(R u121 Z2535 121),(R (R Z6592 u95 95) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735,(R Z5029 u109 109)⟩⟩,⟨⟨⟨Z291,(R (R Z5183 u84 84) u117 117),Z291,Z291⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5737 u63 63) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u116 Z2917 116),Z6889,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5292,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z2151,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2151,Z2151⟩,⟨(R u126 Z3201 126),(R Z7223 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4852 u76 76)⟩,⟨⟨(R u7 Z1148 7),Z5506,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z6212 u75 75),Z2280,Z2280⟩,⟨Z3546,(R (R (R Z7734 u28 28) u95 95) u99 99),Z3546,Z3546⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u80 Z1649 80),(R Z5625 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2635 u52 52),(R Z6724 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778,(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5109 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6767 u77 77),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3829⟩,⟨⟨(R u65 Z422 65),(R (R Z5231 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1957,(R Z5761 u109 109),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R (R Z6925 u77 77) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z926,(R (R (R Z5430 u63 63) u93 93) u127 127),Z926,Z926⟩,⟨Z2194,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2194,Z2194⟩,⟨Z3351,(R (R Z7338 u77 77) u104 104),Z3351,Z3351⟩,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2364 62),Z6428,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3633,(R (R Z7767 u28 28) u111 111),Z3633,Z3633⟩,Z4982⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5129 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨(R u62 Z2790 62),(R Z6842 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩,⟨⟨Z497,Z5247,Z497,Z497⟩,⟨(R u7 Z1996 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),(R Z6997 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4801 u76 76)⟩,⟨⟨Z1046,(R Z5465 u109 109),Z1046,Z1046⟩,⟨Z2245,Z5980,Z2245,Z2245⟩,⟨Z3413,(R (R Z7592 u28 28) u104 104),Z3413,Z3413⟩,(R Z4895 u76 76)⟩,⟨⟨(R Z1389 u95 95),(R (R Z5573 u93 93) u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2475 u64 64),Z6532,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3708,(R (R Z7827 u99 99) u111 111),Z3708,Z3708⟩,Z5010⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1827,Z5718,Z1827,Z1827⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z6864 u99 99) u104 104),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨Z652,Z5271,Z652,Z652⟩,⟨(R u57 Z2091 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4838 u76 76)⟩,⟨⟨Z1112,(R Z5490 u117 117),Z1112,Z1112⟩,⟨Z2261,(R Z6092 u111 111),Z2261,Z2261⟩,⟨Z3498,(R (R Z7692 u28 28) u104 104),Z3498,Z3498⟩,Z4922⟩,⟨⟨(R u62 Z1515 62),(R Z5604 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2556 u117 117),(R (R Z6644 u99 99) u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3750,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5190 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5741,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5297 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2162,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2162,Z2162⟩,⟨(R u126 Z3301 126),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z1195,(R Z5515 u93 93),Z1195,Z1195⟩,⟨(R Z2290 u76 76),(R Z6244 u77 77),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3575,(R (R Z7740 u28 28) u95 95),Z3575,Z3575⟩,Z4956⟩,⟨⟨Z1659,(R (R Z5637 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u116 Z2644 116),(R Z6731 u75 75),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3784,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5113 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1740,Z5673,Z1740,Z1740⟩,⟨Z2740,(R Z6809 u95 95),Z2740,Z2740⟩,Z3837⟩,⟨⟨Z453,Z5235,Z453,Z453⟩,⟨(R Z1972 u104 104),Z5768,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6967,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4771 u76 76)⟩,⟨⟨Z943,Z5440,Z943,Z943⟩,⟨Z2210,(R Z5863 u117 117),Z2210,Z2210⟩,⟨Z3357,(R (R (R Z7357 u28 28) u77 77) u104 104),Z3357,Z3357⟩,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z5548 u93 93),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u126 Z2386 126),(R Z6468 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,(R (R (R Z7777 u95 95) u99 99) u104 104),Z3645,Z3645⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1764,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1764,Z1764⟩,⟨(R u126 Z2813 126),(R Z6848 u95 95),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3878⟩,⟨⟨(R Z519 u15 15),Z5255,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z2042,(R (R Z5787 u63 63) u127 127),Z2042,Z2042⟩,⟨Z3071,(R Z7027 u104 104),Z3071,Z3071⟩,(R Z4810 u76 76)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5470,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2249,(R Z5992 u28 28),Z2249,Z2249⟩,⟨Z3425,(R Z7601 u95 95),Z3425,Z3425⟩,(R Z4901 u76 76)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u80 Z2493 80),(R (R Z6549 u28 28) u104 104),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3715,Z5016⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5165 u84 84) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1836,(R Z5725 u109 109),Z1836,Z1836⟩,⟨Z2888,(R Z6874 u104 104),Z2888,Z2888⟩,Z4491⟩,⟨⟨(R Z676 u16 16),(R (R Z5276 u63 63) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u121 Z2119 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3183 62),(R Z7147 u104 104),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R Z4843 u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5494,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2268,(R Z6184 u75 75),Z2268,Z2268⟩,⟨Z3512,(R Z7704 u95 95),Z3512,Z3512⟩,Z4926⟩,⟨⟨Z1558,Z5614,Z1558,Z1558⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z6680 u104 104) u111 111),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3759,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5209,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1924,(R Z5747 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R Z6898 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5301,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2169,(R Z5843 u117 117),Z2169,Z2169⟩,⟨(R u126 Z3305 126),(R (R Z7261 u75 75) u95 95),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4862 u76 76)⟩,⟨⟨Z1203,(R Z5519 u93 93),Z1203,Z1203⟩,⟨(R Z2294 u76 76),(R (R Z6260 u77 77) u95 95),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3609,(R Z7744 u28 28),Z3609,Z3609⟩,Z4960⟩,⟨⟨(R u65 Z1692 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),(R Z6739 u95 95),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3801,(R Z5071 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24462 ok24462)
