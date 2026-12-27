import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411708939) (lf 7305793455477668479024) (lf 57349)) (node (lf 1062946280693858444) (lf 8265042159511796252716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106603593) (lf 117661971955796) (lf 48934106603593) (lf 48934106603593)) (node (lf 958525) (lf 891787498916200456) (lf 958525) (lf 958525))) (node (node (lf 647199) (lf 8486276978811053899804) (lf 7453376426261984362564) (lf 647199)) (node (lf 2039993) (lf 8043681236124437119030) (lf 2039993) (lf 2039993)) (node (lf 14967062742) (lf 981902373625217110) (lf 14967062742) (lf 14967062742)) (node (lf 3227927) (lf 855768601528057876) (lf 3227927) (lf 3227927))) (node (node (lf 101165137297544) (lf 8265105201110486532124) (lf 101165137297544) (lf 101165137297544)) (node (lf 56630687899719) (lf 15033172026) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 137998641659924) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 792718202718519322) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 15301640232) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502259728) (lf 8486466149786613104704) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419363505) (lf 138002669437008) (lf 141303419363505) (lf 141303419363505)) (node (lf 3424627) (lf 7674737337554715590692) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 1026926274868150283) (lf 108864403341382) (lf 1597603)) (node (lf 11215908654132547092496) (lf 8265096202707324796972) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232909840411) (lf 125358956118106) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018097) (lf 828743704692031500) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570224147) (lf 954848888547131420) (lf 936857580050448454) (lf 5570224147)) (node (lf 12886466742) (lf 8043735279319965663286) (lf 12886466742) (lf 12886466742)) (node (lf 1153045214564942032) (lf 8855446081551400173658) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 1044949472692011028) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 1080981565829988410) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1130496975293464602) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490133) (lf 8191291202118238208026) (lf 3490133) (lf 3490133))) (node (node (lf 56628540153895) (lf 119853881704488) (lf 56628540153895) (lf 56628540153895)) (node (lf 102157552558725185994768402) (lf 9150611986836148224064) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 999900283486847014) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 1008926169741606923) (lf 127556637884486) (lf 11074117765)) (node (lf 12282388627) (lf 981879283881033772) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 16107044970) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 104463000141836) (lf 3326211) (lf 3326211))) (node (node (lf 10182981046450943836164) (lf 8486367050803601473564) (lf 1071984268622544976) (lf 10182981046450943836164)) (node (lf 5570601027) (lf 8855419040162426601526) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 9150621011627589025888) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326251) (lf 891813891356016662) (lf 3326251) (lf 3326251))) (node (node (lf 86321998758028) (lf 1026915279751708712) (lf 86321998758028) (lf 86321998758028)) (node (lf 128106595147913) (lf 131948912394298) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194667) (lf 138002265882656) (lf 7584194667) (lf 7584194667)) (node (lf 3318163) (lf 15570763808) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 7822239236948668891180) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 8412670170690432434248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 7674584199774221926408) (lf 958565) (lf 958565)) (node (lf 963856087935844363) (lf 828759099868315690) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 13422895236) (lf 10469310492) (lf 999906882167226436) (lf 13422895236)) (node (lf 105015777091735) (lf 954863182198292534) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 8412724220483030745172) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 891813890684928012) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 55531042021381) (lf 1026926274868150330) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 882790193923620890) (lf 3506491) (lf 3506491))) (node (node (lf 10625756950164884652048) (lf 12885426216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1786059) (lf 123158187999296) (lf 1786059) (lf 1786059)) (node (lf 7449960527) (lf 1130512369530224682) (lf 7449960527) (lf 7449960527)) (node (lf 3391851) (lf 130849266401312) (lf 3391851) (lf 3391851))) (node (node (lf 90673421184014633310388236) (lf 1080958476085575724) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 103367511432038939215151174) (lf 9150566955237920948296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 936849886690279432) (lf 16577781975) (lf 16577781975)) (node (lf 136347495235595) (lf 936842186887659562) (lf 136347495235595) (lf 136347495235595))))) (node (node (node (node (lf 548869) (lf 7114014731) (lf 7674737344151785357360) (lf 548869)) (node (lf 1958065) (lf 9150485875051465343020) (lf 1958065) (lf 1958065)) (node (lf 66526426882121) (lf 126458065109076) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711431637323710524) (lf 936823495189987336) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3288473613) (lf 819740897981153308) (lf 1044943978355015748) (lf 3288473613)) (node (lf 1414163272303001642) (lf 8855337975369133785142) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332690051105) (lf 1008923971389489238) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 6493992585651732906004) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 9150548916650155622428) (lf 32437539397651) (lf 32437539397651)) (node (lf 98531217821732469624815622) (lf 16107044922) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 137998642118676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 127555698114586) (lf 3342667) (lf 3342667))) (node (node (lf 55528357437477) (lf 963886874261880872) (lf 55528357437477) (lf 55528357437477)) (node (lf 132506252353737) (lf 8265123235300205346880) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 130854232694894) (lf 132506789224625) (lf 132506789224625)) (node (lf 3408249) (lf 1071984265669754916) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 14362001419) (lf 122058542874718) (lf 1409359877)) (node (lf 12953460909) (lf 8855392013067104190508) (lf 12953460909) (lf 12953460909)) (node (lf 12765561280206010400794) (lf 136354072559706) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952513) (lf 7453151215494289850380) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013707411) (lf 1026906483658801180) (lf 127556637098054) (lf 12013707411)) (node (lf 175926223011872) (lf 954863183674900534) (lf 175926223011872) (lf 175926223011872)) (node (lf 140752589668560) (lf 8855464095949909688410) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 855768601662275606) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 1035913683316555804) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852103) (lf 1035947767908483130) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084363) (lf 1130511268944838682) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178841) (lf 127554489204768) (lf 3178841) (lf 3178841))) (node (node (lf 10847144912192639614982) (lf 1035951066443415592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295916691) (lf 116561655005256) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439)) (node (lf 3383707) (lf 909831589474156582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 123152416636939) (lf 114361558040656) (lf 13221798021)) (node (lf 12416491669) (lf 8855446056262632734764) (lf 12416491669) (lf 12416491669)) (node (lf 6241869853) (lf 8265105231896812109908) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 1044925282898968588) (lf 3514795) (lf 3514795))) (node (node (lf 14295408787) (lf 109961632350236) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 1026920777712959542) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426148) (lf 1035953265735155812) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522861) (lf 936853186164686870) (lf 3522861) (lf 3522861))) (node (node (lf 120956816359564) (lf 1116987273641295912) (lf 120956816359564) (lf 120956816359564)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194605) (lf 138001461313572) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 114361960628256) (lf 3490145) (lf 3490145))) (node (node (lf 10994736881380117200906) (lf 8855256905078282829868) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330671253) (lf 9150539933640156676168) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495)) (node (lf 85769020735499) (lf 104465954062378) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 614411) (lf 1008892084880736284) (lf 999907981678854214) (lf 614411)) (node (lf 9076653869361651925158) (lf 1080963973643714614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 9150593983432754987092) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 127555697999884) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 10469851164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125907571876035) (lf 13422362682) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238163494748198) (lf 138001461084168) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 999883785980084250) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 1008911876090232872) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 131954281152576) (lf 5436465223) (lf 5436465223)) (node (lf 16108085478) (lf 101166881873968) (lf 16108085478) (lf 16108085478)) (node (lf 3539307) (lf 7305658340891777351716) (lf 3539307) (lf 3539307))) (node (node (lf 97318390292645) (lf 7822284272944942678060) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 8855446071655795523656) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929)) (node (lf 11543085067) (lf 882806693846089776) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548883) (lf 900825483422728203) (lf 936845485422542896) (lf 548883)) (node (lf 1564839) (lf 123156845821996) (lf 1564839) (lf 1564839)) (node (lf 66526963769417) (lf 119861129461846) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 1071984263790706696) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 7822239228152575868956) (lf 1044949475913236548) (lf 5435957257)) (node (lf 1414162721943142426) (lf 119858981978166) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332555800609) (lf 8855464093750886432854) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490077) (lf 104465953882132) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603027) (lf 981870487788011548) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007083520195) (lf 1008922871206674490) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905372803303) (lf 1130494776001740822) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260753) (lf 999903581216423962) (lf 3260753) (lf 3260753))) (node (node (lf 15369281699) (lf 116555346772008) (lf 15369281699) (lf 15369281699)) (node (lf 16107962577) (lf 8855419045659984740416) (lf 16107962577) (lf 16107962577)) (node (lf 9445818464107209818288) (lf 111063426048074) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3506553) (lf 7305703377987562766374) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 868359) (lf 936856486981271620) (lf 4630618117)) (node (lf 131954281685164) (lf 8412679162496524402732) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610245066955) (lf 131956428636256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 1044916486805815308) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1116978477548388380) (lf 936859779073704010) (lf 14161207443)) (node (lf 106115624272048) (lf 8265105215404137693238) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181475939) (lf 1080983764853407834) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 891795194289324054) (lf 3408169) (lf 3408169))) (node (node (lf 33537050976269) (lf 94561892663336) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120437257) (lf 1026943867054456890) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 891809487940616224) (lf 3359067) (lf 3359067))) (node (node (lf 26940786663461) (lf 1117019159478976552) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 125357748158536) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419)) (node (lf 3506559) (lf 7453376409769309945894) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 1080989262411497483) (lf 15570763864) (lf 319495)) (node (lf 11946721428) (lf 1035922479409578028) (lf 11946721428) (lf 11946721428)) (node (lf 12839366271999406669852) (lf 8855401042256591503444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))) (node (node (lf 1286293) (lf 8265042150715703230492) (lf 1286293) (lf 1286293)) (node (lf 15235342531) (lf 1116992771199942710) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 1117019159479009382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359031) (lf 1071961174986047510) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 1116992771199516712) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 8412616123096857378880) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 138001058676774) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 891820483057057824) (lf 3424613) (lf 3424613))) (node (node (lf 33538393350187) (lf 11543199788) (lf 33538393350187) (lf 33538393350187)) (node (lf 990909030104334484) (lf 963880278534307912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974935) (lf 828759097586614280) (lf 974935) (lf 974935)) (node (lf 94560953106439) (lf 999900283755282474) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 9887652990688889487364) (lf 774704901707366428) (lf 999910180702109770) (lf 9887652990688889487364)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 9150611997831264501844) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 127556100653068) (lf 3326223) (lf 3326223))) (node (node (lf 117659959222418) (lf 8043735265026314502172) (lf 117659959222418) (lf 117659959222418)) (node (lf 125907571875973) (lf 1008916274136809530) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 138004279656456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 7305676349792728727578) (lf 3522881) (lf 3522881))) (node (node (lf 3422904355) (lf 1116998268757737512) (lf 3422904355) (lf 3422904355)) (node (lf 6375989323) (lf 8265096213702441074752) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 1130512369932877872) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375473) (lf 828759099465662500) (lf 3375473) (lf 3375473))) (node (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804116066455) (lf 8855464086054305038408) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307144792) (lf 104462732165128) (lf 206716307144792) (lf 206716307144792)) (node (lf 1116987273641295883) (lf 999900284157935664) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 1335429) (lf 963875879145439243) (lf 127555160703024) (lf 1335429)) (node (lf 35737416605737) (lf 131952938975276) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 14362165334) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 6051198665889813790732) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1204243) (lf 8486322014807327686684) (lf 909835982286176326) (lf 1204243)) (node (lf 4362575917) (lf 12214681654) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600452128) (lf 1117010363385987158) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244321) (lf 909831588266197012) (lf 3244321) (lf 3244321))) (node (node (lf 119857237680274) (lf 8486511165991677591580) (lf 119857237680274) (lf 119857237680274)) (node (lf 126457260597442) (lf 1117009263874179130) (lf 126457260597442) (lf 126457260597442)) (node (lf 132506789388489) (lf 1130514567211335702) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375445) (lf 7674737332057157451802) (lf 3375445) (lf 3375445))) (node (node (lf 15369281669) (lf 1117010363385823272) (lf 15369281669) (lf 15369281669)) (node (lf 6107603027) (lf 1008911876761583680) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 138003609010270) (lf 958547) (lf 958547)) (node (lf 3375485) (lf 891813892429758502) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 909835988728627270) (lf 10000343173)) (node (lf 1499315) (lf 9150548925446248644652) (lf 1499315) (lf 1499315)) (node (lf 9224371956933029675210) (lf 131956697071716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 7896071240443822080028) (lf 1071984268219891786) (lf 1220629)) (node (lf 140750441873584) (lf 8265123229802647207990) (lf 140750441873584) (lf 140750441873584)) (node (lf 15369789635) (lf 8855464099248444571744) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 8781415873493153955862) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663780156267462668) (lf 954857684640038952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147973) (lf 1117018059967332410) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355938164705535279146) (lf 138000118136864) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539291) (lf 12752191520) (lf 3539291) (lf 3539291))) (node (node (lf 10920688686960707141640) (lf 819749694074175532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 51132995625029) (lf 136352864600136) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 7305604282303086018568) (lf 1859763) (lf 1859763)) (node (lf 819740897712504843) (lf 1044946175365038118) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 9740205138888510980100) (lf 774704900767809564) (lf 130857454469230) (lf 9740205138888510980100)) (node (lf 1396180759362289702) (lf 9150666019036560490540) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305045) (lf 8486484175180238897236) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 1044928581433901068) (lf 3326217) (lf 3326217))) (node (node (lf 1745045) (lf 8855337961075482624028) (lf 1745045) (lf 1745045)) (node (lf 1613893) (lf 954868679756480570) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040484) (lf 1130480481410842632) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359035) (lf 127553415872534) (lf 3359035) (lf 3359035))) (node (node (lf 35736342732817) (lf 125351036928040) (lf 35736342732817) (lf 35736342732817)) (node (lf 12175328519692063694858) (lf 9150485886046581620800) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856929871) (lf 137999850078246) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359079) (lf 127556636950560) (lf 3359079) (lf 3359079))) (node (node (lf 26941055082509) (lf 1008900880973905964) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 8412697192288196706376) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 792708307113869320) (lf 7986667575) (lf 7986667575)) (node (lf 116553870016523) (lf 104465013866538) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 11543879812) (lf 7822194192156302082076) (lf 122058542137432) (lf 11543879812)) (node (lf 136902151184567) (lf 9150449851752004452406) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373654) (lf 1080980466318524500) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277077) (lf 127552744783884) (lf 3277077) (lf 3277077))) (node (node (lf 12416360585) (lf 954848890023739420) (lf 12416360585) (lf 12416360585)) (node (lf 1026930679425286276) (lf 1117002666804314170) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 127008828350631) (lf 1130493675819008012) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 8191120065332397817882) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 14227767336) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 9150539929242110165056) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 1130534360165761072) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3482023) (lf 1044931881579446308) (lf 3482023) (lf 3482023))) (node (node (lf 792728653582860428) (lf 9150449846254446313516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108003719927611542) (lf 9150620998433449492552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477880) (lf 882780299661443080) (lf 140754200477880) (lf 140754200477880)) (node (lf 981884780365135883) (lf 891817191635730480) (lf 981884780365135883) (lf 981884780365135883)))))) (node (node (node (node (node (lf 90117) (lf 475147) (lf 7674728336952530599984) (lf 90117)) (node (lf 1450155) (lf 8412616112101741101100) (lf 1450155) (lf 1450155)) (node (lf 66526426882133) (lf 119860995244116) (lf 66526426882133) (lf 66526426882133)) (node (lf 893021) (lf 8191246156226359771144) (lf 893021) (lf 893021))) (node (node (lf 9961593097067841011718) (lf 774704904928591900) (lf 7674737355146901635140) (lf 9961593097067841011718)) (node (lf 16711688377) (lf 8265042165009354391606) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 9150566962934502342742) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 693635712381304852) (lf 3277079) (lf 3277079))) (node (node (lf 12349259912) (lf 8486466129995403804700) (lf 12349259912) (lf 12349259912)) (node (lf 56630687883331) (lf 15301640250) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 1130494775867523092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 104465953931290) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 868392) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540187664) (lf 963875880487796800) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856721) (lf 12348989528) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473779) (lf 891802892078989348) (lf 3473779) (lf 3473779)))) (node (node (node (lf 106663500726404) (lf 105560230330379) (lf 111063426596938) (lf 106663500726404)) (node (lf 11216124826914660876304) (lf 8412670155297269645356) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765570287955625001034) (lf 126458467762266) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018081) (lf 855765302456254476) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 963856087936090140) (lf 8191291226307494019142) (lf 5570256915)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 9150593986731289870426) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162407) (lf 127553281654804) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521691) (lf 1026906484061798428) (lf 51129505521691) (lf 51129505521691)) (node (lf 44535120453701) (lf 1117010363385823290) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 1130500273828397082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 1071941381092212762) (lf 3359063) (lf 3359063))) (node (node (lf 10846928731713944436742) (lf 1080983764853276712) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14430150867) (lf 1035933474525855808) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 1130517868967493702) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 127555698212902) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 119853881704459) (lf 1071965575314260038) (lf 13221601413)) (node (lf 12416606373) (lf 8855419034664868462636) (lf 12416606373) (lf 12416606373)) (node (lf 1810525) (lf 16643981418) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935))) (node (node (lf 1243039678052057092) (lf 864776897476165660) (lf 1071978764487606360) (lf 1243039678052057092)) (node (lf 5033746499) (lf 8486511180285328752694) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1080987063388291168) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 936849887629803542) (lf 3391789) (lf 3391789))) (node (node (lf 120956816408724) (lf 1035922479140667432) (lf 120956816408724) (lf 120956816408724)) (node (lf 128107132035269) (lf 136347495776314) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742821) (lf 138003608223776) (lf 7315742821) (lf 7315742821)) (node (lf 3342687) (lf 130854232637472) (lf 3342687) (lf 3342687))) (node (node (lf 58827831877675) (lf 7896026213243641315372) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632852) (lf 8486457146985404858440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 738665111585325064) (lf 958549) (lf 958549)) (node (lf 981870486713761803) (lf 7305703380186586021930) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 106507) (lf 954848888546983964) (lf 127556503715908) (lf 106507)) (node (lf 101717107859607) (lf 963870381587251254) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 8486511196778003169364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 909828289194442764) (lf 3293453) (lf 3293453))) (node (node (lf 30238650327059) (lf 123155772080156) (lf 30238650327059) (lf 30238650327059)) (node (lf 11953868501719538221060) (lf 105560230330426) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 1130496974085505032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 891797393312579610) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919820304) (lf 954868679756480552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14631395522) (lf 125357211287616) (lf 14631395522) (lf 14631395522)) (node (lf 7449927759) (lf 1130514568553513002) (lf 7449927759) (lf 7449927759)) (node (lf 3441003) (lf 1071978764487606304) (lf 3441003) (lf 3441003))) (node (node (lf 90673421238059478307651596) (lf 1116987273641410604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038939215151126) (lf 8412724213885960978504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 101164197281800) (lf 16577781943) (lf 16577781943)) (node (lf 819749693805658123) (lf 1044949474168406058) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 155659) (lf 131948912001035) (lf 891809489148756016) (lf 155659)) (node (lf 1400999) (lf 116559775957036) (lf 1400999) (lf 1400999)) (node (lf 53332287332425) (lf 14227947604) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 1044949471886704648) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 7084369465202851627036) (lf 1044946177378304068) (lf 5435957261)) (node (lf 1414163272303001626) (lf 9150485880549023481910) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332690018385) (lf 8855446079352376918102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 828753600833699860) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768226848774) (lf 16643981370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 1130525562193559572) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178833) (lf 1071957876719599642) (lf 3178833) (lf 3178833))) (node (node (lf 10773096719422698307588) (lf 981901273039798312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131956429430984) (lf 8412697187890150195264) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818464107210014928) (lf 138004682702958) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3424633) (lf 828755801064947750) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 14630469643) (lf 15570813112) (lf 2483101701)) (node (lf 16174686381) (lf 9150539918246993887276) (lf 16174686381) (lf 16174686381)) (node (lf 12765570287405265141786) (lf 125359358771296) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248821441) (lf 7674512144379207122956) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 1035913683047759900) (lf 1071965570348023878) (lf 14161191059)) (node (lf 1441187618913386528) (lf 8855392018564662329398) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 140752589652176) (lf 9150612001129799385178) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309863) (lf 7674539171474529533974) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477269) (lf 8855473069064303984668) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535120453641) (lf 119853881704506) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084331) (lf 1130512368456482842) (lf 61030211084331) (lf 61030211084331)) (node (lf 3227993) (lf 101166881308704) (lf 3227993) (lf 3227993))) (node (node (lf 127005875298467) (lf 1117015860944044072) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698602707) (lf 117661166649416) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651)) (node (lf 3408255) (lf 1071961176059789350) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7231862348606289805445) (lf 1080987063388209163) (lf 127557308973136) (lf 7231862348606289805445)) (node (lf 12349489316) (lf 9150593961442522431532) (lf 12349489316) (lf 12349489316)) (node (lf 6510321749) (lf 8412679184486756958292) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 7822320292945868685340) (lf 10537312403) (lf 10537312403)) (node (lf 15235326147) (lf 8855464076158700388406) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 8855473108646722584676) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178801) (lf 104463671689238) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 864791188308672552) (lf 2214846491) (lf 2214846491)) (node (lf 1044949476249747652) (lf 7896107289032050409536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693613) (lf 1130496976098770982) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 12751405088) (lf 3514795) (lf 3514795))) (node (node (lf 11544125602) (lf 9150404810258172526636) (lf 11544125602) (lf 11544125602)) (node (lf 120960574963908) (lf 8043744296414825070664) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121147479) (lf 7674593206973476683784) (lf 8121147479) (lf 8121147479)) (node (lf 1080949679992307723) (lf 891813892698193962) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1155085) (lf 1080949679992406044) (lf 127556637933638) (lf 1155085)) (node (lf 9076653869361651925142) (lf 1116992771199549494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338127) (lf 8486529211176512684116) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 1071957875780075532) (lf 3244303) (lf 3244303))) (node (node (lf 14429642899) (lf 131951865233436) (lf 14429642899) (lf 14429642899)) (node (lf 125908377182403) (lf 954873077803057210) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 1130512367248523272) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 1071941381091754010) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 138001058758704) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 747687704002871332) (lf 3285391) (lf 3285391))) (node (node (lf 97318390292621) (lf 7896071249239915102252) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068487) (lf 9150593976835685220424) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583256) (lf 882809989696618504) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 963864884028997643) (lf 891813893100847152) (lf 963864884028997643) (lf 963864884028997643))))) (node (node (node (node (lf 548899) (lf 12885426183) (lf 8191291214212866113584) (lf 548899)) (node (lf 1958055) (lf 125355869110316) (lf 1958055) (lf 1958055)) (node (lf 12691792317210438565960) (lf 123159664394326) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105565) (lf 5534689831825006821388) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 8043600157037493141532) (lf 127556502880324) (lf 3288604689)) (node (lf 4362575931) (lf 123157516910646) (lf 4362575931) (lf 4362575931)) (node (lf 53332287299617) (lf 1035945569153761366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522845) (lf 936849887495585812) (lf 3522845) (lf 3522845))) (node (node (lf 10470252690) (lf 8855419025868775440412) (lf 10470252690) (lf 10470252690)) (node (lf 127008023060679) (lf 1026937269984591930) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1130496975025029142) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293521) (lf 127556100767770) (lf 3293521) (lf 3293521))) (node (node (lf 11611185285) (lf 1117009263874179112) (lf 11611185285) (lf 11611185285)) (node (lf 131956429430984) (lf 9150566950839874437184) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818464106941382832) (lf 138002266832970) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3539321) (lf 792724799788285990) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 868363) (lf 107764488273988) (lf 4630683653)) (node (lf 1466419) (lf 8486466138791496826924) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 136354475212896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 7379562406379015110684) (lf 999910174259609674) (lf 12013756563)) (node (lf 1153027620231119024) (lf 8486466144289054965814) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806339) (lf 1117012562409242714) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 999881586956828694) (lf 3457321) (lf 3457321))) (node (node (lf 85835946946058649289785356) (lf 864785690750451752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166948361) (lf 1117015860944044090) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 138004279803930) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 96762929217568) (lf 3391835) (lf 3391835))) (node (node (lf 22542605918217) (lf 131948912394280) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 126457259802696) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403)) (node (lf 3539327) (lf 7674737338654227218470) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 1117018059967332363) (lf 130854232637528) (lf 581639)) (node (lf 12349374612) (lf 8855473077860397006892) (lf 12349374612) (lf 12349374612)) (node (lf 15101305051) (lf 9150548947436481200212) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 855777397084340236) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 8412616103305648078876) (lf 14295474325) (lf 14295474325)) (node (lf 14161633475) (lf 9150666024534118629430) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 9150666050922397696102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408183) (lf 8191246163922941165590) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 105557411708968) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 8486403099391829803072) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 138001461329958) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 936856480001851424) (lf 3457381) (lf 3457381))) (node (node (lf 26941055131661) (lf 954857684640153644) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960574849172) (lf 8855401035659521736776) (lf 120960574849172) (lf 120960574849172)) (node (lf 974903) (lf 7231916385199915925512) (lf 974903) (lf 974903)) (node (lf 94560953106443) (lf 127555698245674) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 95118293049477) (lf 7084324429206577840156) (lf 114361960693840) (lf 95118293049477)) (node (lf 1515703) (lf 8043645207327418089526) (lf 1515703) (lf 1515703)) (node (lf 6376087583) (lf 1035944469642133588) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 1071961174314958860) (lf 3178773) (lf 3178773))) (node (node (lf 10134659209) (lf 8265096193911231774748) (lf 10134659209) (lf 10134659209)) (node (lf 125908377182341) (lf 1026930672914726970) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 1130484879725854732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 13422362664) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 8412670166292385923136) (lf 7449731147) (lf 7449731147)) (node (lf 62129722499121) (lf 1130514568956166192) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408241) (lf 855780697229885476) (lf 3408241) (lf 3408241))) (node (node (lf 130304007577765) (lf 8486367059599694495788) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 9150611991234194735176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 127556100620296) (lf 141303956185273) (lf 141303956185273)) (node (lf 864791188308672523) (lf 127555698294832) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 1597573) (lf 981890277923356683) (lf 1071953475720118320) (lf 1597573)) (node (lf 62125695672361) (lf 136350985551916) (lf 62125695672361) (lf 62125695672361)) (node (lf 52233044189211) (lf 131955757547606) (lf 52233044189211) (lf 52233044189211)) (node (lf 25636552814) (lf 6124985642184786214924) (lf 25636552814) (lf 25636552814))) (node (node (lf 1543675923) (lf 864776894657544220) (lf 8191264204709729747014) (lf 1543675923)) (node (lf 4362575901) (lf 131953610063926) (lf 4362575901) (lf 4362575901)) (node (lf 12986944727638820388896) (lf 9150666042126304673878) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 936853186030469140) (lf 3277089) (lf 3277089))) (node (node (lf 14631002258) (lf 1008892085552283676) (lf 14631002258) (lf 14631002258)) (node (lf 1035945575462789314) (lf 1008923970718318650) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899593) (lf 1130534358420930582) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391829) (lf 8781541976481743814682) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933443) (lf 9150593972437638709312) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 15570813045) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 909828290939273254) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 116555346771979) (lf 936857586492899398) (lf 11074084997)) (node (lf 1466531) (lf 8265123224305089069100) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 136354743648356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 855768600991186956) (lf 3260675) (lf 3260675))) (node (node (lf 46731190509587) (lf 8043645193033766928412) (lf 999913472794493008) (lf 46731190509587)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 9150612004428334268512) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 855780696290361366) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 963864884028997672) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 126450951569466) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355929156955920744490) (lf 138000520839200) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3178845) (lf 108863999754272) (lf 3178845) (lf 3178845))) (node (node (lf 1333091880732508196) (lf 7084369473998944649260) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51133264076869) (lf 7896161336625625464904) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 891787497707929608) (lf 1728691) (lf 1728691)) (node (lf 85765799510027) (lf 1044949473899970598) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 79791760605864921497911300) (lf 819740897712603164) (lf 891820491110137924) (lf 79791760605864921497911300)) (node (lf 1396180759362289686) (lf 864791188308705334) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15101304989) (lf 981901274113589332) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 792710506137124876) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 9150485866255372320796) (lf 10537312389) (lf 10537312389)) (node (lf 55530236715075) (lf 963875879145439290) (lf 55530236715075) (lf 55530236715075)) (node (lf 1044961022799544484) (lf 1130488177992351752) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391803) (lf 8781650060673777647638) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777233) (lf 126450682773544) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385788735498) (lf 116561118134336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 1130525563401519142) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 114355115524128) (lf 3424615) (lf 3424615))) (node (node (lf 59926672416781) (lf 1026915279751823404) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106488855) (lf 8486484168583169130568) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 104465953783816) (lf 16712130791) (lf 16712130791)) (node (lf 119852807553035) (lf 1044942877098541098) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 11544002701) (lf 7895981168451274506268) (lf 15570813016) (lf 11544002701)) (node (lf 16711622839) (lf 109963377180726) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373654) (lf 1117009263874359380) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326229) (lf 1071984264059142156) (lf 3326229) (lf 3326229))) (node (node (lf 101165137297544) (lf 8855392004271011168284) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412670170696942895236) (lf 14227767354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 1130496974353940492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 1044928582373425178) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 14362001448) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 8043744292016778559552) (lf 1712209) (lf 1712209)) (node (lf 1657386792527724592) (lf 12752191605) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3539313) (lf 104465954013220) (lf 3539313) (lf 3539313))) (node (node (lf 1062946280693907620) (lf 109962706092076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568553853078) (lf 1080973869248757832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708339384) (lf 1044942874816839688) (lf 136905708339384) (lf 136905708339384)) (node (lf 1008906378532012043) (lf 936853187909517360) (lf 1008906378532012043) (lf 1008906378532012043)))))) (node (node (node (node (node (lf 155653) (lf 119852807700491) (lf 882802289893998640) (lf 155653)) (node (lf 1450151) (lf 8486403088396713525292) (lf 1450151) (lf 1450151)) (node (lf 53332287348809) (lf 123159530176596) (lf 53332287348809) (lf 53332287348809)) (node (lf 892989) (lf 1044943974328483848) (lf 892989) (lf 892989))) (node (node (lf 1140957193) (lf 8855211860285916020764) (lf 891820484265033796) (lf 1140957193)) (node (lf 33539064487979) (lf 8412616117599299239990) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332690051161) (lf 8412724221582542372950) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293463) (lf 104463537012756) (lf 3293463) (lf 3293463))) (node (node (lf 12349243528) (lf 963856089278496796) (lf 12349243528) (lf 12349243528)) (node (lf 98530627489893313900199942) (lf 15435874362) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1130496974890811412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 909828290133966874) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 16107044904) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078771728) (lf 8855401031261475225664) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057856689) (lf 16845832280) (lf 132507057856689) (lf 132507057856689)) (node (lf 3252619) (lf 936838888352776228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 1080969471201902603) (lf 114361961480272) (lf 1089541)) (node (lf 11216124835161333661712) (lf 8486457131592242069548) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12765570287955625000986) (lf 14630600794) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018049) (lf 7231790286609372577804) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659219) (lf 981870486714007580) (lf 1044949476047454278) (lf 10134659219)) (node (lf 35738221944865) (lf 8412670160794827784246) (lf 35738221944865) (lf 35738221944865)) (node (lf 140752589668572) (lf 8486529214475047567450) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211559) (lf 1071984264596013076) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 8855464061865049227292) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 1008926169741606970) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621465800) (lf 138001058578458) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424599) (lf 101166210138144) (lf 3424599) (lf 3424599))) (node (node (lf 10847144904496058220550) (lf 1117012562409111592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698586323) (lf 1116998268758081600) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 1130534361642156102) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 1071957877524906022) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 1117012562409111563) (lf 999910180299456586) (lf 11074183301)) (node (lf 12416606357) (lf 8486511174787770613804) (lf 12416606357) (lf 12416606357)) (node (lf 6510321755) (lf 136355548954736) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 76971719786508) (lf 3449251) (lf 3449251))) (node (node (lf 1243039678521843716) (lf 8855301932278463594524) (lf 130857453863000) (lf 1243039678521843716)) (node (lf 13356277955) (lf 8855446061760190873654) (lf 13356277955) (lf 13356277955)) (node (lf 59930162520133) (lf 1117015860944126048) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457325) (lf 127555698081814) (lf 3457325) (lf 3457325))) (node (node (lf 120956816408716) (lf 94565113888808) (lf 120956816408716) (lf 120956816408716)) (node (lf 114912455598217) (lf 1117024657037197370) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 1130496975964553252) (lf 7315742765) (lf 7315742765)) (node (lf 3408225) (lf 107764890763296) (lf 3408225) (lf 3408225))) (node (node (lf 58827831861283) (lf 8043600165833586163756) (lf 58827831861283) (lf 58827831861283)) (node (lf 102762974726246480931749908) (lf 954873079279550536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543)) (node (lf 1008892084880637963) (lf 792726998811541546) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 221195) (lf 963856087935942684) (lf 936857586895552582) (lf 221195)) (node (lf 105015642742935) (lf 981884780365168694) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 1008922871877861460) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 936849886958714892) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 125354795368476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11953940559313576148996) (lf 1080969471201902650) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012121219142) (lf 1130500272620437512) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 936833390257373210) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 963875879145439272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14631395522) (lf 126456722931776) (lf 14631395522) (lf 14631395522)) (node (lf 13503521126143666995278) (lf 1130525563669954602) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3457387) (lf 130857453862944) (lf 3457387) (lf 3457387))) (node (node (lf 90673421238057828838834188) (lf 7379562415175108132908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511405016791359471638) (lf 8486511190180933402696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 999900281473581064) (lf 16577650871) (lf 16577650871)) (node (lf 94561892663307) (lf 1044957170749915178) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 548875) (lf 136347495383051) (lf 8191246178216592326704) (lf 548875)) (node (lf 1564843) (lf 117659287601196) (lf 1564843) (lf 1564843)) (node (lf 66526963769429) (lf 131955623329876) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 999873890375893000) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 7379517370382741323804) (lf 936856480538820676) (lf 2214731785)) (node (lf 1414163272302936090) (lf 116560447045686) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332690018337) (lf 9150593984532266614870) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 855777397621211156) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 8412697168098940895260) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 963886874261880890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 1130488178931875862) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211601) (lf 909831588668850202) (lf 3211601) (lf 3211601))) (node (node (lf 11611185315) (lf 1008922871206674472) (lf 11611185315) (lf 11611185315)) (node (lf 15034097864) (lf 8486484164185122619456) (lf 15034097864) (lf 15034097864)) (node (lf 9445818464107210014896) (lf 138001864179780) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3449251) (lf 1044928583178731558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 15301640203) (lf 130854635896942) (lf 4630585349)) (node (lf 16174817457) (lf 8043744281021662281772) (lf 16174817457) (lf 16174817457)) (node (lf 122610379350219) (lf 126458870415456) (lf 122610379350219) (lf 122610379350219)) (node (lf 1157561459784024256) (lf 666609716570521612) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10403111059) (lf 85769020981276) (lf 8781650087062056714310) (lf 10403111059)) (node (lf 1441187618913386528) (lf 9150539923744552026166) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 1035947768177016922) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 8781343815899115896854) (lf 3326247) (lf 3326247))) (node (node (lf 33537319477261) (lf 1080949679992946716) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166964745) (lf 1080983764853276730) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930565173291) (lf 1130514567479771162) (lf 59930565173291) (lf 59930565173291)) (node (lf 3277145) (lf 104465416192032) (lf 3277145) (lf 3277145))) (node (node (lf 15503646887) (lf 125351439925288) (lf 15503646887) (lf 15503646887)) (node (lf 14430134467) (lf 119860189937736) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 138002668650576) (lf 2023635) (lf 2023635)) (node (lf 3441023) (lf 7305793449980110340134) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 1117015860944044043) (lf 1071971072872398928) (lf 73735)) (node (lf 12349489300) (lf 8486529189186280128556) (lf 12349489300) (lf 12349489300)) (node (lf 6510321693) (lf 8486466160781729382484) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 855775198061051916) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 7896107269240841109532) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382180388) (lf 1117018059967381604) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244337) (lf 999903580947988502) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 1008906378532012072) (lf 2214846487) (lf 2214846487)) (node (lf 936859236700815496) (lf 8043681241621995257920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177957) (lf 1130500274633703462) (lf 16175177957) (lf 16175177957)) (node (lf 3375461) (lf 122058542137376) (lf 3375461) (lf 3375461))) (node (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 120960574963860) (lf 8265105225299742343240) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147447) (lf 747672310840082440) (lf 8121147447) (lf 8121147447)) (node (lf 1116978477548142599) (lf 936849888971980842) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 80999653353768227677749252) (lf 1116978477548240924) (lf 1071965575716913222) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 1026937270387376212) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 891817189219811340) (lf 3260687) (lf 3260687))) (node (node (lf 14429905047) (lf 136349911810076) (lf 14429905047) (lf 14429905047)) (node (lf 125908377215173) (lf 963880277192015930) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643239) (lf 1130514566271811592) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473729) (lf 828753601236353050) (lf 3473729) (lf 3473729))) (node (node (lf 3422855203) (lf 1035933474257109032) (lf 3422855203) (lf 3422855203)) (node (lf 7449747535) (lf 7896161332227578953792) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 104465416757296) (lf 62129856946257) (lf 62129856946257)) (node (lf 3309935) (lf 765702102512386084) (lf 3309935) (lf 3309935))) (node (node (lf 95119232770189) (lf 8043645201829859950636) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 8486529204579442917448) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161204) (lf 891817188951375880) (lf 206716307161204) (lf 206716307161204)) (node (lf 981879282806915083) (lf 936849889374634032) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 1044949474571059248) (lf 77978150488493595035746308)) (node (lf 1958079) (lf 126455380754476) (lf 1958079) (lf 1958079)) (node (lf 12691900403601495457864) (lf 125358687682646) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1941725) (lf 5682263784414951669772) (lf 1941725) (lf 1941725))) (node (node (lf 5436088337) (lf 8264961085922410414108) (lf 1071984267817238596) (lf 5436088337)) (node (lf 4094124077) (lf 125356540198966) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 9150621006130030886998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178785) (lf 127555698065428) (lf 3178785) (lf 3178785))) (node (node (lf 119857237680274) (lf 9150566931048665137180) (lf 119857237680274) (lf 119857237680274)) (node (lf 127008023044291) (lf 1035944469373550650) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915977) (lf 1130500273559961622) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342673) (lf 7674728324857902694426) (lf 3342673) (lf 3342673))) (node (node (lf 15369347237) (lf 981902372551442472) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 8412724209487914467392) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 138002669486160) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3187075) (lf 104465954029606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 16107044871) (lf 127556503666756) (lf 4630814725)) (node (lf 3959873587) (lf 963864885371519020) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 126459138850916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 7674521151578461880332) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 105563585773596) (lf 127556905533514) (lf 14161240211)) (node (lf 140750441922744) (lf 963870382929657910) (lf 140750441922744) (lf 140750441922744)) (node (lf 7181492323) (lf 9150666044325327929434) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 828753600967917590) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663781805736280084) (lf 900814488306286632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933703852041) (lf 125351439925306) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164705535475786) (lf 1130534358689366042) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3440987) (lf 999895880608120864) (lf 3440987) (lf 3440987))) (node (node (lf 26940786663433) (lf 136347495776296) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 13422641224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 7305541231908302716936) (lf 2056371) (lf 2056371)) (node (lf 85764591550475) (lf 8191246172719034187814) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 1122313) (lf 131948912394251) (lf 127558248497246) (lf 1122313)) (node (lf 1499191) (lf 1080958476085968940) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 8265123246295321624660) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 1220741) (lf 8486403079600620503068) (lf 1220741) (lf 1220741)) (node (lf 15235375299) (lf 900825483422728250) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1117024657037197418) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424567) (lf 8191291199919214952470) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 475176) (lf 6375596055) (lf 6375596055)) (node (lf 12175256455500754599946) (lf 900825485704495168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856929895) (lf 1130512369261789222) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506533) (lf 936857579513495584) (lf 3506533) (lf 3506533))) (node (node (lf 59926672416811) (lf 963864884029112364) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 9150548940839411433544) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7305703361494888349704) (lf 7986798679) (lf 7986798679)) (node (lf 3892641803) (lf 1071957877793341482) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 94568470126724) (lf 7379472334386467536924) (lf 999913479236993104) (lf 94568470126724)) (node (lf 16711622839) (lf 8265006136212335362102) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 8855473099850629562452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 7305793435686459179020) (lf 3195157) (lf 3195157))) (node (node (lf 12416376981) (lf 8412670146501176623132) (lf 12416376981) (lf 12416376981)) (node (lf 1026937276696404162) (lf 1035937872303685690) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805324288167) (lf 1130488178260787212) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 7674611231267590848538) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 109958276907048) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 8486457142587358347328) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171728) (lf 1130525564072607792) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3441009) (lf 7305703376888051138596) (lf 3441009) (lf 3441009))) (node (node (lf 130304007577741) (lf 864785693569187884) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917328870719638) (lf 1035937872572366920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477928) (lf 7305793433487435923464) (lf 140754200477928) (lf 140754200477928)) (node (lf 12214255627) (lf 1071957878195994672) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1071984266475061296) (lf 1335443)) (node (lf 62126769446957) (lf 7896161321232462676012) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133398278171) (lf 136353804124246) (lf 51133398278171) (lf 51133398278171)) (node (lf 25636552798) (lf 6272559594774731063308) (lf 25636552798) (lf 25636552798))) (node (node (lf 1812111379) (lf 900805692213379100) (lf 1044946177512521798) (lf 1812111379)) (node (lf 4094009373) (lf 136351656640566) (lf 4094009373) (lf 4094009373)) (node (lf 123710025212113) (lf 8412724223781565628506) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293473) (lf 104463537471508) (lf 3293473) (lf 3293473))) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 126458200129735) (lf 1026938369496236090) (lf 126458200129735) (lf 126458200129735)) (node (lf 136905372803273) (lf 137999044313114) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424597) (lf 7674755346455666966554) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 1026940568519524392) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 1026926275271098432) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 16846225598) (lf 974931) (lf 974931)) (node (lf 3416479) (lf 936849888703545382) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 1117009263874179083) (lf 108863999901766) (lf 13221568645)) (node (lf 1466515) (lf 8412697176895033917484) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029609626) (lf 15435907174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 7231817308207136849932) (lf 3285391) (lf 3285391))) (node (node (lf 46731190509573) (lf 8265006121918684200988) (lf 127557308186704) (lf 46731190509573)) (node (lf 4765294659) (lf 8486484158687564480566) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1035951066711900256) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 8191147084731138834454) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 981879282806915112) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035271) (lf 1080990361923141690) (lf 128107132035271) (lf 128107132035271)) (node (lf 13355938164155175485482) (lf 16845881376) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3211615) (lf 114361557975072) (lf 3211615) (lf 3211615))) (node (node (lf 1333088032240467976) (lf 7379517379178834346028) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 51133264076821) (lf 8043735289215570313288) (lf 51133264076821) (lf 51133264076821)) (node (lf 1126035161941164210) (lf 828752500516749320) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 864776894657298443) (lf 999890383050309670) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 9740205152083120300038) (lf 85765799608348) (lf 936856487383924804) (lf 9740205152083120300038)) (node (lf 11437512780695877238806) (lf 900819985864540214) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 8855419056655101018196) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 1044931879968833548) (lf 3195149) (lf 3195149))) (node (node (lf 14295474325) (lf 116558702215196) (lf 14295474325) (lf 14295474325)) (node (lf 55531042021443) (lf 981890277923356730) (lf 55531042021443) (lf 55531042021443)) (node (lf 1062975421309026468) (lf 137997836353544) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440955) (lf 792718200034033690) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 7114014760) (lf 53330676293661) (lf 53330676293661)) (node (lf 14631395522) (lf 117660629778496) (lf 14631395522) (lf 14631395522)) (node (lf 7584211023) (lf 1130500274902138922) (lf 7584211023) (lf 7584211023)) (node (lf 3457383) (lf 999913472794427424) (lf 3457383) (lf 3457383))) (node (node (lf 90671650296583557193433100) (lf 1035922479140782124) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232641470487) (lf 981894677043822664) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 882806691161735176) (lf 16712130775) (lf 16712130775)) (node (lf 123151745089547) (lf 7674737340853250474026) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 139275) (lf 8043555121041219354652) (lf 130854635290712) (lf 139275)) (node (lf 1581241) (lf 7822320307239519846454) (lf 1581241) (lf 1581241)) (node (lf 15034212570) (lf 9150666041026793046100) (lf 15034212570) (lf 15034212570)) (node (lf 3162391) (lf 7674521155976508391444) (lf 3162391) (lf 3162391))) (node (node (lf 10067542152) (lf 9150539909450900865052) (lf 10067542152) (lf 10067542152)) (node (lf 1026937276696404100) (lf 14362001466) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 135805189808295) (lf 138001461116940) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 8781415875692177211418) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 62127843434569) (lf 8265105220901695832128) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 16845881528) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359091) (lf 127555698196516) (lf 3359091) (lf 3359091))) (node (node (lf 1062946280693907596) (lf 7822320301741961707564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 1117002666804592712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200363192) (lf 7453376393276635529224) (lf 140754200363192) (lf 140754200363192)) (node (lf 1026920777309929483) (lf 104465416519728) (lf 1026920777309929483) (lf 1026920777309929483)))))) (node (node (node (node (node (lf 286725) (lf 125351036928011) (lf 7453376415266868084784) (lf 286725)) (node (lf 1564849) (lf 900814490588217388) (lf 1564849) (lf 1564849)) (node (lf 66526963769431) (lf 125358553464916) (lf 66526963769431) (lf 66526963769431)) (node (lf 761917) (lf 8781541966586139164680) (lf 761917) (lf 761917))) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 8191246189211708604484) (lf 2214731789)) (node (lf 32439015923739) (lf 900819988146356278) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690051153) (lf 8486511197877514797142) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326231) (lf 81369766297620) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 8855401011470265925660) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 868410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 138001461182484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 936849887898239002) (lf 3195211) (lf 3195211))) (node (node (lf 55528088969251) (lf 16643981352) (lf 55528088969251) (lf 55528088969251)) (node (lf 101553901350691461298454544) (lf 9150548936441364922432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419314385) (lf 16846225592) (lf 141303419314385) (lf 141303419314385)) (node (lf 3375481) (lf 999889283538681892) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 1116998268757737483) (lf 12752191576) (lf 872488965)) (node (lf 11216124835161333628944) (lf 954857686116761644) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 12765570287955624935450) (lf 131956025983066) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17248952545) (lf 7305577262904345001996) (lf 17248952545) (lf 17248952545))) (node (node (lf 10403094675) (lf 1008892084880883740) (lf 999907975236354118) (lf 10403094675)) (node (lf 175926223011888) (lf 8486457137089800208438) (lf 175926223011888) (lf 175926223011888)) (node (lf 1153045214564942032) (lf 1026940568922259546) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 6272586621870053474326) (lf 3227943) (lf 3227943))) (node (node (lf 33537051025429) (lf 9150611967044938924060) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 1026940568519524410) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621449416) (lf 138001461231642) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490135) (lf 891803990382395424) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912192706764806) (lf 1026943867054456872) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14295916739) (lf 9150666030031676768320) (lf 14295916739) (lf 14295916739)) (node (lf 13651122103079349665842) (lf 138002265997386) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3359103) (lf 891817190964641830) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 1026943867054456843) (lf 127556906319946) (lf 13221666949)) (node (lf 12013838485) (lf 1008900881645305900) (lf 12013838485) (lf 12013838485)) (node (lf 6241869909) (lf 8043744303011894837332) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 738667310608580620) (lf 3482023) (lf 3482023))) (node (node (lf 1220755) (lf 9150449837458353291292) (lf 1071984269562069086) (lf 1220755)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 9150666047623862812768) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506477) (lf 882809990636142614) (lf 3506477) (lf 3506477))) (node (node (lf 990878240020267148) (lf 1080958476085461032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595131529) (lf 109964048269376) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 138001058660388) (lf 7584194661) (lf 7584194661)) (node (lf 3440993) (lf 111063425695776) (lf 3440993) (lf 3440993))) (node (node (lf 10994736873683535806474) (lf 8264961094718503436332) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102762974726248130400518164) (lf 8855392028460266979400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991351) (lf 7231871349203642138632) (lf 991351) (lf 991351)) (node (lf 1026906483658555403) (lf 1044931881982099498) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 352267) (lf 981870486713860124) (lf 108864402554950) (lf 352267)) (node (lf 135802505322647) (lf 100062672142390) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338135) (lf 8855446078252865290324) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 101164465717260) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 126454307012636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111478853827) (lf 1116998268757737530) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219110) (lf 138001058430984) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 84668301180954) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 981890277923356712) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 12885770304) (lf 5436465227) (lf 5436465227)) (node (lf 16175194343) (lf 1130534359763107882) (lf 16175194343) (lf 16175194343)) (node (lf 3506539) (lf 828753601907441700) (lf 3506539) (lf 3506539))) (node (node (lf 90673421238059478307602444) (lf 105564659515436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976631495) (lf 1008916274808094792) (lf 122609976631495) (lf 122609976631495)) (node (lf 1117028512710705334) (lf 127555697967112) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 864785690750451723) (lf 104465954111536) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 286739) (lf 900825483422728199) (lf 8781541988576371720240) (lf 286739)) (node (lf 1958059) (lf 119858310889516) (lf 1958059) (lf 1958059)) (node (lf 66526426865737) (lf 136353669906516) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 127552476348424) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 100066027552796) (lf 8191291225207982391364) (lf 3288473609)) (node (lf 11584825526706189451290) (lf 117659958689846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332689952801) (lf 1026938369899003990) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473693) (lf 855780696156143636) (lf 3473693) (lf 3473693))) (node (node (lf 85232590831888008332066826) (lf 8486484144393913319452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 118210990497987) (lf 981901273039798330) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608659657) (lf 137998775877654) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244369) (lf 936853186433122330) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 1026937269984591912) (lf 125905692565667) (lf 125905692565667)) (node (lf 16107839688) (lf 981890278997311552) (lf 16107839688) (lf 16107839688)) (node (lf 8892402629997261095088) (lf 138001998397510) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3473785) (lf 828759099599880230) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 891820490707484740) (lf 1409392645)) (node (lf 132504104607917) (lf 8265105209906579554348) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610379350171) (lf 15033253984) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1080949679992553500) (lf 1071984267951456326) (lf 12013723795)) (node (lf 106115691389105) (lf 8043744286519220420662) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 8855473103149164445786) (lf 6913040483) (lf 6913040483)) (node (lf 3375401) (lf 104463671230486) (lf 3375401) (lf 3375401))) (node (node (lf 51129505521677) (lf 819749693805658152) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933703852101) (lf 1117012562409111610) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 1130517866014703642) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342681) (lf 882802288551657504) (lf 3342681) (lf 3342681))) (node (node (lf 126456052375714) (lf 1080990361923141672) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1130534362313244752) (lf 2023603) (lf 2023603)) (node (lf 3473791) (lf 7674728331454972461094) (lf 3473791) (lf 3473791)))) (node (node (node (lf 188423) (lf 125351439925259) (lf 122058139484248) (lf 188423)) (node (lf 101167016476820) (lf 9150611975841031946284) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241820701) (lf 963886875604074580) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 7305658327697637818380) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 8043681221830785957916) (lf 14295408787) (lf 14295408787)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 9150666049822886068324) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309873) (lf 127556100734998) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 1026920777309929512) (lf 6375612447) (lf 6375612447)) (node (lf 1044949476249731208) (lf 8265042170506912530496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177901) (lf 101166210785318) (lf 16175177901) (lf 16175177901)) (node (lf 3391845) (lf 15570812960) (lf 3391845) (lf 3391845))) (node (node (lf 26941055131685) (lf 900814488306401324) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112082825364) (lf 8412679177889687191624) (lf 117112082825364) (lf 117112082825364)) (node (lf 974951) (lf 7305676339897124077576) (lf 974951) (lf 974951)) (node (lf 1116978477548142603) (lf 101166478983210) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 9887580933094851559428) (lf 6715389547731715719196) (lf 111063425810506) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 105565330604086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 8855464092651374805076) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 909831587729326092) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 7896161312436369653788) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853765) (lf 981894675969933370) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 137997836812296) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 828755800259641370) (lf 3506497) (lf 3506497))) (node (node (lf 2886000675) (lf 105560230330408) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 8043735284817523802176) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946225) (lf 138001461411888) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342703) (lf 1044928583044513828) (lf 3342703) (lf 3342703))) (node (node (lf 130303739125901) (lf 8265006130714777223212) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804653068439) (lf 1026930673317609544) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583256) (lf 936853185225162760) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 1008900880973791243) (lf 101166881636400) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1204357) (lf 954868679756480523) (lf 999895880608448560) (lf 1204357)) (node (lf 1450033) (lf 11543593004) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 126458199326806) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754267504860) (lf 666609712812425228) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5436219409) (lf 8412535038512355262492) (lf 7674755370644922777670) (lf 5436219409)) (node (lf 4094124061) (lf 126456051843126) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517664) (lf 1080981565830152278) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 882809990501924884) (lf 3211553) (lf 3211553))) (node (node (lf 14631010459) (lf 8412724189696705167388) (lf 14631010459) (lf 14631010459)) (node (lf 117661167575234) (lf 1080980466318344250) (lf 117661167575234) (lf 117661167575234)) (node (lf 136905372803301) (lf 138001461198870) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342675) (lf 7453376403172240179226) (lf 3342675) (lf 3342675))) (node (node (lf 125905692565637) (lf 1008923970718318632) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 8486511185782886891584) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 16845881432) (lf 958563) (lf 958563)) (node (lf 3219847) (lf 882806693175001126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 16107044875) (lf 1071964475802632260) (lf 9463472261)) (node (lf 3959840787) (lf 8855401020266358947884) (lf 3959840787) (lf 3959840787)) (node (lf 120410684874907) (lf 15301689444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 8781325796003048243212) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 1044957172897398858) (lf 7748434236364146507923)) (node (lf 140750441922736) (lf 9150548930943806783542) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504023779) (lf 1026943867457142880) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 7674611229068567592982) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280076) (lf 11543085096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 1080989262411497530) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164705535475754) (lf 137999849668640) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490139) (lf 1071953475719790624) (lf 3490139) (lf 3490139))) (node (node (lf 26940786647049) (lf 1117024657037197352) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 131954818023496) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795)) (node (lf 774704900767711243) (lf 8781541983078813581350) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 9740061023700435124228) (lf 1117024657037197323) (lf 1071978769453793374) (lf 9740061023700435124228)) (node (lf 30239992635415) (lf 1116987273641803820) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 8412697198885266473044) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 765688908372852748) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 900805694495195164) (lf 14295408773) (lf 14295408773)) (node (lf 8338874188302428700867) (lf 12885426234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040516) (lf 16845881461) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522871) (lf 999881586957287446) (lf 3522871) (lf 3522871))) (node (node (lf 53328528793629) (lf 119852807700520) (lf 53328528793629) (lf 53328528793629)) (node (lf 12175328513094792527882) (lf 8855337980866691924032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 1130514568285077542) (lf 7584211051) (lf 7584211051)) (node (lf 3539301) (lf 999907975236206624) (lf 3539301) (lf 3539301))) (node (node (lf 24741897609229) (lf 981879282807029804) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 8265123239698251857992) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7674638242969750470664) (lf 7986798647) (lf 7986798647)) (node (lf 327691) (lf 909831589742592042) (lf 327691) (lf 327691)))) (node (node (node (lf 10470137988) (lf 94568469331996) (lf 127557309022288) (lf 10470137988)) (node (lf 12953526455) (lf 864791191127326774) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195735) (lf 9150621005030519259220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 7453376395475658784780) (lf 3227925) (lf 3227925))) (node (node (lf 12416376969) (lf 8486457122796149047324) (lf 12416376969) (lf 12416376969)) (node (lf 954873085387358340) (lf 1080973869248479290) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608413863) (lf 137998104789004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 765696604954247194) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 1117002666804314152) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 8855392024062220468288) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662171696) (lf 138004279984176) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3457393) (lf 792723700276658212) (lf 3457393) (lf 3457393))) (node (node (lf 130303739076749) (lf 8855301941074556616748) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951382) (lf 8855473093253559795784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 7674728314962298044424) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 963870381587218443) (lf 882809992380973104) (lf 963870381587218443) (lf 963870381587218443))))) (node (node (node (node (lf 1597587) (lf 1026926274868150279) (lf 107764891713604) (lf 1597587)) (node (lf 62126769446953) (lf 8043735273822407524396) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909905947) (lf 123159932829786) (lf 52232909905947) (lf 52232909905947)) (node (lf 25636487262) (lf 6493920523659648335884) (lf 25636487262) (lf 25636487262))) (node (node (lf 1812127763) (lf 10469457948) (lf 8781560015069509140550) (lf 1812127763)) (node (lf 12953575607) (lf 7896161326730020814902) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 1008926170412744794) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326241) (lf 127556100718612) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 9150593952646429409308) (lf 18143888236565) (lf 18143888236565)) (node (lf 126458200121538) (lf 117654858416186) (lf 126458200121538) (lf 126458200121538)) (node (lf 1117024664621465828) (lf 1130494776270176282) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473749) (lf 936833390794637338) (lf 3473749) (lf 3473749))) (node (node (lf 30239321546787) (lf 1035947767908483112) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839151123) (lf 8855464081656258527296) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 138004682752110) (lf 974899) (lf 974899)) (node (lf 3441021) (lf 101166210547750) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 1008923970718318603) (lf 999907981276201030) (lf 10000375941)) (node (lf 12282388643) (lf 8486484153190006341676) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 136354877866086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 693631314334793740) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 8412580074508629049372) (lf 1044957173300052048) (lf 1243008891726479364)) (node (lf 5033730115) (lf 981884781439172662) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8855473106447699329120) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 104465953898518) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 1008900880973791272) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455614601) (lf 1117019159478976570) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 138001997414432) (lf 1941613) (lf 1941613)) (node (lf 3277151) (lf 12348751904) (lf 3277151) (lf 3277151))) (node (node (lf 1333091880732491784) (lf 100067101294636) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933972254741) (lf 8265096218100487585864) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 7305649318299359805448) (lf 991349) (lf 991349)) (node (lf 954848888546885643) (lf 1071984265803972646) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 13490004101) (lf 864776894657396764) (lf 107764890927172) (lf 13490004101)) (node (lf 101717107957927) (lf 12214288438) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 9150566961834990714964) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244301) (lf 104465953816588) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 117658213859356) (lf 14295408773) (lf 14295408773)) (node (lf 55531042054213) (lf 1008911876090232890) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070777794724) (lf 1130493675550572552) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473723) (lf 104463939665946) (lf 3473723) (lf 3473723))) (node (node (lf 10625612834976808796176) (lf 136347495383080) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663170) (lf 119859653066816) (lf 1663170) (lf 1663170)) (node (lf 7449960551) (lf 138001461362730) (lf 7449960551) (lf 7449960551)) (node (lf 3359083) (lf 15569977376) (lf 3359083) (lf 3359083))) (node (node (lf 90673421238059478307651620) (lf 94565114003500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232641372183) (lf 8855419050058031251528) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 891813890416492552) (lf 16712130743) (lf 16712130743)) (node (lf 125351036780555) (lf 891806190613872682) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 647185) (lf 8412490002516081475612) (lf 127558248546398) (lf 647185)) (node (lf 16711688377) (lf 7896107283534492270646) (lf 16711688377) (lf 16711688377)) (node (lf 15034212566) (lf 8412697199984778100822) (lf 15034212566) (lf 15034212566)) (node (lf 3211543) (lf 8781325800401094754324) (lf 3211543) (lf 3211543))) (node (node (lf 12349259924) (lf 8043744272225569259548) (lf 12349259924) (lf 12349259924)) (node (lf 1630279) (lf 14630469690) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1130488178797658132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 7305703371390492999706) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 15033172008) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192777) (lf 8412679173491640680512) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 138001998348358) (lf 132507192074417) (lf 132507192074417)) (node (lf 3391859) (lf 882809991575666724) (lf 3391859) (lf 3391859))) (node (node (lf 1062944631225090188) (lf 7896107278036934131756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 9150666034429723279432) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 7674737322161552801800) (lf 2056411) (lf 2056411)) (node (lf 100062672109579) (lf 1071961176730878000) (lf 100062672109579) (lf 100062672109579)))))))
set_option maxRecDepth 524288 in
private def p30798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34740928cf69a1f35040a68d189a1b47dc686814b1a1d34e669c814b029a34848bd8d129a8b071c041919b0d711ade3ca86b69a1709cc8c34cf99a1633e467d46398bfe358c8948d608c630144041866b0c721a9c33386310d96474c8bb825505420a8c2ad82269a1707640e98d449a13098415082a3041a342407b91f89a1345ec8db8d0b1a7245ec69080f701ea338c6828d091a06462634c86538f0a194a685d17b1a1603dc07a8cdb232633fc8c48d029a1703dc07a91930c62193c34a8d0919ba340c6804d098bfe057c0b2811f0906342423e848d1a15464e02886670d46020c1b98377232606d42b191d2a32717fc676912919d5340e02881b523e933866c582112402480c90291fb22f6098468f82a11a6e0a8c0a580f701ea3384681804d023e464a8fdc211240a480c68891fb029a34da902c067041a352a901c0931a6d47ee1088d11009e362c90080830cce19ac31886390d2a1a0469b91fb009e17fc07280e704aa0f5415082a302ca120c23d84671ab548062ff837306ee355c8948d54a3f7026404f91faa3ff025c04151fd8f521b628fdd1391a3d47e6049808f19b947de0a681511a3933e60e78cf8a3eb00a402b51f39aae138c6d0465d8f2e19728b9d173044543be2d3860921de1df28f8c61d23df182487787a6a3db43843a651818992169c8c0874c8443010403a41a780d247bc02891cd1aca054c8f68083044219ac151863905421a9c12a81a6a3df024c69c51eda39a3594210815300d201448bd81cd0c6a020c047808919c633ec8f091e28c6b01a402886690cd618d431c87070d4e06940098354a3d7019c028816f23a6071c8f4c6a50f2e1ae28f3c05123a5448e6ab8ced23a6023c89151e58cce1e5432d51e3806e01d28f0c60f23bf03cc0a151dd8c1e00dc01c8146a3b70dcc1bb8da0a3731c0c321c0830c8619c231fc6a30d5618c431f864f0e0246e28ecc66b010546e68dc805aa3af1e1437e51d58d561d0438051d382de06928e8c5ff06c1473e30585b50b5209b415c82a0a39b17fc8e5c3ed090147262ff837306ee35cc8948d7094ab294c2af8a54a38f027c31e51c580ae001407251c38076443a8ddd1bb010547068de80828c7b18f404151bf8f0a1a028dec6810f0a19aa31ec63d0cd946ee33782250d9f18fc36751b980120c1a8dbc06500ce34828dacd2302a234528d9cd2102a2344a8d8c7950cf94636027918ca35f015c8b8c08322e2193a8d6c9450abe250a8d5c33705f146a61df8c488c7b18f434180e4a34f054407251a5842209b28d1c7950d4546863cb8688a33f183410681fca33b1e5437c519b8f2e19a28ccc631232f1a540b051958126464e0af808322e21a528c8c5ff022d463e10382b8a31b027c04186670cd219ac31886350c721a54344868102c2043c23180e6a317039402b867d23131e54327518784fa0a828c2c69723071e5c33a4d8ba30609f46c55183854209cc6c551818f521df28bfc63f0d551d863ce8760a2fb1aac041863f0cdd45ee2ff9174a2f3197c31c8677017d45de0b781a2a2eb02b408d4221844245ce04186cb22e31e54333516f8bfe0dd41b8916d9b4a44a46d547778f5e15dc323c6470eed438e2e3861b21c617aa8b5c03d21f544e62ff811aa1cb171c87246d788220dfc89c464b8c961b5a0bfc17d02fe16f28b4c5150be919263248790a2cf1b9c154516581da09b209ac10b0269458e2e3861ca28b451436c46458f16191437582a6a2c308e412650dd8bbe437213cc5df0c4a09e42fc51438c42450a8afc0ed07f1457688b80228c9b1934373515b8ba618728acc6e70da31ea43685157850209328aac0d30285454e1d1915188ba034c1e6514f84fa0364126514d8bba452e312914984fe17e23c0c7810b4d1c763c6871ca28f1cdc3a586e08e631ea439851458f521e1a8a1c5110be9450628e85f4a27f191436a825a8e471ea4391513d8c4617d289dc6190aea1e9c3d48770a27317ac89bc495226b1e2c3c68746a267135c898c615079544be2e98258a25b170c2008397078144ae00b801f05ed44a61668364a24f188c2fe51258c46189c293512384461a8c3ca86caa2430ca4702511f8632178418b400180120014000836906520f6c18280e70dfe44763b5868289d70c6427584f30b79446e2e084cd223318243a8878d0f3d445e0bb81790b790fd62f0831907e944562c582090b29444e31285fca223176c2fd510f86920182886c34700c1442e1c091098df2441e3ca870aa20b031c881c18d00452c7e2d483f7163d0fee1fd85ad07e94406305860f0955127e24f849d0c2d0d76163835ca1ff0cdc87ec2c5063143ee1a28060a1f30cfc18c50f7867e0e4a87ac3ad075e16ec878824aa1e71824153879b0f3a1ba2878c1990322008a211c4230c121cc4877c7a90f3143b62df85ed099243ae3c4874f8f3a1d3a874c4450849439e2df85c70a12154c872c5ed0c36438e3c390e18f521e9a86fc62321bb09ec2fc50dba1b6319c2018c8aa1b7101c2068c508bdf16fc2e685ee95cb2b94149829b115d2b96462829715c9436614d829d13ed435e4628299110943561d383a90045434e11a829305114346868840708122d3a868cb4b08222df2867d0cf14fe104455850cf880e102454150cd970e2e6c2028b58a19706840dd45eb8b7e17aa864c37f1865) (ReplayFast.packedGroup 6 0x8440d1810d0bfe363c89482131a0235020d1c10d0bfe257423e848309020f5408381c90aa60d4c35e8d092252473468691cf19c218c491091c91a32027c0d1923704aa19f4150879505461a540b2463180ca013404186670cd61e543c2864f0d02083468a81b50c62015c689800501cd345668a8d3f813e48da684c5a90b66355469f8d7107f2052c6848d7e8d7b081c1a9c1c90aa604342ff8d8f247635020e4cd9f039208546cf41c992ba17fc240847d021a120c1ea80651aa6363c69e9129239a083c0a58d931a2e357c6a08353013e05bc91b867d0d061e543b586950d7a058408581c8935f0dec305860d0b2216c42d48d551ae214240da8571135d3506086895d0bfe12041ea8065009a363c8e68d17013e054469bc083237a039a37ec5ff220211f2086c95d0bfe12041ea8065009a04341098d9f04220ddc6cb8d3d065a052c04186670cd61e543c2864f0dfa256e02c8009060904366ac82ff12ba019402685b10b5236c46cf850906ee350437e87850cd6020c0a5810d1a7634dc27181b512b536c66d8836f0bfe085490f4db19b620cb410a8d969b6335644ae85ff09020f54032804d1b62020c333866b0f2a1e1432786fd060a0aec00482c31b4e016c6b981b51aad36c60a582151a791be61958369009a08541078d5f1aa635bc0b781b50df20c1415d82c31b4e364a37cc6f90e021e543a0870b0d560e1c0d2856b09c215a26acc2051ab136a638583809aef13846bb4d5992ba019402682091b3e0ddc6a086fd0f0a19ac041814b040e34f26a0c37705fe17fc24083d5009a356415d82c31b4e47cc6a0830a9b4f17fc1b24d5986ee17fc24083d5009a0c14186832d09c635626bbc30b22120e1a4d7c9af0abe26ca6b2cb070abe2c126adc3310701350e02684e122fa06d46bb4d41865a369a67fc7ab0c3125768e88d4112ba02346a1495da43a35046d88da906e636641068d650a6225741088d5a92bb48746a08db1041a35940328107040e35d40da863119fe25728b7cce11aa135068e88d409b57009c0384d41884248748b7815300ca36ac91f8d631b2608441038d41248948fe210923e9a8302346a052459aae35cc921c1b50c6148fe1068d92a43b487491f52418106199c3ca9240a43b085490e52418e160e0a91fc2151b3148f60e787d0a43b108490e523ba252340268dc6710105346668d83731a31359e31c83731acd45b62ff916ca47317fc6c78d99225210846c95237809a039a91ad2091a3b347469a435b8a620d6a6cfcd8b1b3d441e2479106a467194c38751dba3b636941b78daaa463082c6af522f8cce020a916d1731abe073c6a4522ba36e34840b7917c9aef35dc2778d70a45317fc1b883751b26489e8948d8ea44b01941bc8d9308420d662988358a447023469e517da2fa0692910c5ff06e60ddc91051c58f3a1dfc2d346cd8ca61b328c5c3331b2d068e04681b50345195e033806923a2358a0d1c04d0cae1d0435581a3001e001c8c54657809a195c34291c4a2df0de48b752219a8244a469f521f86c2364a90ed1d11b25486e8df868aa3370054041919b0c651afe3a086be83d305d40f446f78f0a1bda381c6e50e0547968f28082a43319a4041510781060e1c8838666a42f47d415641e983d2072a90ac6530cbd118e222839d08c61092909d1ad03764846359878ea35b16fc8d6520f85320864156520d85260a9a905c201040607fa904c1711a4a0154139917b19ee03ea903c7ab240b1e7436d52038bfe1202332c7150dca1992331c6bf0e82198a692c17104e634928fbc1f1044147d63c586ea8c87190c38a4b83830a094258fc5ed14ef18243c4879d0f351ace3bc86b28fff005c01b81490231192632487208db344d424b41718db217fc0b88b2b0b66342c8c98cd701c20a045a191ad0f0e1ea43d3916308c211bc58f417182e22e0c3ff8a76a35b171c2f64b8382e21ffc1508d7d2326038466b85d305022e945c1846122c647d43d34b838bfe2e3c2d485b31b3211bc1fb8b8299c333846a64d4784fa092a55fc7ab0e671e7439947ff84fa1b662da8d4682e30a8c14982a12326335c0708d7d02e208d414586d90dc61ea437987870f661ffc1408abe9967087c1534abfa2b617fc65985a90b66118423783f719311ffe2e685ec82e317fc55f87ff13060a8c150919301c20a4c2d485b3235a2b448fb828b051a05c411b92030de21bcc3d9916308c211bc1fb8ab4a407013c15382a9043205340e380e523f746fc35d51f78b8e0a8c1508cd70db247d63d487870bd946b615182a1050235f28b3c9450db21ea48b3478b8f1a1e2a337c66f0105464e693917b1a2d461e393874b0f611c6e3ce871a9ac303441264d47849a33dc692464d854e193436c4d318ba2119c30e4d019b260dcc6cf4a558396007489c494782ce072a4a2c23505151f4e3d487a722c519d633a87970ca11f4610682170bfe16d42d885a90c16183468582151b16084452a8931127a25143e987d1235a155c2b085010a12251c89485911a0234c468e8cf7049934c608691f922e5347669085311a5934062da91c30495295610a82111b16342c6a881b1036a351c6738d870076085c2d885a90c1618348e180610b2236041a085710a12295267fc10d08e634c267bc0a7227133d667b8cff19e6047c67a4cff8252048467f4cf79a02)) (q (ReplayFast.packedGroup 6 0x33d40ff8d4919fa075c4414639821a33a417f85ff247219e419f8061007200dc8ee8cf51221069e6af82090c6a16a431c85b31b26367c29881a7084236641fc92028c73357c10486350c72473417f835b0bfe364c69e92391b3e14c433c833f23c20d64488812119f919e66cc8d3d0c1e17fc30584a71b2a123c64f46398b5216c4284835b0c1e364c6a98d8f1b3e257427185311676042c8ef89288c6b3474692435b821a33a21acc03700c104368e8835b041a0d648bd835b0d1204346c541a38ed619e2086c1a3021a482469c85311a1d068e1ad81a3042218e42ff86350d07046c00f83648c6b18e431a85ff22520d6c086804d1a3e34ac69181b50d46362c1bb84e3041a48aa31cc35b04220d6c31c82070d0518e631c835b021a482434485611b151a2610a835a8c730d6c106863900ce01a46b14639821a482431a835b06b2083410a86891b16013404186670f2a193c31c85312486355a1acc35b041a08541ac4635840e0d6e08685ff1a4e046c00f8635021a48241ad8d530416357c29882131b3d0d6e086919306b6053469e435b86b635bc08691931a4e17fc08d80a71a0e1a0c681864f0f2a19f433380690132013404180e706e20f542408d988d4717fc894810d009a083c6d3801f058e44e46948d231a56347c8db8d21005a0c9c04781b500b6193c3ca86670d46020c8e9836909c234bc2b4857d1a651a266b98d5d0a6235e2341c08d011e34ea31cc5ff0236029c6ae8d051a06352a1adc10d241217fc1048d271b3e046c00f835b0a6218d61b28d9286b7080c6af4359821a48d21a9d19d0c9d0436086808d011e34ec10392230219069e6a98d9f0bfe16c42d485091b1e138c656410d821a0d4c0d3835b0c72362c108835906ee48041068d67036a18d231cc21506b7069c31c85ff06b518e61098a3f1a7e18e40d38081009a17fc34492291aa636646c781b509020fb41ea8d17013e48dc33e86830f2a1dac32786a900ae474c01684e11ab11a260d385ff06de487a31cc1a70bfe35041adcd9f06e626bc4ad4359a39235e20d3c353021a251c1ac835b1b1608440d386f90c6b013402a85ff0b6216a44ab89a10abe070c2988557133e448c8948508834f0d641ad82111b16251c0868065020e01342ff85b10b5208346a581b51342157c4cf850905fe18e40d391b30c6a020a1adc21506b3251c0868065009a17fc68c80830cd21e5c34486b90e0e34541ac8ce11b3e363c8948d930a620d6c0088013021e071c08e81cd03a601ec67e4ce186b2345468c8065009a020c33487970e0e04342ff8d9f19c2487a1acd23106b13456109835986b234644a3810d00ca01342ff8d15010619a433587970f0a1c1c3538d431aaa36546c78d531b3e44a40da8d9323a60d6c27082bf1ab343fc6c64d559a860d6468c8065009a345404186670f2a193c4a38d951b1e354c6af81b51aaa43fc6c6802d2316016a6aac5b10b521384280917d067a059c0e581cd22e635362b5838e9a873464032804d1a2a020c33587850d4e251c6a18d531b3e06d427191d29a8716a468a85b105fe142468c8947021a019402685ff1aa6357c6cf81b509c632b48be81670aae072c0e691729a2b345468cc14b1a7934566a08a3f128e019402680831aa619ac3c286a7009a06d48e984e10ad2342e2be8d9c947f0d646ca494786a634fc6858d6a86b317fc1ac836906da0d9c8b68215128e26be8948d92928f0da41b391d11b410d661bd8353021a17fc305860d1a2a16444a382111b160d642b889a30df306d48b743598df20d4c68a89470422362c4d78065020e01341ac808302a646d48e68d7486b319a43cb870706b208346ae43598bfe44a46b9810d00ca0d624a3c37b06a6182c3068d150b221be40868d3f1ab234fc1bd83530c16183468a85910df204342ff8d4d128e05446a18a3e928f345469f837b06a6182c30685910df20434032804d1b3e354c68c85711aaa06d4270917322fa07344a34d59841634662ff8d9f1b1e357c2b891291a3135362d885a91b4a14246aa4d15842a084c37c85ff1a2a054451f8d8f1a87472c68b4d158df234fc1a98065009a354c10781b51abe05bc6a185690ad645cc0e681d3039e33f46a48d09808201e237cc37b06a604342ff85b10b52182c30682ff0df2164468a82111b1614246aa8d091a9a138c2ab8cac9a2b0dec1a9860b0c1a1be42c8832b021a01342ff8d6f1a2a28fc6cf848108fa15c46aa83d5090635da68ac6f906a634546b74d558ae2342237cc21506a6084c2ff8d55147e120423e83d509061be26aac32b00ca013404186670f2a193c69f8d53036a01726a0c20f1abd34fe1a98d6e9a33364c2988cb09a2b0cac032804d0106199c3ca870b1b3e344e2b883829a1b1c0c1824d098bfe32c42af8cae86a708141a94ce185860d6a51fc1531b310d4e10383528d0316fc8724353821a17fc1a982091a0225749134353821a019402685ff06a6366469e814b041212044ae83d50106363c33591cd0f0a345c3408d3e86a70434032804d0bfe054c1048d9f010619a43cb870712ba363c8948d9304060d4a4aecd9f1aa617fc2d885a905fe138c2848cad1652155c1018caf1abe08ac0e18a3e92b717fc1b091da8d7b1bec318c7970e0d0d4e1ac8d5e839301344ad410d821a068e046808f1a7a081c69d410d8346) (ReplayFast.packedGroup 6 0x1974037466383a6198a670c49302c1337e12185bc8b0f039c88e863a8b07161c2c1861699bb07dc30b4cdba3fa1dfa66cc2c505ed335e01082f8995b0cd402e4c9fa22e066a592c705232d2ae61df80c0947f039c90d810e89d70fa427549af8ca6016a4aec2bd060d24b637886088fff0e242ca47a98a8e1d2a3d3c2c506720bea3d2c673017d1e8e8bc806c8cc701b433181c68f43182437882a885970b2c16485bc8f3f01040fb80788f3b1e643a484948f370d042994797a3aa0c1a3cac153231918d603186348f1b01448be463f80a618fa1fac3f507ed1e1606a91048f0702446ad4781a1a24332072c14d01c91de60318daa8edf0cd4890405b809a016a02bc04d00ad0166026805880bb013402e44cb8b82132a038c06300e1071e03381c6821f0194087430980a60c22183c053060d01b6031806c86af01a41ab430580a60c12186c05306190c2e029830a835301440d441a580a20692073c04f01cd03a602780e886ab01a41aa406f80c601ba1e3c5c3078d0f162e183c48787170c1e145ed8b7e17b22f8c5bf0be10f062e183c08edb436486b44cd8b821332263c5c1098d13262e084c88ecb1e343c0475b8f1a1d6a392c78d0e491b563c686d48ea31e343a8474b8f3a1e0a361c79d0d8518de3c286368e571e1439546778f0a19da382c795245d18be3ca862e8de71e5438246f18de61bc2371c6f30dc51b2637986c88d6b1bcc35a46938de61a4a3a4c74b0e911cde3a587368e4f1d2c39347218e961c82348c74b0d211d7e3bc87648ebb1de43ae47538ef21d4a320c7a90c811d663d4875e8dcb1ea43ac43a18dca0e823b5c6e50edd1d0e37287428e5f1b9439747158dca1c523a0c7410ed91cfe3b5873e8e5b1dac396469b8ed61a6a319c7970c651bd63cb86f48d431e5c35046098f4a18223ccc7a30c111e0e3cd86088eff1e64304477d8f42182238bc79f0c11169e3c185a68c831df42d343a18e2e0e8200ac641002918ee31d80148c6f18dc00a46338c660052317c62f00291cee02891768e13027c02791a68e0f11748aa46fd8bba17e237cc621228110ee2ff843a887b17fc21e443f8bfe10fa21cc5ff087111062ff8440850f0d4414346db8bb6450a365c2cd062d04360868cee8d8b043467646b9821a33aa355c10d19c91a9e0868ce28d47043466f4689821a3372342c10d19b119f60868cda82bf1a640af46718ef21b12336c08f1a0519ae2ee85f48317073c0c5452f88fa11fc1d5843e850f081c04141a781e609320b8c6e50e11020e1438d97034e041c8c98d3d02e235bc0498d9300d20434674866b029a013c8c8811d0cce365403090fb067e0c842978d8d1b1e020c15f83db1a1a19c2297c2130a5e0cfc8ed428782e2069c8bd8107021a464c6748d931ade19ac8c88d971a7a0434674814d050e047403086670cda3652333c09300d21be424991990ccd039604d80e482e308140b8426f821a339a0b8c1a71b26080c083917b0b6a16a413781711abe14c41048d9e8cf3124c1c0466b8072183c2ff87fe850f013c0288d10834f349c0d3820b021a18341438ce91b2635bc6af82131b3e14c4335867900c200e401d803723ba07ec67c8cf5110519e60868ce90cdb0d246ce466b9b26069c1058d5f050e084c6cf85311ade0434674860b0c1e17fc30685911b2a15c45a08cb1021635f4344892c8cd305cc0cd452f86ce0dcc6d7445186260fe2143c205034d088e0868cf0834f349c0d38d9300ca34f40a582231a020a1c6ce8d7d1ade34f40498d5300a2020c33487970d72367c0868ce90dfa11442978d5e88a30434674860f02de14c40e381cd03a633f434491e2850f364c0868ce91b32108414384511b3a14be30683492386018400c80370402072a228cd991b3e34f40a580651ade024c6a980511a02020c33487970e0e48946af42879b32367c69e8d6f0c1e17fc305860d0b223654253848f0ae23282111cd7d1ade34f46a98051021a33a414386fd0cda14bc2998d4902d211441b78d8f0cd615ac1114451841e1142111c0930296043467485ff08fa12048e6848307aa345c04f80e70cfa1e5434a86cb02c2088c08e8121039a478c67e466b829601442ff856909c212048e681a507aa345c355809f0e821a1407344519abe024c0a5805100ca020c228866a8cdb17fc351847c8cd7024c028810d19d214bc916853380760182297c10d19d206c4030803b1a91114633587850d4e199c3ca86950126052c2ff853312b90a1e69e814b0c160adc0328d9906e21084143820f1ade024c02880830cd61e143538d5f0a5e14cc6858d5f021a33a42ff860d165a32c40e18451148514ce028856b043e15a427091d28a5f357c0868ce90bfe183456e8b8f038627b4228c1fb23863672143cd3d029601946b7809300a236641b880830cda1dac39f86670f2a1cec21085530c160adc66b860f0bfe36542538679091e2e245928475054a174430d87a70f561ea43ce87990db61dfc14390d304e62ae2143c52f0a660a1c30485a702460e5c228495d88fa120c0b2495b8a260182351c5b10b520cfc1a483890d45251e33680828df30d9c8ff46a38a0a15a2344c0f90285069e10181a68c730d040304635a3ca01c20d3c10d0c1e17fc305860d041218d46af81a719d2364c6cf85310c7211f4255833f00c200e401d803723ba))) (q (q (ReplayFast.packedGroup 6 0x4ac68ad92af854e4ab637887b2a557117417b52a988ae185a953c1b503663dc2952c551032a448412552a3896e14120e4c6550dfe0cac0e4463f8c7e0692950c45702914a7e15e832506094a760b481a4935f26bc38744338866046a94dc2d50b79164e21a91288b1f163c3088592a53304ec8bc4a3f82a2027c08f8a3ea52f041c14552958bca16f2949c3a705f14a4616f928f8962131a946c27322c14a2e16f90d88e3b112c38e5271896e49c2944c23d019e0942943c2e905e2008a942c54b0532062410c81e6a507156c81652818abe139a93fcf8b1f3614c47d2527d8ea21dd293dc1a11f4549e62ed92778c4a17da93ac2d9079d49ce2df8411089a3572938c50f09ad496622585c324b149be26c926d8b72092a935c189099949a62ed85f6a4cf16ec12652658b96100c6ae52638f1217b2930d0e10c35497e2d0825301720f1292ec7210781496e2a68616a4b308d40c152578e961e242f85247a48e182292ac5cd0bd911462f08450a4a711646ce4b1f8b7e2c7a928c4b10991493e1cc83c2a49b038412d524b8efa1d4c26352458b9a08d412d92430bd948de8f7861a83070a540c152358b720942740d2351e0539067208e809d0b17349224e41a46e3a140928e40a4934814369513fa27e1eb2740ce811dbd491e3718944a48b096c2f592438c961e4a91fc7210f2217ba66dc10b19b60a2a90ac46508491de60138059242a1de2324c64907851d963b287aca477191c3be4d7f9afe1c5a886d10d078148e62df8d5c9d033a040948e3aa46f047c0908e229c8b049472252359cbe048479c5231808601e2917c5450abe1d2c3d59226830715140e1877f23fa0a220c0c181030616f2337c0670cdd342e1628d0aa45b027c69b522b81aa094a914c1eb00f1489e2e7861aa44b40cc1989048a447151c8da47d38fa61e1a910c4b121d9487e266921da1d617b290dc3ad07d60b442de5209861e008a901c5bf0bde0a6453b52018532087487951ff8ec614da8fac57723e7191c3c751e5957e10928f0c4170e5e19628efc02700dd47762108354a3b71dac36051d583a618d28e9c53106ad4746330806ea39f1d243cc51cd81220d9c69b4ab980662ae233ac333077e016433a80c0a39702cc08d4d37809e34da8e4c0490045470625e91bd8bc616f26bbc0ad01e12b7e0a691c101d1254e6bb85ee8b4f16bc2d391569133181c8d984670e32180687086188b4f169c05c85df0bba176c2e285af0502464c06c824b030a460444c8293052e0a5445b888b117221cc11a8397032a180445f489985420a0444c89531136222414c8871031a21740d781a11f29254e0c282810c0a0a6c14e8a5b15b62b7c4e69127032a254c57081a1095e46d43a686e509d2139c180855b15aa14745724899a36e181c241889905362b6c30391b30e324384233829b22b6296a8dbc8a105362b628dac4af099146ce1cb83ff0785469e8708d30a32f156c7d251818c4a0a0415ad18f0569229e27386e50e99226645188a1114e1c761cb871c8c03181430084af2301169e2ef85dd0bb617142d7919705260a5c14a82812326036412588991102230448188f7046a18941cb85a692571d243d845a7832a248430286010572085c117892b1252155c25885a70aed1c761ff8d3107861c743d6519988b612928cbc5db1609464e1408d60a31b116430b518b88b20f2a8bec5df0a2e18842fb517b875610ea8bcc0a7022545de2ab861aa2df16bc8ab516d879616dc26b5159874a0f2a8aac29305194506166831885fb188430b42f585ea006c17e51338efa191c2bd512380860b1c17b51218b721372886c7210f3144263118616a20b17748a450fb88aa0e941e650e58f1246b26adc5431ab5436638d874f098e16841e0442b88de10aa29cc5410a71435e0ca8250a19b146426b500b84fa094a788c0ed0bca0ff2766c5e504d536c61768daf87460f3a6d5c467080e125a6d2c2ed07a536863138389095514ee3be875f0a75367e2db84d909ae012416482f69b3b0e8c1e64d998472093a6cac5e501da09aa29cc5570a71364e31386169b1f18ac15a4d8d85da44ca6abc465084d1d1e6ab87469b171c843c885ea9aff1c741e14d798b8e17ac6bbc78721c218726bac21f0af535ce25d84b9004535662268d589a93111c6a44d71a3ea0aa26b7c0dd04a1359e10e81e29ac709f415c4d5f8d2618226aeca770bd5356e03480671aa91d8e3c587629ab30194031829b02ba04da6abc78b0bd53556258853a9aa718ac30b4d4b846a0a426a4c3990851350e03483730e09350602180769a7f35040a88d3e9a833aa40aa8f109a7f054c7664d3d8cba1bea69dc30706a6016a69cc12900d918d604480310c6934ce22d81489a5300b4193830706a60162693cd2720160ccc8004d27864e0cb480244a9815a044a251c4a90c26128a692c0b30225348e01e910c9a3b0eac2298477087134660cd823b0499345e16283ed062d345622e86169a230b4416785bc9a1f0b2c17b4d0d8472092a685c3390631341e1b587049a0b45641534d03806e01da680cce300b133e60208cf899fb00fc03b4cf983e201e267ac2bd060933c605280f08b4f191c2d34cef89c20c62676c16100de197434b4ceb85960bea674c6770cbd339e919838099cb0cd4249805d23120582331c093025200bc3314ce38ca2) (ReplayFast.packedGroup 6 0x17c29d2d3a507e548762a1921d251d49762a5874a8eab0b7c8d9925d0ea94ffe22793fea8030b7c5da53ff888e112c48553fd8abe173c30c53fb831243b29fcc4470896307a2fec6210bf94fde1c484a28bfb14742fe53f588ce18629f9c4af0b9243b29f3c55327cd4e06957939e8e4f1d2439387210ba24e029f8c40d11a14e061cb846727014fbe2f1826c9a77119c69d510d8b8644322fbc5110bed4fb62f280ed07ed4fae2f0831307e54fa62e485eca7cf085c2c753e58aa64e7a94dc2d325354f8e2858503040a163a9f0c403081a32129ecc54327b114d625a855f0a694f7e1c4858aa7bb085c1bd8594a7b730dc2a58a16a7b3151450953d789ba136428c82f6a7ab4f5446e844d18094f56225844f11c54f4e0208076a7a305743d053cf842e07ea9e6c54316c54f2e0d882a6a793150c61553c78a8630ea9e2c54311c94f0e25b850b09b14f062f084fea77f0b341af53bd880624029ddc40319114ee62588543276f446426453b5842a16429d9c5db0a114ec62f08508a75f042c46953ad8ba211bc8f853ab925612523a3c747092d4ea62088409191135762e58d5ca74f151c92b53a58b6e13fa9d1c3ad0045485e90b85ea9aab150c6aa53a181da0fea9cfc5d30c354e762f083f2a73712d42e491c524c54e668a38d48a72f0b5416384d6a72b41143d65393875e008a9c8c40d081e2fa29c7c55b21c54e360568114a5eb143497a538b8b9e156c30c5389a44615dc0d884e6a70f31e42ad8c7297ef155c2af8bf6997f155c2af8cbea70b155c2af8c74a707101c2088bbaa7030f041f0832309294dfe1d785bca6fb11943e9537ba1c2456a9bcc097248148969128de2a6ef150c5ca44a78c4e129a9bac40d078d4dce31f8102a6e3150c9105135893644d42f8453d896a157c29e536f88ce125a9b6c46707fe057469dcd31125634ea9b5c2df22592fee96d8bfaa6d3155c871536788160ffc5e8536582ba4d8e6b885ee9f5706847d55321845e4c829b0c04904014d7e3a590e495bf013c56f51cf82ba473a9aec5470c114d6e258934ea6b3102c20688daa6af102c2068bf2a6ab171c58f5353881610345fe5351843e44ca9a7c5c721d91d8e3b185388a77170429d534d880a313a9a0c20f0b194c7e205840d07fe2f5298cc5cf03424c6297bc5570d0114ee2a184b10a754b9e66a8547199935762038d5c92a7174c4a94ce581223392061c033018546e61ba91b8a5cb021c97b44e58b9e13920e4c09103914afe04681609133174444c43e58b960f92844c37b211104d614b81348c6701443195291a5ca4b9a8d9c5432521355e045806e9a7300bc69c442b873a10aa69ac4451aad1ffe31387fe84bf05f412f4d2d86ce4c7a695c629257d348622591b281cb013c0724d1f80ca17fc0348d2d225234ac0338d210416347c1078d350b6216a49a0534b8c461bf29a4c0d125194d1e03c801b06bd4d162718012a68700841af534189c61424417533f8d86078a99ec1890a9646d2061c3bf0185097e12f81aea67705cc0d753398af647cc2f853378b7609b2678c64f00b10c2615e83088c7f33c40824013802618fa99ac16f035146de8db8293052e22da999c293052e22e2722c4471c894cc682390590a623f4a773cee72662151c61b533198823b9e2a085431871289e513854918f10f96201839707c9391622788e09c7f38fc7228ee6a65f11641e652e38bca178c18d50898656422296dc55b0aae2fd23b7d2db1c161dbc70752dba5c64b6a996c2df12e54cae93e8576886702d4219532982ea066a993c3a5087504d62248134a64b12fc01146018b8e1802991c2c5062d4c863148590a63f0afc1aa4f7589de0c627b4cf69036a3dd298ec45b2637189c91e53198ab6186c3d686d50eb6168e12c85a309cd229e25792230ab6229a98bc065013e05448cd51b980ca014c1eb815323724a7a98ac4e303494c4e223839907814c462a38574a5ef00bc97b46458c8a17c28e7d1cf09354c3e20c8478a61b10d408a530b829a024c69b4e3f8252047c71f53098c4612aa983c4610fa54c1615493038dd641163c591ac9fa3415c82285311fa14c060aa83df01cd4bfe1ae90fb05ed4226844833121494bf622b811aa5f711fc21c4f7583663dd2319c06702de18ca97cc6770d154bde0948cec99d300bc0438ce8a5eb12dc26b46438c8e1bc42bb8605054d0e163218384a5e7070c86944e58ab61392978c55b244d4bbe9778ddf066640ba977c32d064a3772976c5cb0bd54bae1959048a5d30cd481d52e7a1120ccc85452e5864e0cb484952e3865a0cac85e52e182de1e323e9c7d323594b7e70283251bf548f62a786168d8b48f43534287850e1b12927c447249d4b76284855321c518062f586010f0d4b6e852833521514b6637f91d7223a476400580e6a5af12c42a184c8a5ab12dc26c52d38b6e16ac1fc45078a4e149425b84dc8a07141c2d58502a5a3385c0a68e12a59f06d47f44ce9825233a2966c5c70c314b2e21a847ca5930b0c1aa522d82a248b2963c4550c2d33a60378ce9018134ee22584968027004c0038d3aa58b02e407d52c38a9a135a960c2e50dea1942935c54b24d54afe11782b8a57b11148f852bb85c218ca69ecd3d00dd4ae62a88616a56f0e5c1e052b5843e0ab2694c2bd1a513da67b481b71f214ace0d881b31bb1)) (q (ReplayFast.packedGroup 6 0x34fc2de54e78a9a06549e1548f81960932953c5c3245d44fe2e9913f22b537461628fbc9b7b37446de92a71ecd4e6e2088aeaa4af09b405885bca40f17949bf51cd89b216e425c84bb04a242ce0658022a14f280420689fc8027004c9184fbd847608f40114fab8b7e495a69fc23f1a7d3e1e5048a4b081628aa74ec5bf273538361d594de9ba353cc6e84d3f8482008a009c1950025320e10a8082802750ec0094b43a04a124c79c4b3f88ce320a567c46129bd004e2a680130b0308ac0fd43ef85261874903828c8027010c00982c985d6034c0f5d28904a208ec0114013841607ac021858106b2153417b912b058a0b2410680831b260e342c88613002610fca6f81070276118423f83ef05962b3c3e98b6a959f08cc10681c126922cfc3e98b4305221b8c3d9915b159e187259fc20b03824e54a738a6b12be3eac59f43ef87de03f25a1cb430abe2cfa009c11b08fa0344129948f07f634fc5e6801320de419c8398ecb1d3a47346f84013a1863e1c80b90b3214e3ef470690bb06e6138c0d8808f002553ce0db81b11b8953c61499362a557119c3e945818a9a083c0fd857f0b0213642d884b92556185aa77cde71fe606d47d14d9388b6364aa76c195040145962f29164a9d703441294ac7958e2ab29c1d38316b22de42058b9aa7074e0c207840d169d2b3e2e78acea9d3103c5764c678502094a5f4cc67191610045f44dd19f1e4a9c6e854e785260a24903861ea5fb052497e8140a9cb1b543d654e388b64422054c0a9015616f2a64c5c72991538608d8140a9bf115c21c512f846a068489752b1843e4ac2a6ec3b30875536e0ca84dca72b4e54966535f8b8248741dd935ea82f505c1e954d9a9b2103c2018bd0a9b32f142048c4ea9af2d242048b6ca9ab0b7c88c54d38bc21402a68cd7701f9004e195801286370b1418d54cf888e3092a66c399072e2deaa65c461094534a6046836f1a51529e2ab94a6a8e351c43bf51878ba2461c30c54c98ba2174c55b54c7a55a186aa62c6310e1945a62ed862322d147962e8846f073a479430c51efa3de4bc2253c461094d530e16f8bb8a98311741e654078532501aa5fc4b50a6d312e2038c4a9abb16fc6ae459988ca174c8ad87ab23e21ccc2cc90e8a97b17842de9325897a4c92a5dc4bf004552e62e693faa30f461c1f154b78b4a10929fdc4b10a864feaa5ac095248152ce203840d143952c616c83d2a8bb0a64a2e50eb8a8643aa3d2c62f0f4952be36186e8a8230eb425e9410a95b0eb48e04abf8896119490a8abf22b519963328380a4a31bcc32d46498c9217c28b9c0970ae245ca875c5eb21d64942a50c74f0e364944a5083c2a1970b7c5d746b58eae1ad48655261a4c21dc29c0c557270152ae13a94a98a2a4442a53c543043e4cac92854a58ba20e7423791e50c39528e3a892228bef18842ef82750bed528605c8b82a93f177437c549d808a19a2a4dc21f0aed52660c2824aa43348643188d2ca92f12c429b5119a2324a3aa4ac1e50d921d5aa42d485054d524e25a85d70aaa52460d084e6a91f03d40a1548d80420ed29edc2cb05f14f669ec93daa917344418f53b98b824ee2a44c47d07ed521e0688250a90b191c3765483875a43c299cc21f2671520610f89e4a88f15242ad9446a8ff087410d8966a8fb09f46b0547b8a3651aaa3cc21b0aed51de1d685bca8eb155ca18547384ea4582a38c731084951be06d946d83320942a35c283222551a6233938aa20b18941ff840b220a2f4aa33c21f1279519610f8942a8c74a1c26b54618aae4e7aa2fc2f109b5516e10e945aa8bb0864958545b843625a2a2cc6110571515e2ab85d30c3133fe3a58cfea8a712dca2950cd8a9a43329e0c2132781515625b84daa8a70c4c9e054518a9a4f0aa25c54d09bd4fe69fc944aa89f302c2a28a0aa89b006401082f6a89730142228c02a37b12dc8de521587324852a24cc2f0a8a28428ffd1ff0bd9289e51385410a8a28a2a23c21b28612b1e563840b1515510e225844719454e0e9c18b70a8830864153538388222d229bacaa3081e2a0a98fc39722192f365e6931f27065102624c44b26e92f366248bcd288551162228c5e989331246348409177d2f36201840f1799510e5f5840119195106629840517913d3625a85550a6d3d267a4907509263d327a4c48d09163d22a1fcf4b20e6123c83c51cd87be026c03491cca87b111454851858b96173455840c1818246140b0543b858e0d7aa16d42d0a8a150450c51c7809e471aa1cd4391962151452154398a8215245204a5794ae15142a08a58a86f310c2a28a1aa86b117406983d2a867153417e52afa55e186aa18d1f52359180623384070c010ab637482ac94af33542a48a56a85b50b4620542f889a23a2a16c549142d50ae01f8074a853111461254278aa61632a12c40708222f42a11c445184112fe2f184bf0b7950862378465191950662db85ad2831507e5b0844516bd50762228866a83722ec22288bca83306ac284541785b24872a0ad0eb0bd5504e2a684b70a16135aa08c5e10b794dee9bd8491090a503e15492ad22b54dee2f793630f0e12249bd540d98561134472540b96c2113445a540988aa0e94024804507a1501e10c90f2a80b150c60353218a9e4c8262acc55088a11244794c5598aa113447854038aa6085c2c85137a26e) (q (ReplayFast.packedGroup 6 0x45f28ffc4b50aaa47faad4c0a72619569e14990d3054e4f3e0e093ceab4b0a4c879417d82fa092aad1c18925ad10c6169843106c944e614a91389f0308442844dc19b820cb47c04cd78032335aad0c23b0495567e118959d8aa2065496a559b8aa21362802c3312009481e9038022a4871734acd92432359566e0d0952c9d6705440a581531d65566649c821f14514bc64f992f113ed251e026808f128d457e2f2915ea58f17fc96352cd88ca4b32060c09b029a0302acbc03700f156566d382c701054d168d9840f28294b0692984591a27011c1e5405b846a0a22004c0090122016c32c871506da344a85cc45d07a142761d183ca9df7019c0328efa9f730ddc9a24ee1805a0afc960808500b5193632690d29d0f170c227874a9c873ee484e84e3217138f671e8125023e390a71ece3d02523b82741ce2d1d06048474351f3a3e615eaac9c249057100ae015805880db009c0365591813e039aac7c4750132563620c8114ab1717a42935323866e4c8aac4c02700b102c605880f0ab0f11642555585802e5612131c26504c60ac271cc06700ca38e2ac2c01f05f150fe2a884d69ff7234423288ce9e5b3a3c7968ffd1fee3fec1df84931319338604a8ce09e933d24a1f4919912a21a40d08918ab070b3418f55818cd255fe11c8271008a0932abec33f00c1190e2ad92f1043e1ebc32187b28cf30ca433c557b85aa10fca1d84da84bb013c028825caaf3153c0fd557781da040a1c1c367070519ae311866aaaeb17742fd55739f7a008c063824c8c930e5c2018648a9ff08e4a7f557181b20f3aab7c5c90abe186216ac5b7087e0b541af47658eca1872ab6c5ff08ae0bf2ab5c29b055155a623a810f23421cf2ab3c75d0f5d55961d783f8aac74bc48f69222aac309c48b0555f8892557614b874aaab709c468642b7845e18a415b555980921a22a7fc27329fd54a620195290be1555e27190409a27025c689555582fe06baaa9c4f71a155406014809d023e0234087950100b155461ba929eaa9f0da41ed929eaa9b0dbc1618304aa970cdc68b5549813a052c0874d0186663402aa3c48d029e4afa056c0ad261919d60148674aa8b0af41929543877e0b8a993c455264d5506047805aaa7f45fc0d4553d8dfe54ee88e80e6aa734ab4a7c5297846a4a5a1cfc09b073e0f8a231c10b08c50286050809b078554de1939090aa6b0bb48664747889610343a351f3a3e617b2a99c3d907b642b2a98cdc509c6377aa97c2330c8154b611a8258aa57153c314822f0b1954a63c495278e364adaa92c55b25e24e2625785470f561eb43d7874f0eb6191c9c4543184361524a1854978b9217b43c390e125e150861769158914f173c45341c986d207229ffc543292d31569ff8c54a51f150c94751998c46466269cc0871a713f162298fc48d9f115c36753158aa250828acc45522b1437e2ef90de8c7b013c31e479580ca1e5296cc04f25b11e5e27187972629058e0a68162aa470cc40168058aa430194916551f8076457292ec5c124b954767de9192aa371254495861caa3317043a55517843e43caa8ac04705ed35c66b885ecaa27057422684968453310c2a08c44840308a4100551188ca456aa87d2911c1d5436077831907f1542e077826ca40f34fc90355098b5a16bc05b46ab8d562d7aa83c4df09b212e417b550596a6157c5aa55038b7216ac1355501a3421942a7dc3990789538623084a4a9bb2ea42258bae958f178c2824a8395062b1a164c2f30591535e1b18082a84312ec0c784d89947090408d4b3fa8422cfc651548f9f2a06cc6ed547786c2020a112c4bb04494f5e1d682d6a7871794a3b539b845608023cec4670f394dfe0cc948ea3f308e48e051398386077a891d4d70806103c5a54fc588ee45ea355c44716b51a9e03080fc8d0b1aac35386849edb034c87d4e5b85d60e9c1e84e578a8a2c1a2cfc59f0c39391e2a28b669ac317849bf469d981e112c61942258a9a0892009c69d002603440a44d579aae3f1472d81d71eed355e6ab81cf03b2395a6abce4703a63db23e8c44b16b51b3e08894dc8d8b170c607469d88ae004c362869d1ac11b163628457002609240a0811b0a6653ea362c01301a2115c0a091cb04a11a9e10687d103a61a9a351c0311aad05d60ba81ca8d3b034411e94e08d130b1c011467d84fa53aa157c2af15e2103c58842af881a4e6a112c01900424f5a005c0e700161c120b1c09b01cd04fe11782008027004c314813f0a9a117406e86170b6a51bc128819500f104fe09f81951a1104fe0098163027e402a0b1c54d278618a415183590ad6047430b85b104de1a8c26e912301060abc355868923f244e40a1867d01ea052ca80848302c61a7436786c5039a0892362c20d0d8954062d485b3021a2f3487e83f8a27344ac89c54838a62071a6d3cda701054dd62db84dc95074dd42088a82a52b4a549039482a8830a64a204fef9bc63fbc0da8f9e883f48148e2841f051553fe076916504223b32a7ec13b0209536e1ef922c8027004c02094db00f153ee05680fc8027004c2a684dd0b72521aa7cc293055153de1498944a52b08e494a54dba9b616e40ca9486a9cf115ca7354db8a9a004ca6d54f581d603f2a73c3b302220d7c21f4a8394fa2a0c2068a8a8b2b0e342ca548fa1e23ef4a474013a462539c00954f38bc6) (ReplayFast.packedGroup 6 0x101c2068b6c800b001c71580051b66583cb038e1b036a1e5c711820d1c3a002427091e72346193c6568e2c8013388c0038e2b063e389c0028db32c1e581c70d81b50f2e38b419a805d1c62342c00440078e1a0c3418f8e27034a138418e800703160fb496841a5870638a4719830d1c46083470e85312c0e386c0d2960f000a36cc0da91e70d5a1dac6a68564800f0e0c7148069000e583cb038e1b0f2e0e0c7148069000a36cc02681a5063e389c0da84e121fe2b7c7124007834a583cb038e1b000a36cc0da8797009a001a186c31f06190e0e711831f1c4e00146d9960f2c0e386c0da820d1c3a38c419e914109c250ec8f38e25234600b4327953b066638b20c5c18b1c5d0c7e8bf80051b66583cb038e1b036a1e5cb018fb8861b58247134005800a38c212fc2c32b99002eaf98060800b002c71980051c4e0d0431c8f74800b57fc70980051c56385c8838e2d02f70da40a6832907b6097c00695ec8017583470f80051c56441c70b95ff1c260534027836d0ae205ec7138e2d2bea0f6c005425f86520c7a0bdc17b00ce38741068e2282f70d0418680051c56441c1b695ff1c26013c70b814d1a361d0c2a98e2102f6386c1a0848f04be38a436595232251097eb068e1f000a38acaff8e131c2e199c716417b868200147158cf309ee582c12f817b05a20c749e181ae861b1a947174005ac1e0c343868e332bfe0d24030801b062e582c002430d8f2e1c3471983492bfe384c70b8e191c5e0de40a68e27221e0f7c00c803d25b23894afe82bd1c360c34270922d0d510c7e0a683db26f1038e1b4832312b90026712802d066a0dec0da80552aa60e0c7148009069e4502004c6592b06342c1ea8e25063e38bc1f68e131c4600b432791a30ca20cd40da8797009a083410a8e1d1c66019c39d836d0e0a00240718632800b001470d5601886a0d92a6dc37529b556c605980b507cd069671182150349554e2b882151c6548b612a81aea2ff38cc386c2151c450f9e27c84fd0b790c7e245836b0e8644a420c818b08e905ee18f8cf307ce38bc716848b1c6605ec70e806706da441c01083192aa60c841a08e251b6601343869129075605fc1f88e1302aa45fa386c36d1c5248b429882bf0e190c7e010831eab1f0cf418b5419847e506425f554186ee138c183553b836a5502916d1071c5238561b383808ccf0f640288069029e0dac24991070cce346c9168d37023a1d0cac78e14aa470f5420c8474a53b023402c4e199c5a38c4b07916b23861a947138e25057a0c947108e170126085c70c80f71c2605341ed937906ee38cc109820f1c3638740fc81b125394de696c8304a53b073c49a46a58d4a38c431cc01b0c711a9618c929d0d4a386a94ece1726f238ac94e96110632138418b83ed1c260534711910725c2083470e529da6f238ac1b6929ca6f30c5c1f68005253b38cc7ba8e30800b385c709814d2c2600128bfd1d90ca6548a883c0951c2d43e6343871507012b7e01691ae8c9b0a4c32647978126385a3c6c6870e060c2a354cadf00ce082c70e40078f1a1c1400395b08d4b13dc7184357857e0d5a350c57126f10696719837706e6389c9df8e288317053c70b400f86d6441a002c3d50f2e003c7138005034a138487c96011c61001635286a90d42447407380051c4614cc1068e191c3a081c0c58e1e834b4a742998e18801f0f543cb84e306ee003cafe830d1c4a0aec01e82f724a60e32007c6ff0e0244748bf80e7001e06923cbc321067e0d147138e25057a0ddcafe87970dfe003ca9d5613ac220d2471856118a6638640d8960f9c3e58361038e2280171c3c38591bf0015582e1a084f70631582619e8e30a3930b2c8e456078422388a8edc1c723b61592b02c33b2bc14b8603392e0ac070cb471656018036443aaffc0f71c4157f627182bd06ee0c320c5c16b031538260f892309bf338246fc832b2119382619183271c110fae5ca840d16e50f9e1f383eb02fd57ee1f885bcabf334fc76649af8bca0fda1c1c091135e0e0aafbc14d07b603a2afac36909260ca41c355f380360c623bcc0850ef157c61c185310e1b1c343188356abdf024419a8387246601628e7c29b239d57b669b92d92bd7004418255e99efa3e8c0d98de6885f10bc08b55e785360a4c44e412f825e4a12af2c299053621d2af1c32b064637eaaf0c03d00c1577e2278c08abbb116c6d04d9984e636628c6c39708060f0a8a2c5ef228a434a741c627231938fe71f8e82abb70bb484e55d988b23692aebc2812ae93a260eb81d31d1157562ff914788a6185a214d1470851574e2d785b909fd48062a49200a39f11348e755d188a610faae7c12102c157368eb8306ab97155ca1855c98b5e092aae3c54f05f9571623f85dd0c59570e5b8844d116d5056a0a928eab83113422588f4ab7f56fc2248447114156fe452844f161d506ea0d844d08922e22a14d429185d56f62a09238a98f531ca7c55bb853a11343a544a1894218542c555b988ee1282adbc547247156d61028500a43f151c90f55b3a33a1ca21a9c3532a990e8617f83f2802b0e8400a55b18c9e015a69ec08b1a7a5532ad7c4af249556b60489522a233150c88c4d718b9a35c2aa2c35901f9534e0199544a763534c9d883130a4d56ae2e98297246d47b68bb91ed25ad52462eb9490a72f4e5c1af517d84ea))))) (q (q (q (ReplayFast.packedGroup 6 0x389270ec0df1c39468e2a691a289ff178427f4685a33e1a12a32c0852b11517e1179578a88b0f5caa85443823e552209fc54f027d38e60318e38a5830e8c9604599888a1662932c5c324c9495e1209256a737153c9cd517386da45ca98bc04f262d4856149828a897f111c90a423f847e12fa5e5cbcb08ce2f5a8aec04522b94e9604395cea66f0544ac85085835e095431e4df986e2123c69694c50f0501b60e9806c9bef16b499b4b43968637e41968329064a37da5a1cb43210a0ccc1978dfea10b420c19a8df496872d0c84248a78c4a229a8d5c2c5235544d606c8d9c854b0a9489a45a38b461bf29d1c4672a3534562a78d14a65b119c65647478bb20c0425781a109d11b6623391f087c71b64976439f81c20ff20afc3970b96103422585eb0e8e1e243c387910e361c8c3a4918d256e0f8c1cf84950066053405f80950cee057a93cc51524f11c9e2258726995b0574656532b81ae0bbc1e752f18b9e156c9c4938a9aff170c6bf52ad8ba24834956861ca52b437c078528185ce0f2a930c449021651c28fad1f50bd9465e2f083132749452618985e107460fca850c2d924e115be2b782a69cd7176c8a44e298ab612bca484cdb846a336a6a2c29b0e2d33ce3a0856499a70b64a094cada2b64ab4ab54b4399e64282526c5ff074a502464f42b38c520aca519cfd51cd6074c7fa4a319462334c2af8cd49463155c2ad8cd0944b09ccab980d522c1287625a928093ff053c6bc49fd843638a24e1c5c10b862f02272c4af2716559c27249c18ab632b24a1c0671a8924ee5a1902684d7469413549358c421bf2497c2751a19229e13f85d7849616bc2fc45a3874636741e5804705f20b1407a83f88af308e494a43a18af2168c45383a107fe24d42eb89ff0a3628c22ebc92f126a45342eb893b140614343218a049277146c28a8643149924be1ff893b125e45344994935850224d4261856b0dfa189411889391a1a51cca4e8db292730a847f349358a8e0ffc4ff893b0502145451984af0ab615dc3b987750e9e1d6c9119491030a34344e1492f925e24d428a89428baf279428a85d713e50e8645385a30af227f428d8515144624e451284af0a8e173c2ad93890aee4fd49c58775143a1184232875b0bba287c27283ab0741229e50d840d14150ab6899874b09260ab22d1c5a30af2229c2068a1a928308d48e248a7914e176c28a914b13ca087c49a48a787fe25044ff8a330a3628c449d821f13d609e48a589c30b5e068445381851a8d25068a6894128ca27ca4a0c5d7043e24be49a851b12820a042a3844b0b86156c4e0892f232e1dcc3d5857509164e2a8cbc74f2446061468649c18ab6151c9cf87ab2ac61d2c0c2829b29d621622ebd14d0ad6279428d89f11266173c2ad938925e1168e10b85790ad627f449c959913d2168c28d85151446289413c89c10bae453450e94690ab64e222d1d261145628942e485ed0f0e1b443c7875d296624e4a7f89c10342465c2a985a2a32f289449c82550342465c99d81af0476351a8cbc27d232d49862bc89fd145652cc2b5850f1446151c930827d1b6627042e692550f121e3c3c3874f0c8e438499593b1095a16e4a4c84c8a657154c2ba848b0c31498613e877b84220ac22bcc56b09060c842058411080a3e1c50e914d13d25664205848308220c847c38405143a45344f4837f0af228942868a230a8e15ec3bd86f124c14b668b092d1a93a3432930d20d13a515e62e7855b24c215e269dc3ff1a754b1e7d585f11af21e4c24486f129f14a8e2af94be863f0c7c280527d880e4bb2904c14d02c13c462a194d4935f26bc78880ef2411226e8b187ab240a1ccca5b828a90e3226c439829310e1226e14c8295113527be14e829b13dd48b614e829713c500261b98008a3a7474c4c052119a220c5a8f3c0db01964c928eec04719d5474e9968978a347146426c407f88261ca4395919d0d320c14040807f02c145fe1ba848d07ae0c14ad98412818b0efc0625121867a0e32883c371091a11d27e3c09d0ce93efe1b891dc828f011402081469f7301340da91ae8f2f070c3cb40ab81564e8a7bcc2391edf47e4a5d4f4d8a9e4b1a6afcd73032a1cea09ac2971abe04d272ec0a7022939661198b829c930654634c61518d238ce89082509c630ecc1d890f09c5f3ef46d385bc9c5b103491c4e2b803a005c0cd4e298a92156c995933c9c4f0a5c91c41b39f7e3e240d98e109c4b177c2fd4e238bda48440de4e219f7a094270fd23509b538762dd946c9c3712dc287945e9c3355fcaad4e17847209cc06a824e9b2b08e41398d949c0303b46d981ab1c2638041d6831507f1384e1398d0c9c0309cc7098e0089ff12f418a84fe9c27011401d81009c03008c063928c9b6708e413991649a9b0c4c9514d0ba90a15da467c29b052622920ebc44f119d073e0eb8e5d1c92073c72c4d078b5a16ec13542b3845e0aca679cdf906623802656c547095e15d493e84c698d30bac1798adf879207aa4aec23d0196435a3cbc5411e991dae17683cf0b6e433239dc55109b91c3612d83d922b50a260e18235052a0a22354c29516011a9614c925c8ccf032c0a146398326037c1284383a8865114634431f8b7216ac134430d812647620ebc30d1f8e075c7bc430d83b2074c7b741a58c2605220c5c0951a0d002615f91d2800f) (ReplayFast.packedGroup 6 0x3c8c80d90ab2186024c03294da84bf0384190836104be15c47fe40af807602bc12685bb09e2002c1a4808901c234dc4ad820504221144ab884fe9d5f3abc1ef83d920cd3abe83483db20f113fe7489027203e40b481083db077e3142057c03b049a084c760408982e600ec0448eb901e603dc757824d015e08e4ab9821309fe03c2764d28d26753b06ae98ebb86223ef275cc08904223b3a75bd471079d3abe99d8ead81e64a32755c39d16dd0226044933b251a084407980f91d7d39f614d93b89c6b0b4c51240899e9600ec0b984f109da14544ad84f5069234dc10282111da238dc04482471cfa39fc71a8eae9cff17fc76a4089807605cc69b8e371e963b442788211040a14544ad8349011239f623084a31d91022601d81731a6e022471bd0d52ae1022601d81731e963b441a48ed7011238d624084a281133b5c2418173042200ec10582051e9613c427684f509c2002c1a483210bfe3b2c1d985bd1c5e090c69282bb1a063aec71b8ec11c6a3aac75b80891cf938de73f8e371d5a022475c4ec1812e0db41c3870f23ae0c1c7604ed7807605cc7a58ed1040a13c4276851512b613d41a48eaf0bfe03fc1218ed58b7a0ece1d98f4e9da311441d693929d7b116c0a14eaf88f23b5c76a8ebd1d5e3b6a765c17300763d2c27684f51eb13b267648ebb1d963abc7684f5988ae17fc07f8143048604442de8f4f8762008a7a5c03b09da13d40058d37042203cc07b928d049a082c10285bb015e3ef407893d707e63d2c681842d86c210b421a814298ab2b9462a893b19864ee465c4895923e21a444a85cd1c453d2eafe8d251d223f247818fe70112397a169c2d323f13ca61888da71e513cf610f92ac9e530c44ad880229dd3007c05a8e2e9a7b00bc0948d3c9d6703840a68eb302aa3ba269bc3471a6d3c3e46e88ed11be39149324f07880610344cb4f0185361e82679c36906da0d9c84f425f9e9641f4765836d012a013c0a6825f21323f7c337853119e5097e0a6804f012a41bc7ec825f2b113b7e0bd900e9d87128cae884809d534cdc7874ea1936e252410e89709a6f084c754928d1d5234dc99d8ea10676574c1264eaf8ae23992750c21101ee3b3a1c3c36d0ae20e1a69bcd3704223d3a69bc33b1a6e084483d817b20d534de0a68ea9067645ac75090bd214a026c1ed820b040a3f8c80a821300ce024c69b837721813aa6754833b22d6084407980f91d9e410483b817b20f53aa607c8f409d273d947ac84e31e513a262e491fe9ccb436c6638c9b07fe31f26c0ccb908ce32420e3c16f038d34e60bd8f008f4b1e940a8814d1dbd1e96754814b1d5d1e8e65f8cc28d4323ac2268c3089ef0ecc05b400b868213dc005467587b24cda336d0951fb614c4845463b881e10345004637a0b2555c7d14633981e113c4764221807634620e9c29d13a5068e1b686a0800b3a240024089805e02240e987a282ef3a4cb038ec309523c1c04e8253049a05dc11e81a31fda47dc0f482051cca3f347ce802f024a05bc02886330442378431b82bb004601248188675209118de04e80650f4908867498ec32c0e12a47838065013a094c12681a31fda47dc73282051f3a07a47e6816f00a2088411e81770b5e16ec6c0803b0a66547c68c82bb20924a1cafc90308c67021c79e4221805e07340c98fbd057618dc32f8d391e79068e12682531d86581c2548f071d264094110819304223ef47ce82bb0c66068c0498f3c8c67581c749802f27a639920d1c051039a027403287a31cca07b47e6816f0c6618ec32881a30cda02fcaff8de08f47027409287a284433b0c81282531d26581c2548f07013a08841068e651f9a00bc092808903a61e8a110d60704413b0e7498ec31e7a581cb0692c51cc9583604d802f0252021cb05c0bf0cee197c03755fdabfa0502b03d025049a08f412992fd2c0e58268b082a0ac0f33e4108824d0b7216bc02082b90c52189410a8fbd1a12065482585270a3e580e1888508abff047468152c59a06038496255f980ca00cc06186730c5e57e40b78f9cabfb4a848ba55f984224092ac4c06723b11af696486bd2a9927062a885192b124c5494344e593820dec19484a308c21392217c43322f210bc1e655f59876152c50d55f3a4221422ae7c5cf08ca1872682cd05225d49264a29249225d44662e09118a1d34814399828b0b4a43a2ae6c44917ad570e206924eab67143c96a51cf86fe473a2cfc7390e6e1b8c3d8859ea76b081c9da5589ab12135aaccc54326a955fe2f2957eab230c6496955899ae6065c26f5463a62a518aabcd5790d31226e0858449113555fe1fc8d079a0e08446fb55539a7e554a3d3c04909a61e9aabcd1bf266d554e2f291a52bf155461d1918aa7a311349e8459f8b3e4852aa4cb01089a227aa9dc15d2ad5548e0ae94f8a44f4384913502da04a3f9c2b8902caa37570c227844b1179540657d840d1601535660585411819531e4c085471309531629581c6a97f0574a63537785aa13725ccd377173144fe23080e1227d52ee7a4833f01f90fd61d5917b09520fd2a5bc113087d52760598118a93311946bc548586fe307aa38c0c901ae008a9d2c14b274928762e78a1c8e4f1004393546d829654020bdc09502f54fd62e893f4a273151489c494780ce251a964c36f259139ae3128e6a9e9b18a47a64e2584f6)) (q (ReplayFast.packedGroup 6 0x18341af852e81d34efc1ac800909f60184108801701f202bc005808307ce081497e81ff079e3494002c0051aae38fc43b400581d23a340028e4110ed03a60e780e9077e282a074c66d1c7a220a057c33b058a0c6419d803d0016002416282f709fa0c5c1d180af019203a40bf802281d30844aca40af85ee367430a92d505f1022619d8060801300ec0048060801f2f2c2328bae801b448c5c3840116f10026108820b12a20d24057800908c2128c005808901f20c8401d8173030a003c27a850f0a2613b427880d901a2091c1028e7f204a0ac40068c55208615c47f5400d86d605541ef81410019003e4a8800b011200240aa8349015e03e469b8321040a4cec109825503460c241b5800f07be00340748097012a1a1c79984f91e5d003e007809702e1003e1b58155009e044c78d8d391dc63bc42b88067001d0c268268fed20760de40aa83df001a03a403e80930d0e46fc7ad87031b4d068e0689178801b57b400693788283025c04a8f2a822701948e3400992a20d2405780f9001205040898213209905064a880af01f20224070803b02e6084c99d84f509da3b441238e7f0902415a089c009040a25440058349015e03e404480e11a6e00ec0b9820b0422084c683957f0226414c04b825501f205040d180a7023610d47b1817b2159068e04b80e10f4a068c184836920850c26027863d23b2027c8df8f1b2bee3baa0d1c06700ca3bf20a0c0f901c2540c12a82d719e6008c04c80a70f4a3b0c31e847f0f45044e74d901a8013254400580af011200ec08984f509da00241058205048e0384190817304223b4473f848102821e8c75981a2860f39fc72e4171812a3cc2004c0af00762544089824701a2031c27684f500160d240448d370642082c2708173001239fc08c4009861205c40a8800882e33c7c77a8f191e2a34bc1ed83770b7a0c2c21886fb0f1a3c72004c04f00ca027c1838fdd21063d546d185bd0862425c1b9800902e2346c049820520110c1e1bb870907b636b48468fe10b7a0af4218830721621bec3c6c63100111c263c680e68613428c85d908f1e423acc1ed8309013e54f2089c55312a2002c1a480af01f2022407083210076081499d820b042255fc38485190cd2153c06380d10b22044c31387a508fe1e8c0d190a3202642ec7ae8f2106ee0f6c04995208347013c0d18ab68f47019c0328ef88e1302bc07c933b011203844a8800b02e655fc6838255042208141a48d37064200ec4af87a30946120421a87a5191a3fb43848f1f1e323c5477283db06ee0af404993788e13013c03287090d0e46fc381906506ee369c1868f5a9b4f013c1bb83db19ea0c347a94c8d842203843d2820b009e0db46468d3900ca027c38490850d0e02543818f331e62553c7974d399dfe34e476e4c8d8346019c0328eee956f403480b817b1e69257e07c80e12a060b5c01180a71d861e8e23f8f490f4632fc2ad8cbc92a302bc07c858f842240aa27cc70328890b9608594a484bf17941fc92d30b66030e2dd895a815f02bc76440b58cfe1bd417240af815e09f405781731a6e097c10280c306f6090c108808901c200ec05a821305023b442c7834b12a213f427c8e7f0902257ca5d8b9a92bf52ec4d58c8d1666331c59f8f3c912b086410f8a5889ff17042e18c7088f3019c03180691ca9050673f84fe816b030c1bd80af02e634dc12f8243042200ec1a583111b4e0f9c1d980af04220224070803b02e634dc12f80c306f60d2c79487a50626254405a8669039a013c0c2819d00aa11e40a1814108ba07c4139847b297646147118f2d0fba45cc34044799a0634dc12f80c306f60d2c189817312a217a405782110112038401d8185033a0154794827308f252ec7208894816b17a4061837b015e34dc12f8243042249c40ca853f0c1a1854acb814906960f4c189831107ce38c41da80b51c8221c4787495181860dec0578d3704be090c01d834b094644041f3843312be185422d92711a0619a4102895092bf34dc061837b007612ac0a182050c2249c43348d0312a3082c0fe46af88b20f4a0dcd0d507a1030e05781731a6e097c108808901c200ec0c2827304fa0a041058ed11c6e030c19f81b928260e2423f86af12a23abc5be895f16d9254635794c91d5e254458d8b0d12bf103483d4951980225446098c19081a43aa4a8c293190a4f8464790e31fb214ac96346af9d5e30720dcc0c3067e00ec0b980af04e602240708ed104220814140827d033a01540dc86af29922adc75784610c3a1eb436a895115ce54b453c49519d1e087c4af952d12a13a3e569952d16892ade9838eae8d5f3ff41ed8ff8837306140ce8e8f299225ec0dc8e230d5e2adc59186d12a593a3e0c2819d2992306c4bd821f1c462e1a061c03b02e634dc12f80af01120384768824304220d2c27e84f91e5239fc839848101860f6485f495ba786481a12fc0af02e600ec12184f109da144c28a84f500160d24108808901c234dc1028ed11c6e39fc24084a309fe097c4ad8e8f1d3654cc04b906d02f60da4a908eea9d373b7c79b4e8f9cca15c474d8f491d1e46a47fb4e9b87b60f64806495b81860f6c1ec90a281873aa433f91831d36026c061905c89ff3ba408d425f89e213d4057821102e600ec04480e11da2090c2768e7f09020d24102820b00161384839825f1ec2) (ReplayFast.packedGroup 6 0x39c21c1ca7b0b9a0ef457483f5024e17ac3c48793240a1bc44a28107083e35e42309327070623640858bde870716fc2a3938f1d8632cc1c1441f8ab22f621fac127077a0ed471143bd824e0ab606e8ec0824f2ee45d48127055a107c24884c50b8e270c20183bd0e1a1e549c883f517a51e562a387950dc638143044795881a25140838795089e4d523cace8f1f8a2342386ca8314fe0fd622983f4877b107c5f883bd0f5645dc5f744c595d60abc201845315da0fd67e284771a3a0fd425482cd07f512462f88789077a2ea45db85471c0a3eaa1decbc111a638fc7434383846a171c87185ef26c61e243c3879312a6053c90286d10de20de402d8259241a024c97042ad824e115c54084c515d2047420f812708320ab42e3838314fa2f1c5a482350a8e35c44808681235a1f4c248814f06f21e243c3920521c21b444a2870d1df2096a1c1c4c5024e100c1de939107062f4a1dec127098a100c3ca841f055a0a842a383bc950b411436e43bd85ea240406883bd07763a5a3caca83070629fa156cbc11b461f4c23082ac898b2ba4093841f098a17c43c390e10f12481422b8a7b128a456c0838461087616eca3e44c595d2047420f84c515122d5c27ec5f121c635e411a93630f121e4c1bc8e85240a1bc44a282a701261e52262c5f126d24e3c3c487870f26481436886f10b8e2d1c53d805b054e54b410f821d23d5107e20f84fd15d1107e20f8af917e62f24262852705ea530c81a44c5852609f45ac441f824e115c5748293083e1314540c0d104fa402c0a481430a6653f2262d12307064e0a20fc41f098a2f1c9b48bc4898b2edc30285f10f12181c86c93692801107e5f8936917dd0e0e23b82ad871e128a093c4c5024e2be446d829719b5049e09384c503ae0ab44e1841f15022a145778af3178e2ef41c188ca95e7171c579888d27212bce0eb85470efe43848fe9177128a2f7408588d695df075c4e18bd9128a1b8c71f8608950b0ab42628127083e2a0c718862b04fa463a540caf315ee151c9aa441f83ae270c54085cd150a08d491c85f10f1248144a28bd90a8e2f1c20f8bde950b2bccadb8af6824f13141568127150a0a5c4659359111a2342542c2af111b18ac13e918f1a35049e262812709fb0a5c4644127898a13f42e685eb0f121c6c1568aeb113a2bbc92780b9024e09f4126949d0a4e3c2227eca5d052e2232262c2ad04fa13f220fcd790bd61e2438d9313088e107c26293549503270c5448a8515024e9a27ec0d109fa53aa718cd1b15052f669d78bd8855b0ab47118cdb1c4638c20ebc1d71dd2232a66dc9c317922fcc5ff8a8b15f22f8446d81d70707151c66d42ad85423bfc77589c301a23b949c18e3117e62ffc4bb8beb0706151c1564e319c6246b2775c5271dd63bf277fc2a10a4e41ea77eceaf1d3e0bd41c58b4720c641dc14984f521953be604f95689deb08741534a8194fa111c5404e318f12270c71f874b1c622ea274fcaeb05262d22738ce9f0252047c7388f1306b212a407e4eeb81a23b92747ce8f11953ba6227844917793b9622d8d3302860d648ba80fc830306040e54edf8b82492a76ec44d163d3b6e02490d49d9709cc7654ed78e9a1d649ff4ed58ab22f5a767c4491759366606c8d989d9703648b04ec9919211345d743d187a210741d483a70326440a711d5e71c462b52761c8b315aa557c5a64e3f9c7e2ec2760c45d079a0f4c1d382f90086052275cc18d21a93ace22e80dd18aa0c24997804925253abe579829316a136366c68ad50532273a754cbf316a235c45424e9b8b6e16ecaf94e8f91b6100c4664e8d8b962c7a35ac189267a086435a42ad843e0ab271fc547176d38f6af288b3053a2792718c4471759388e14982971165385e2a18bb49c0b113c4644dcd889e112c4684dad8b960e5c91c85eb0f121c6c4a084c5256d369e11c92109b474d5c5f147578a96150c50341d7888e075a057d33d0312086405787569b1f0074a464d8d852a0a4c4f24d6f852a2c7a6abcbc929862fca69cc0db216534de31393de9a5f0e5c6bf4d1b84fa363a683c62b057133ce1cb8940883b10741284c8d81ba35bc2dd90b898ab03746b785bb07993126314925a979706c46eb4b8784a216ec9974b798de2510255bc62724b528be08394f692bf0da418249518832043a20ec5bb07a1005620e8014921717242a0855523e90f8e20383e29203173458f47a5a2a216ec6b747a38bde1e363c986f12a751c26206923f189118f6227863c8df7037493390b88d93113ca9446878c4e0e242c8466d8a86528231ec403256d163e0db8dcc8ab3036487d452f852a0a5c44344f989f2382ca9b90a48a0b134c29344318b7216bc28282132ba50ed606c900b229e16ec13e83b5086213f6299810489f34224af18e0489eb2ba41bf8b0889e326e414e888888634cacab982e71c6d0ed611d914e86fb146c17685f50c22184c8b6430b8ab20df42ba430988ba0f4a0ffc5ab0b5a36320fcc75d2921073e92189c6834752cc5178403144105fe01c806082e3242c23789008283114c22c83b48227385c03040e9979a4142005ce6902523d02002c00b0b1e002407c80050b760942057c6c92271001610580f9015e0f3c108835901ee13f427d8009001603a4306861507ce052410281f9062e34941fb81131f8a44a400241138c2a))) (q (q (ReplayFast.packedGroup 6 0x10e425493bf07f53496692917904993c8e17782e71f793c86a7390f09a732a4c2258a8c81b7092c12980db1f79296e69c8fbd049926e652d8299052626e252dca5b052a26ea78fc88f089a2a4a78ecb5b089e22d278dc60726f53c664bf844d10c13c5622788e49e2717bc3c986f121c64f9c1534f07951a113c4474eff92f2113c4304d4d8bc2353277ec43101d652f2559c5cb0b9a2aca5efcc3d17be2a5a77cc47704412f7e50a8b651c4e2c120fdcbdf03f52e8e5d1854513e53bae22c91349dd3064486a4c5588ba037472d8c55079a0ea48784ed593f615145da4ec38bd20422501c757140615145f74ec191d611246134eb988922a42757c38d27c527c614e89f094d3112461049c993920a545344ea988c20dec2514e9f889e23aa738c29d053624ca71fc58d040a140a2c5c27d2ae5140e2c593230a0538de14b829510b138c6149829913b5389e0e1914480830104022814897e30ebc5f84e23a1aa0f2a643c403190d385ea6f84a8985b0ecc21c4bbd977a30b2702cc0d089630c26bcd0d51af1289600f8a249b9b1544a764dad8322066471b4da38aa2518a4c4cf07131135e6a38932e9a2710342018c1299b70bb4a1a4c4b961a101c5884b718bc6159c280c1ad0a01001e0038b7d08062dc25ffd449081a513a479d3bd11e52fc62f2950c97c330b4301927311cd2f7e9e981fc97b302941284bd7a1e212e42bc4bd3832228925e4c4b92b212efe14c829b10fd2b864f8829515c12ef62258c089777150c61e4aef880e103462648d9a1f623648ac487190e22bbc4e6c297053a27325d6c0210036066a5cec0ff02fe040a5c1d42517cd10fe1d28455296e029c21f4b57889625fa5a8c6391d712d3e2de860f07991a1614d88a2850f0a1c3424b4d82ba21925a5d5270f552bce16c92b6931b312c63049899312101c4c64af1a5a20932577c29b10e12bb670b8bb09517344c1e64a89a5820be4aa8415f88ce057a12fc0ef04bd2a0605c928c94ff08649064a7d88920b9246cc2e728e10c7e2278447121906e62f1820704120c7a066c0cd0371234e2258c06913b4aac5bf489b87663de2408d1771739203e11c928d04e61e141254743a73e500c15346c185363a1a35dc3ad297919be6e6866f119510f676788c887bb38145d4429185b206146464159852e5444232810b21d21eaa093c1091771048e23082208213048c1da8a7b02460284084812705222ea2093c8c915d2049c2278ba8824f16fc872955d02b2049a1c1c5ff08a6354a093c297240a25140858bac821329ec2e681230142049c2b585f10f121e1c90286d111922ba411a8953052e438c7428259128a016c0848383087a0f74337cdcd089a2efa1eec16f06f205542e685bf1c4e0ab42a181c723b61aec25791bf12820f74073443da40a0a5c02d8bc11d0e14ac5f743838be21e24902829700b625140858107046a1e1c36885cd04b206744a990e306f23a140aa84610b7e120c1c1866f08a645ec21e843b0d960e542d685b71282439c25784b117e919be14b85cd0b7e075c5de8e27055a36b42a181c708ea1d0c3604383852e2f045ec8e8702b317fc229853f1aa5048e05081271c46048c53d866f07062ba45a3880f260a05740ac846111363b520acd30502ba0564083810b264e2f5a407c8d10d7f4c1424687d28707388c2f88d7907061e243c38793240a1e5437889451ff6042c5a6952317ad19be22c8627260e129227ec4610c4e088622c84a482470284711812314f608849c1930509fa05745d744fda7e2232a110ce2315d223245d4840317560564083810b1f8a2eb20acca851289048e0508e2314f617340ac85eb0f121e1c3c992050e361b443788d7921c60de41c18235128a016c742825d04b201940a8809f02de0884337936309fa0a9ca91811f02464c2c8c68bbe8cdf17342f587890b7e22cca8d8b491c4e49746d694c5077b47ec99b43839c462b5444e936515e1056653d85cd1c4617c46bc90e30f121e1c1bc92050da22ba411a894500b63a1412e825902a205bc110838326c613f40ac81230cde389c92e86bf29890e0e08385bf11662d24085844f169a36b47e28b4a844317c43c986f11af2438c1bc87891782234c5a88e8726c60a9c29581d502b2250a050c1270142034413e900b1a56088408242ad852a4972050c2ad14f6173408e8ae907060ef4050880f27062d3c4a985eb25561184232878916962d349028457252e45ea407c11d101e2efc95584fd17761f4c230848d08ca459c5de810708ae45ea407c11d09fa0a462068bae814308d42e686050c0e3a7c1498811101e4e0c5a789530bd63a14955846108ca11b43c4878716962d34902871b0da2115c8bd80a104b2041c148816f01ce19fc86c82dd25750ef65e08eaf16a2368c27e438395d2049c1508a7b0706116c3138d8d247a17fca3b438388b6189c0688143020e251437187b329c2458a093c12707062fcc5ff8a8b15f217042a383bd11b60a5c1fa855917c11e5687091fd22b6118424889448e1b119495e44c5a81e459c2308491820e4c9a20fc11f12890e0e09383b507050fd60858449248d0e0e53d83bd07ea049c15083830922131446c8b57083e35c2262c0d90a8e43ec26287d326aa1214ae68ffa898b116499783d30b760b642e68b83243d1246150812711a63aa420fc0d90a4e) (ReplayFast.packedGroup 6 0x22fc33688b6a1cf17b43c4874f0b7e03645b192d71cb3396440848b3916622e445b8257118143969e6874aa1b3217c46294931181035e3b5953501ae03246b9481189621d3c8e2928f072a49d2066c0cd1022433e068845b028635dc7bc954502913de6068845b21b20522408c5cd219e0edc40891230bd61e243a790e49023173486780cd08b636842f687870f1220445b18f7915ad43965b191b3168d35e63578d79031a2e1a86cc0fd1026565a353c45b01a636940a183091aee0bcc35348118b9a16fc408840316b920465ae90e10cda20445cf50cf8b9a17b43c4874f16b6034c18482d9251e2d8a409c19512ba435c2dc86d784764a1c39d44698aa235cc4e0946316ee258c287949316e903365b080cd000e17342f58787234e2d72185d18d16b903362e680cd21a21b5c93140cd861611a4069845d1cb617342f480cd2472507c83c90f10591033685980cd21551b5ea1a82d90e9e4a3c36b430b98aa1734069830905b2505436b830b17291b5e66d8b62861717a42348013061511a68678b62861717342f587910e921e3c32386070c0a04745a3881516ba204c5b4830b06fe1b5c2bd849b08d24652867c5cd052343ac148921ca18708cc79b50bf832a0bb474450bba9262e024d9c5ff08a64c6a4d6c9ad0a8e26ca7a5cfbd049522b6ae588729097212c6ac87ca8df7143c7a542eb8df60bac4564f3d85262c2250ec1a114392c4e1758fbc93df12d40d084e9860213a24e9c5190025033622e80130a323cf44e082ed262a065c06642c1a80a2c4c1498900806b3bfc0c488770d82282a00ac5cd282a17bc3c485bf0962471416087870a8600541dc90a7120100562f787890ec2356c2e6941521d600d4258854313de240400a8b570312274a85cc9610312279a485d3cf121527de2a2854113ed35162a08d44a16715144f350b1963e56f42a289f6a15715045b44ae195c22c7a853c29305322742851c9e721330a5456b4f79846a0ee25f0d345168d07162e68ec91ef22f8200ac5ef0f0e1b443c492050b9a16fc11a94f7228a07144a0825d0146005212bc3970b9a095a84bc5ef0f121c6c2e695bd256e306a84ac55109b216e4844508f8a8a26fa846d2031f560a4c4ea508b85360a6443c43e5a0ce3f6a12bc4b51d3a0c04274825707c94226a3791cca10b25744e04eb99d72223a444c29b05262222437c29b053221ba5bec9eb11722df4841c5452b75277e72b89de9eb33d644704e89a512357c39d85b90c7134060428d00979312dc5e441b9840a06e21c3c2932491025e04b838680db02140364c8d8a823a2233cc0950cf10b261648c8ca0fb143ca294f3d8a323cf26a6c50f1a9907fe28d81fea0f3007ca7344ff8b7e13fa700c5e11c0141be02691ae9f730d9caf845a38bba168a152c60705493e1e0478fb89c5b112c7164d0180623402510c1532ad1031601980c491e7053c883418b829e062a250c627094119e61b486788c7718ec7c348ada6fe036a31dd0a70c761044510475591e6103420388ee821317a426187550211074e456829703a522b6450829510f1220e441829d052a22b256cc29710dd220e4ef829711051a16999868515b51d5630393450b3a1d524f7c9bb13d20a5456c49bb85320a4c4e9488b91160a744dd48bd93de22f2833c9eb053a22e2336c4b10cd92b6e9998ada8cdb0e5ca97866c95c7419c4fa829515c5419e14c829313bd418e4f4829d116d411614c829b10ed230e82289f5053a230a822c2990536220a81dd01b15ae0a5c45a5031962e0a4c5bb502d8bd61e243038605282a4a2c7fb829316b53a6e2d68e9aa0370a6c149889e9fdb17842dc8fed1f79405ea14928f284630aa809c35f087d40269fc8faa9ffb18e49ed4fd99fb23a7a7fdd2391202433a7fccd7923153fde16f8afa877316fc258921d07721902555cb77155631e45148e27162d3fb618a850891f3319422688f89fc73744a5e4ef5a6d23bd27f0c445089a24327efcfdf089e111c4494fdf954211244484fdd8f5645da7edcb6d1d0e22e27ecd2f71e9d3aae7558b6c9deb2d9c77a8a169f9b23a42248c249c6f50bc6174d7985de0b9c6bc43cb88860f2c1e983a728e124c671b885d053a24c247dc8fb05362dda5bfd4e522ed276e5bf88a9053a276a5bfc295052e21fa5b9cb7f231a2dca7e2c9e1115e0a5444249e1852e0a744f04ee996c60a6c4724b5796ae25e2646c0dd191a42e40cc8ee89ef3157c8714f6590aa356c4284f63873a11bc9304e1b8332386a75dcebb08613c5653488e4895718ac2554aa39ec63c545514f63881a101c54f4f61a9aa10346184f5d958a10345554f0f9c8a3c3c7adc44918053d567aa88609eb311144714f55889225f27a9d5df11cd3d3e474844f18153c3e3038f0e9d3f3a7c60643f5852e0fd2481cb810536240a7a5c313096e4f046a64f49820a02940814f3d85da512a79ad0d51e693cde06c82509e6b0f3494094709e6710342038c4e9e2b100c5584e31938206544f88c87818e0942570ce3115c1318e78a8c0695df2bbc6438c62931b4f844c64ab38b922aca797c545187927c62dc823b047a277694390cc91a7234c61548ab977e27c445f48819156220414b89dc91570a7414a88aa90b339c442f829910b13cb64f98881053223024f9c29b053a27ca553cac3081a2a9a794c3ab22f6)) (q (ReplayFast.packedGroup 6 0x230443888b3163d23069ea85cd0bda1e4c37887870e461e3c3ae87890e3648140ca85512b4e2304ade8afd15f62c24718945115d2095c58248c1832a46dc34283a99abe4ada152c1310256173400385ed0f261bc415283a9116622e64808b57117217a40098519054241ea459c5cd0bda1e242df8545289e28344e883970a5b4514296894087530a9400386050c0e423414c82930b9a17b43c390e11a622762152c0d1026204ac2e680070bda1e4c3788789240a17a40ca88130aa2435cad385b909ba0b6400982a50752180c5ab8e05267213d458043a98b9a2c7c84b94d4854b17b43c4871b0c0a181c1d484f5054a2bdc590912d20610ea658892b7163504c609580070b9a0ea49ec801527aa0f8a00ad3d9026203442e685ed0f1216fc25890eb030a09441198015238a0e5c4dd890116ae1606a5c8a0a875304ac00385cd07524f542c08ee912022c0c9e488b3278916062a1903b163d0ea609585cd000e17b43c492050b7e03442c083a9160653dc8a281070286110c48082c10a5a33cc60a43a981a217342f687930de21e243b0854321d62c7c804818516ae09441d488b9996638122c0c00705262c0c003812b0b9a0a4c30385ed0f0e1e242df8afb0cda2bf21d4c5bb08ae153c2c081c11aaa0d4497d412b800e04ac2e680d908b20f4c16c921d265e0ea41d386a121e22e1a350c0d9265e16ec2d985ad08b20f4c2ac841d1e2a1a846bc8ffc8d434f645df8b1e883b116406c8eb30292050c6bc81c5ab2e5342095c0070b9a04ac62a889d01b21b5c0e28b1f0a8a512443b88b313a107162e685ed0256315444e80d90dae1e4c37884431b4a071477a86a083d7396c20e82f303d5071600381c52826142c8718f130aa64c8c757489d81b22272459c15d29e11c1e64e8449122d04ae09580d9207617342f6878721c20a44a068b1f279234c460a42918b9a150ca0a90eb12020b640c28443083904ae2e68007052204c400385cd052230542e685ed0f12481409594f7020e1c1a095c45d01b217342f6878721c20f4416c921d1a622cc2066c0d90bda1e243a78559286a45443d282d905ce01241d4921d202e008c09580cc915b2bac2048b0c90bf17a447784091d1d1c9e7ec8900879f1b241768da5079e18549ba46c98d9210442048c128d932eac2038bae89d317342f6878f0eba30245d48c010d9212d427446c9981206844bc42a5854a47ca31ec63d190a10445e7463d881234c45f144699856101c60a41319606389c50940cda7b22b82003c5cd019a001c39388b313d617b43c4813113ee11a431e89cd1d0d18f65bb89e92b96258a234c8c5115a217a1f2c447117504c609891230b9a17b40ca8551116a0f9425b84dd05b22d6c22786c9170a1a14ade43e58f1e1d7431e8964826317342f6878f0eba1e2438d88b908d227dc1f288c10a1e3c7403d8b1f20c6100c8c681311cf123064fb88c11d0e1db4738949313e511a60ca85512b662304227846912cb2e1485d896493df0654952824b05d20bc47de48b9917222dc462885f21b2100c287959d10e608c410d901893d7116406c932f1cb60ea470e90f103d523065bb8b752926258a459cb73000e1c9c5be854d0c4e033445994130a16159c71f48b38b9a448c2f5878f0eba1e2446088b313de27ac2a283e493df17342f587870e461e3c3ae89ef089e2db491c8e3d04ae3cb25b6c5451746095c4f248b38b9a448c2f587890e3626cc459863d16da2e0422783c31d3a02e411990d68c7b06543c7875d0f121c6c2e689ef089e18f46afd18d05b202e4724873a96fb153431383890a3244525b9c7270a9a001c56dc0d9265e16cc74148c190be2874460472796c61734258854321da06142f687890e4e03342df8b7304a208cc8e28b7d15b52dce2e685430bda1e2439380cd16e62b6e56d8fda96e7173439380b9019a17b43c4871b1e3a46345b94b7d872e2dce2a18f1d117b46dc58f48b3a99a3aaa393c00701b211641e985cd05b248745b1412b831a3882003c00721a203342e685bf0bd61e243c787870f221d74391812b16e6546c4598b7d0e4e2c7c2a289f710e627a44f286c904ae0b64a098ba28e4f418c45e87271c7922ce06685cd000e43442f5812b16e6546c3c7875d11661a146af95bd1709357e0ca9451170228744b24af385b2357a459c12b019a17340038b732a3622cc5798e89a1562c7a579c1952a3643442f587890e363a2486b85b9236e2bcc39d4e89aa3643442f587890e3602e48c691b6916704ac2a88195019a173400390d10bd61e245b9951b0f0e1c8c3c7875d0e36514445989ef0d92463416c80b909ba39262dc90d693df2d245ba89ef12c52dce06c940b16e622747fd4b738dae42ca44ec8710daf39240ca8e8921ae396c1798fbc800f04ac06685cd0b7e17b43c4878f0eba22740038b730dae2e145be81950aa22594ad990ba8daf546c2e685ed0f1e1d743c4871b08d242c438d951b10e211a60ca846921ae16e411e86d688d302e406a80c7231a11a25b9d51b0b9a38c485983e2913b04ac06685cd0ab242fc06b941b13ee0f8e4388b1e825703342e685bf0bda1e24873951b02561d2c2a1889d173104ae5ae85cd21ce001ca8d91010bda1e2438d9107172a2dcc095846707c5441ea8d80070b9a17b43c487870b7e19b48db51018bda1e1c3c485bf1172) (q (ReplayFast.packedGroup 6 0x1c8a98015214e22e406680a1000e454c00a85ef0f0e1b441ea85452892513ca1689d1126e08d489780a317be334c38440a38bde1e249028545289e2744a7b94f10a5a3a141cc8a3e814303342f787930de21e2490280a1014615440ca95a7113e1e8c58040a3814203342f787930de2173405181c527aa48e4148d3c92a764f120e2c5ef0f261bc406c829111ca54ec61540a3a076028600380cd0bde1e4c37887890e3648142f4915301a202842a881950262435cad385b90e760b6457d931315fd0286066800722a6028409585ef0f261bc43c4920507aa17340e28c2b105a2c0c716823529ee53c44a9852d054e11ac74280a3261507162a1941521d638b416c90cb00970614025412ba80a301478d89008143001c06685cd01420a4c58140cd8b9a0334859812b281621c491c412b819a42cc00385cd22a607140958b5a838b428c066c0cd032a0714a0585cd079e48e44b090ab28a22d949218ad6879f40ec0e2c007019a17342f49153032a034412885b90bd61cec3c482d902621c6c5ad931316bd04c60ca80d104a216d4409855108ae185c009862c825738b45b040cd819a2d8c2e690b921d503362e6812b2816033481d812b96c6001c8a985cd282a43ac16c818500962f845ad404b81a2521c02585bb0b5e16e40958e20814317ac3c4874f0c0a454c06885e90962131c96b82d9030a521c2dd85af0b7240b4050812b1c42012e039805f009504ae18783f3085a0b5a066c5bf0bd643943c440358a864d7a003c035000e03340958131038a0f3c2348545289e100c5064469800e00d40668131038a04ac1e783e30bd21c9c4808627088619b21f1c29b0532422c201887a879f036487d95d907c60f3c2a28ed5081228321f1c29b05325794204887a879f240421e84090797237c2248c108263033401a85cd000e17b43c492050262068c97982a59a26312a098c12b019a00d42e680d918aa22741e786c903220bb43b583cb285a2c7a095c0cd006a173400385ed0f124f640958131038a0a941f18c630b023bfa152c6c11021071622d80d11a6607140a1413181b21a8422c941682574f64095898d034652e44c4412b8b9a17b43c485bf01b211a42588e5921d9033601a85cd000e17b43c480cd026213a4201812b0d82150460d412b806a13a42078403019a17342f6878f0eba04ac1528131021215440ca85e9120e3a3c43285412b66524c481872689d3001c01a80cd0b9a17b43c7875d02560a9409881090aa20654a6a8727053623ec42f88632b66524c47b42a581a23af469988131aee5512098c109032a38c4a2884e90806103c5d5412b821215440ca85e9179a38c4ad990db1312524c577410981b21b5a066c0350b9a001c0958ee7019a0424098872705360a94408c40311bd0a962e685ed0f0e4384a3088fa826303645c386a1030a4882084c0cd025600d42e680070bda1e1c8708789240a034420e8ebd020e53dc084840328c22c82084d461162d033601a85cd0212110c066813108d1033601a81090c0e04ac2e680070bda1e4c37880d1019a487416c8309131232cc86d412b806a001c2f4854f025626cc12b8adb054a1c8e3018f0e854b17342f68789054a100c46f86c10c7b150c60a42a58b9a501445e425793660344aee8ee482571734084844302565034098d3d5243a0364a58412b806a042468986030b9a001c2f687930de21e2490280d1019a12c490e90ed05b2061418495a71895042601a85cd000e17b43c4810908d2150c25890ed163e061414d87550b7e03648618810821300d42e6800701a203342a1921d163e0b6414983092a0103362e685ed0f0e438431e80cd131900d60038109054a095c01a812b089e17342f687930de204c49b4944110d504c69b4888482570a9401a812b26d22aaa01ac257006a0424098812b0c4e110c30185e90cdb3c3c2ff925a84af0a94084800704ae50b43364257806a0a9408481310256001c5be85cd0bda1e1c391878f0eba1e2438d83e30cda151476a8a0d225a095c16c9413142919b62e69045163d0f8ea27908b163d00d6084812b07c6180c15285cd000e17b43c48c63006a43aa1f1c2a5021217349ec83e2854b04240958007054a19b47ec85cd0bda1e2490285510f261bc40ca95a70e361e2c45985bf07522c846a288a291671734a6a88bc8cdb001c1528195026204ac718866d28a217342f68789240a15443c986f1032a569c38d84e907522bf2152c131054a19b4084812b1fb119b62218627247a0a846cb42a5821204c409585cd000e17b43c48787054a3b9c58f829b116619b49b489248cdb16fc33688de916717347738b1f021204ac8db42a58b9a17b43c4920513660a947748901278a2304610878d821653da084c13101a2116c0a18d771a6604247bc95448213001c2e685ed0f12481409880d108b6050c08394f702561e1c2f48109160650548758ff7030a049ca4395dd04660ee43c64109800e17342f68789240a04c4068845b0286041ca7b88c1025622cc0848b1e9183150c58141098bda1e1c870810922ee3cf2084d5dd02122c0a459c5cd0bda1e2490280d108b6050c08394f70bd20b04a0a8ff7024e57743c6d369162d1a163c685ec875306541d4452d8b9a16fc29642a58b9a17b43c387890b7e150c48091b70cda1a12098c12b000e173409882a527aa) (ReplayFast.packedGroup 6 0x4c4050800703aa11a40848559211e3ae49aa41d98a822a6a0ead1530d4d04c600380a103aa04c47838007152a0344050800703aa04c453784430286041c25886030b8e17b487687890f0e0614902825104660ee490a8a608263156475c8eeb08390286003840f0142110c69c8f1f07d6034c14840a1800e10b41f28007081e10b425a85e91f5617c429f8541211e1e2454d8a8d032a1c6c0ec8251014216e49cd8a910e7604c46a044b5885a103c00385e9096a2a8c541850707a215440ca8e310df63d74553890b1919141e4dc80d1102512d62f88007096a0f3a274ca710536224225ac7890e3610b420780070bd226e42a88195096a0a4c53080a10262299225ac00714dd10b6216840f000e042424dd08f26a910b62078007085a11a608483d0885b001c06986d71371103e00381d51a723c7c06990fb07d750f454943e5951a103454943d190de222a1e7c88914dd07561e7800703aa4d521e7c00714de0a4c52f41d58a862a52003c1d5000e17345b385ed0f1248141e78f4f0ab23f321e7c44301a22c1c1e2ca2f02850b2647c844b089e246a148c2c91cb63c820eac291000e2b8c1e285cd0bda1e4c3788789240a24044ef90d3054e075450b43c58522001c57185cd13ea391c58f42af9816112c6174291800e173414885ed0f121e4c90286f1055e15440ca95a7160d0e9e20780a0855f001c15782910b9a17b43c4920511d20e9c77383cf185e26cc1e28c24879f173434243a78522001c15783a711d20a6c7a79354874f042447483a70b9a17b43c986f12a7630ba1e2c78d160d0ea62018d8b07510ef63a7871b098e16841e243a788b203641e8932f1af22e1c1d3819305f10abe00382910b9a17b43c480d1240a0abc75e810729ee2c1a157c2af22a60f5400382910b9a17b43c487870da248140e68c2f18161034583823529ee434ca968e85077a071a160c40307510abe2e685ed0f0e43840038c2f1a623062148c00716cd095e0ae8d7083f30d646e241d9817203540638af3078d0286927931301720b647194035889e0f9200ac6810a56016a003c007002a028401a81c504ae50b42e68b1f000e005401a8871038b116c0688d330286565c07e9175268e3472050c015000e3bac01a85cd038a033405085ed0f261bc40ec887103f239144bc9441141507e62a685cd0bda1e4c378878721c2189c4808545273e0a9c2a9855f042e2854285858c83b317342f687930de21e24361874f27b241144808f151c8a4b5c1538a0b03b24a144bc40a1800e005401a81c503f23bac78e80a083f30054003803510e20716313845b01a2577425284771dc900d600380150b9a17a401a85ed0f121e4c90286f1038a15440ca812b2b4e07e412b82911202150458442918b9a17b43c492050aa21e4c37881952b4e1e1c870829b28c222ba0fcc5cd006a17b43c49205038a15443c986f1032a569c3c390e128a235949cf41c58b9a17b43c390e1000e00540e28ee703f2095c480946115c9095e7758fd883f3071400a803501a23af42e685ed0f12481408394f70f0e4384a308b08838b173401a85ed0f261bc43c390e10f121ccc38d80150a9e189c4d98257038a391480d89010a864f14610956b273e1d0c29483891a922bb408f840f249d0716003801504ae26cc313854f1dd650148db89010886185c051c2a128ed012eaee8012806b00d400380150b9a17a4051804b02563c74744804b032a51444b08b6527d212d42af81f90f1d04ae0ca855112ba034412b9095290e34cc40985251dca16ec2da80730a0e3f8c23b939c8097028c01a81c51e3a0054003803501464f342e6812b009507169e68900809717b49e6804a8257116c31384a508ee1aac48040cd88a611dc79440a3a076005412b860524aa012e5b4878721c21e3c323855728ae3aa42ba4035802a3bac0034015800e005401a804b10e2028c5ff93d51201028e05184112892240422191348147036489a844312024f646d88ed4814342cc480404b806a005400385cd22a6012c2f68789240a028c0508a10814717342f68789240a103450580a1a5e65402025c015000e454c0514035802a001c01a80a1009603349ea89010a8615047b0812b18563014718840f175d04ae208840d175238c4a0240cd8b9a17b43c986f1021244d422182911201012e0508035000e00542e6940b014603640848daf05b2012c5cc8b1e8097446402540a1806a005400385cd01420a6c06688e3081a46da050c0a10b9a46dc066c0d91b5e0b64084921d1dd1012e2088b1f21562d8c5a389c101921daa01ac007002a17348a980d1019a17b43c48793240a1bc402580350aa2065440995a7055d00d62e685ed0f261bc43c386d10f121d3c09593c912022d5c0e28035185507166308b1125ae4f2ca96412b881a04aa025c0cd01a2001c8a980150526012c40982ae809703341498b01019a0a4c0039153002a0abc00a840d019a181c2e6800722a60b042f687890e9e487402592d6819b0054003915301a217a49c1881307d612c42a180070b9a4874876804b85b2012a051cb5b014310345b04015800e173406685ef0f261bc4050801510e2028c9ea92390a8a5124a9d8876814717bc3c887490b9a036489a8daf0c2a184c22181c524721514a24942d10ee057463492170936134c9ee4015814203342f787930de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6647f68215056113ce1c5852705ea13ca0b9c4c7076a05cc13e80d50d92149499d94ef071614b44b9471f87161392364c52504fa092c2dd85af2aaa53bc360945924dd1b061c582f5024e474c364909082e70ed4263838b04fa03a406380d50e3e091c99294bd0d7643d40b9852729de14b4360471f81aa092c11d9573049616e407485e1062a0ac410a8f8082ef1b240bb44c7845a131a38cc5751ba1131e3148d628447088c26381b51bc20cbc6ee422384461c64199833520051c666eb832f1ba5088e1118dd88e13435c0ca85b92b351b6647288e910ee23b4a5c888e8d9b41cc198905e8d570b1488f452d8ede336435545078a5a543a193c6cd0a0e0c9c19890648d9b41746f5832b20b51aee6b086bb00450f96291838b07c91aae35586cd06660cbc70546cd9bf60cd484841eb98d207aa364c97f06fe2612360cec312ed03a607480d104fa5584126823d01e203fa353c6a705ea335c06e87a51db60f32355d093217a0cc470746a788ba0bd2074c3b501d11a861ae808327a6467a342c29d26a9141e6f683231bdd13a61c58506895713a4255466fa0b2163e5fb8bfa89e7141c093446988f611a21f5d2ef07d5131e2638dcb06663eba263c335065e371a255d03d25d6378a234c00f209d0f9627c8126877b09fcae4927685930b249598dc3036a3dda164cf930b1e3daa113cdc31f0a0cac7c14223a00a4042074c27d01d218a415c822d01d104b60968dcb06523722096c32d066a3eca086c27d1a55015e04781b5044e1b3402b40e984fa03a42f7853301d32234074810d085a19b2086c12d044609f42938525021a4dca131cbc50c922ff2086c0e9085a043411c91bd072a220cab080b905920f941318c7b144e13ca131c3c31afe1c842a48a570f224bb451a412d81d20a8c2f4812c8447098c111827d0cde03a40ca8527020a02e42348d07042e3d3c17a84ab29b20ef463d44ab8ad243142558bfa88d315a429382c9085a431451885c70bd61e2438d8bfb09560b641e384c718f1088e3378195031a11a4270827d01d2149c082824704460a8c2f18e351b4e477434294d902591a167078f5f215242d469490928cdf09f445391131cd6065429045d9852e3d8a2c0c27d0a0d13ce4418faa89570c74a87440f8a6617ba074c0e904fa17bc29980e981d2098e13e85d881d3103c131827d075209f4074426384fa4dcc1d484ab081e17a4292827d020a091c5e6810d09e6040c26785e30b02098c96e45818a4a09f410285808cdb09f482844ab84fa0ea43364141828212aa336c27d081e562c074c5e901d117be0bf82528bb334349b944f389e648422c0c2390bc615ee103826885f75564163819105f5059604681648aeb011c02482528a5b4a4496f4529a18e3f9429890b68a0f412c6f38331206913a62748de10652377a274c32d25d113966f3904b065641021f5c3eb2065126e3728718881f2234207441d838628aa207c27d081e2f3420e8bd517d6119c23f904e883b31145e6839321924122207c27d2296229c73585c5030a15a4299840f197e414c6c48de917d2150420e866f17ca2344ab18fdd17c61d2c0ca829d14011076199832d206e0c6c821440f84fa1894453914b0b5e093405c8e6b0ad2444c2078541083a19bc96d90531b1214840ca83a10572085c2bb877321061d2c4668899119510761bf841d08161014626855507164132207c27d114e14cc7359113081e2f1c5fb910520a5103e13e849b081e134c290449b88161014628412d96ce04b424d44c798ca313c4c88c7318da119c978412d825a310c1da914d111a131c6618c9707fe31e2263c8a7030a51ac28d827d2952131c65e9563196d131e13e83b5114e0614a35851b295245342638c6d07fe323a263c4c707fe558c64944c7aac631ca096c12d188512d62ec86d8825b09f4a3594a90a3604b41d4cd07040e346a096c27d0c4a17e42d7824d017243742eb8185229a0ed409683a907c904b6164933b1f3e12d405c818507ca04b41e183971926558c647412d85721c7c3598721030a360c10b91f71e7e4dcc7338055025a06fc4d68798896b2aa44c881a118e5126e5b3849b18850ef65fe840119324d4c6628cd5199a4b9c16f84e5077a33443b987ab1c0215ec568837b2996456a24dd14d04f2229c2998468885b10b45e88bc507fe2f9a234c27d26e510b6216936708023222216d34d18c910761c59048881f40cc91291c3063a0fae6f1832720790f9666183d1992e1c7463c43cf8b861df43a982df098e168488643a99246558c49443a79eb6237218fc4591b410b0643b8449141d0a4657f8449113d07665af844911690756433844710c5071645b844916dd04c618f8c57089223d2095c44911c5028643484491335012e301853527fa0d4456740078096001c54c404b8096001c050829103aa04c42f4812b1e0d012e003804b03b207142e383ce838b028414881310bd204ae09581c4809702840ea8131000e17a40258f070bd20284098804b000e0b041e8849a8583001c05081310a9a075471889b30b8e06542f687890e362a3454883a714f50a4614881d5000e3c1c003813103aa0a4416083d1211e2a349328a8e85830b040ec83e5151e172c1d443e5953e13a474642c1832a51445598a8d0bda1e2438d82c1151d0f3e1e78b1e852304c486780a083ab) (ReplayFast.packedGroup 6 0x44bcad591f104b219bc2a9819d2c05089631981772bea13fca6491f108c20a84112843f27ee18cc0bb84ff2bea1824371823305ea07142f3901f0942249c1228e9711de0a2c08f8f44883b0ed417983a9015e08cc2dd841d0ab2240a20ed5f5299205dc06c932f083a17045668b39174223dc3ad84c4883b18248f8895d0dc6118459f849105150bcea6483a902ee02bc17986330d8a03a4805888d11f627c405c8a570eea28c427c8555083a3f743ac46c587520bcca1b86330d8a05dc30486e30f4512864cc899312ee100448342f3815e16e42dd82f3226213721d4c4a1000e0ea442f85c70db10ea613e83a927a9217e057823d047616e400380e904fa4a1c26e87278c220ad238fd48f1ef512861da8006815f321c05782511e6e217c6a3887b2bea18cc0bb8225299257d427f82a10c6605dc304871f23e21b8c2a98461087e1c9c289838909411c9e17a81c5203e03d4afa94c909fe47c417a8127038a3b1c82f800d07b221bc3938f11193121ee150863302ee5144118889514ae35b430486e321e621ea42fcd47000d1b669ec8b1f0db224c22f3c2f5038a3dfa21fc43f16d5089627f82a10462217c4b088951ee643cc0c489f8815f08946a38891000e02ba21fc6332bea21c427f88cc844b351c2f388bd04a210fc15080071382089406a89b8887f17fc21f48cd930e233410c8940938308c42b4889514623ffa45ecd47000e22f24b7c519289522f645e8986912b22547504933926615144b749bb8a0e15f45a149b99ae639fa4dbc54d0a321ffa057ca1b187e310c4c38b6b015e2c2a0e3d1e9038d249e4438189124d26b67b48dc9036237524c8c29b27a1250627f90f316d5225644a8ba7112a25024b0c949132626dc4b0897083bf0a640ef8989a95e51024b2c0c701aa008a0f0c21b03c1165e76b92d68a6f112c505441d8ec21d2c2e1859718f6107429b42b9a8fa034413e900b047a0ae467c92fc92c70a4c8b349618b8648022e6c5cd1f5525762e48ae711624f4459945cd8b9a2c7a278c4f1052a2b624a0c21b13f124a60d08b289237151c5b149178a9e08ac485c20d03f5241e4cc931f132523de65d8927159a32ac1da810b11ee2e82481c8ed089230a2480c50f2b3923ee70d850f1d751b6636c829d052e27422bac1890ae9137e117854f01d2065428c8dcd1a82137a45eca9d161623b461f8b6b117a30a247cc1af2676568247bc15d22cd1dd63ba899890274eec6324759993233141ff8c7a8aab295c2aa8c991a5e31ea2aaca571026286c2aa875918ed23be4f1818916711e5e0c888c08eeb231469789928eb732ec493815d174107560ea8449089e262a2aac21b0aaa15dc3b987750ec21d6c3cb949314d5238e4df924313a122de45b8984919b21c444389f927a2292a462c989135626641ff8992918335cc4ee48bd82160e1a45cc39106951c1e7f08706916f152449b486b90d605222e4c5c9118e0a5c57348b391fa2424690891e826b112409a48afa9461c5a3acc5490b861dfc3ac8d2f192a2c8c3cb8c98838b07146ab486f959a333459c92f3149d10fe809929b087d1c9e5568c7b14564bcc58c45c985360a4c45840ab804602ac05283f6874f0e9c2e48f52874f48e472283a681bf152c43b40cf819e037c01182cb10dd0f8e2f4872707c6100c833459b8b3615d243cc879089e112450f45cd8b921734553486b808621aa43cc879088e21f2453c217284d22762a58a1091334f1c6214891800e30ea3bdc54b13cd1b36366877b13f1223e5fe855f17f1222e2e095ae8ef71b343bd48899ea6156c74f485f90be293a43dc007174a29e44fc828915cd217e66792011741204642f881090df037c71142f385e62c4a3d1c7a3161521ae03c814890bf0a5414c8ae6902731f46978c9a9023278c14989f88f472dac54e8a1b25e6310a20ecc7b083a2c623c6d385270d1dae2ff92a88d831b043b58cce8efb429c85143e387c60a643bdc29b110d1dbe603854b14151dae2a38c44838b1dac3b78c70806b00d40e2476f85be30ea3b5c2df181d1d4e8648bb88e870f3430985f88e4f422c831471fa99248da366c29d0532231a364c54723dd1b062a38c3a8d7743547fc466f9982119c64a45ef889a307a2c0c6cd1be115d62e093b68a5f30c42068c0c83a307447c6452d8a5a15242a38a128a5b30e42a58a1889f3296466a8b45198e2b4c92c8c7c81d309f407444f38a9a1372074c0e90a6617bc07444e981b606340c98a5a898f174c8f643e585be3012074c27d075209f413780e885f70a1c04141778a5e48b4458417389a6148a074c17329fe03a20b9c0e9229a05cc263827d076a13cc292820502ee094c12681e9047a0bec8a08719041214b429284e885f707a4102852507ca066427c82fb04121b24296c97326622fd493d8a8689f314941c584f9041219ba0bbc17309e6131c29283b5071609f40bb8045041214b433743e585ea0f920bbc525071609f412581770b721b0426d89730aea374427244f384fa041407484f3096e1604022824703221aea2c0c0e904fa092c06a8581062a3ef22c0c17301d217842798205096e082428444f3876a131c293812705ea131c1c5858082ef0814af44173898e0e2c13e817304a613cc292933b29de05dc4b946c98a4a1c7a279c27d0ef603a413e8173049a094c26383b509e6)) (q (ReplayFast.packedGroup 6 0x2f7245ec55f0a8622f24fac7530a4127ce0c280ae93d7174c5bf825893d34b5c4efc1851c25277610f87778aae1ddca3049a38b76455a113c2271b820cd41948dbe915f290c10c89a290d7119c95640b38b7a445c059955880bb023402e47258a3215342998d2309b917be5cf892502ba32e21f0d34906050c2622e886b06110c0e09f800683fb151c45740e58a9e08bc0fe93d328bd02d61cb85cf0896119c1ff93f50bde461c3d587ad0f621c6c39287491a420f8424b803301ca0c0c05a49d98542020a0fbcd0903ee127a4e6d10b01c52706277831c936b0d9c3c143dfa2a635021bad1b1233a0f7c1ba95eb260126c66c7911683e707cc11841df8432077a4d6c5c10b86263a39dd0d7032a16e439d4961809a014c6ef495d9f320dd47d0494381b257624a0d161008a06442f28578925b264c4d88949254e26d2495c1951a1903be17882e901de4a1a493c16f128523ae2a8920a8bcb12e42f2466f88ca23aa2f2c5e51a7e19bc01140ef81de554a483c5510976063c26e48ff9aba1804203856d226d19b62f2866c83cf1b0c0f348d98a92156c46c48f78a363892477c54911b348eca3c48cd88ce1254495938a9137156c89d48318ad228c480e4813a8b207f2211c35108451db68f3818d1cfd1d4e2ef86210bf109ae11c826a8d674b646d946858a8e473a336c2412a150d8e94d83628bab17042a385d4879f151c1e745ef96964fd22eac5d50ab6119c67f45378a6e2842294c753188906ae60e8301187d04ae7ac812b0bdd03b607684511da206ac6fb43838bfe226a0fac47b0a5107c622d8d07070607d46a981f119ee0512325c213040a1642315c20d041609a211fc5ff047d15d6ab18bbc8a5f18a415c413f827e18a415c81ba827f06ec09f84e78c560ae21c1c45b0c5617fc1c18cdd03e6564c950413f876a02bc0c2813f0a5e171c87684b11816103461744bf9e66204a09fc1bb097e02bc0c285f10f121d3c96b84e7153203a413e947d09d22c1c2dd85af061e04fa273c1bb01a209f415c8613028635dc07f44bf898606ec05780d104fa0ae468c86130081095e59d829514a109162a585748467042c25f41bd8de636a2050c0a1089a50720ddc007110206140dd8605119a17042e391ad21da1e24258864a837722040c288cd037619b42cd41bb854608cc0e684c31102061446686030a86151c4c18ee70b8e20cc4188c2f153223a446c85ed17761e3c3c881a1095e1acc3ae874909ce06ec0de85530ac6023c99091bb06f611b40ab8498846722040c288cd0466091443882570b363c7ca0591ad1e361e4c5bc8a1084af21c4466854b113a0bcc3bd825710ed19b6440818526b638da122c3b51102130c34288cd030a19b49ea859b048a0a5414b88768cdb03a444e852d0ede144c206866c8d0b0ed44668233235a1db43c4423390c23c6449b82330d0923ae23388fe91b308bc2a780e90a2654ac9e9820f03f9233644680068eeb085c3ba48bda36a489c3a648a78182096a30dc53f0c0a1e1c3c990e10de2186c45382a69167057498248ad88c24fda44fccfd241508fe1d2823f11b122462df892c9103384c057800690f703646d7452f8a8e14ba437ca0b089e21da42fc4c311311e8e00f8bf08eb3189c3ac412b888a04aa1bec195212907fe0ff837c860f16ec183479585264b1a1cfc2bf1f710036190800c840317449d141f58c2a07d40a28149014e046a057c67d015d04fe4a9924508c20e7a057c0cd027e3b9c8d68789015e16fc1da827d201622341009459042e1e54a3a864a8f2b4f542df8794840333f4100479591d65574584477584fa341a09fc0af0cfa04fc67e900a8b37166c58f40afaab602ba3b6c74f0eda2ef450a82ad16091db699e88e28eb708cc4c040af8bd2402c06880ae8eb30e2422995b88db322b420194e88d8b17fc1d294f28d131a24616466f81de09aa250c4a108065352325ce3711d2557458345e7a7522e0a2aace4713cd13e61d18eb6894312842a08c18898b3da44d68dbe894353542018c1a89231504a3a427784ee341a21fc50f28a910760748006883709cc00340cd819a106c074827d13dd106e7098006819b03349a494eb04fa001a066ce1301990ff631395d4875309ccabb422591864bdc3b640cd8bd202be05780cd04490bce2a589be8467152c49b4225800e171c11280e9235a1e1c368823309e209141d48681046a178418987d3248a09642a9846101c206741fe85b70a1109164e8829d113d08ce11991ad0f121d3c2e393d9163e09141798eb91e0e3c7c3158ef885e7171c58f8443235a1e24902874f128a1f4c083841b08c245ec72282c127f649ac16c909d18b50916148954913a20eac23b862b1df24cf49f58f52846746b43c385c713b608cc9ec8b1e844b24c411283b51dfd08ce78a8b0318c61e5454a4225a35a1e244c0925d126d03360578007044a0bcc12280cd04660ea49aa8f0724863d4a1d4c4f124862202119c0e9046650b2066c5c70bda1e3c3ae8789015e001c11282f3048a16fc14580cd0e9613c44418a1d11010bce07488fb1a8d03369ea80cd2b7d0a2e72b89d0848b3bfc49880e926aa22dc119c9f11a8d089606c8c69226902be1d482f3083a02bc112817709fe57d431987990e422c2c304864b01d2532411d85b90b5e08cc805888d017225944c388b3153a) (ReplayFast.packedGroup 6 0x4407340019f3a3c9404a80011f4205fc1908dc501a233f472594650316196438a83e51c2a3e6a0c5c09528ca194432e91de800306f47cb8f9f1f3a05fc190818b023a000475a80f31b8a0244792814f2a8e33940e4869907ae194c7cc946500560ce47258f6719f253ba0e4d5470d3607241ba40019f3a3e7c0de8f9702fe18ec0008dc48c77062c08e8f9d037a3e5c0bf832106763e6431d8f248317062c7924001864200041bac6071f310006048815500020dd4678418b837a3e5c0bf818b020619d61a38fa283173e740de8f9702fe0c840798dc5009a3504725806328ca062c32741bd9f3e3e740bf8321037a3e84245836b1e4a19d475a80f31b8a56b432c87150f0519d60a7809506d6122c1ec86a308ea10643658eed21f219d2365c0a7022a047409d86251c951a8e04a873f0e220e020decf2505b205fc0de8eb501e60d341f6847e837b3e747cf8493012a05fc19086a30d963bb4053930d037a0452365c6a30d963e747cf8493274a076a365cf9d02fe1b2c6e28f9f0d32475caa78f9906823e8a351c14d1f3a3e7c08e8ce10d2e19743518e4b0276277c77646cb81c2199602a81028c77025424783750d2a48220edccfd1c9505fe7cf86cb0cca3e5c0bf8dc50666076c09380d90d963e7c6d98bcc83b71ebc06c86650d9605fc7cb8f9f1b8a0ccc5e6804b1a9e034407492a51b6650ac9c1863b1c963e549008207176e3e3ca09821903b617344bb47af8cca3e5c7cf817f1b8a0ccc06880e9254a38f2365c6cb08fe17a47cf86651f2e0f5437e862107263e74197817f1b8a56b432a872d0d12105a365c5e91f421b2c3d7817f1b891ebe7cf8fa107aa19947cb802d06663c9424691e125391b2e2f48f9f0cca3e5c792848d0d96281c36d831d1f311b2e3328f97091a281c7cc86cb1f361ebc6e28333001e10646fc88d28f5f19947cb80f321ee3ad47ce83d9065e2eaa332c0470f5e3e643e88f9f13723e841eb8664937311fc3e8c3d51f3e1f446e287af1f320cb406c9515058e3e6c1a9954d1c961bfc6a0813b0d363c9408e8eed02963384469c38d1f391f4602380608ccb2eac19686648f5f011c06c8cd88edb578408146cf87aa0c5a34ec0f31b891a262498f248ccb01846e24353865a0d4ca3246258cca1a8a303c3391f4506f67cd841906ce06f469645f381e63ad22bac121083214de72e8eec8957106435e448793823e8a1f2c11d02420ec6ad48eec85ab45e477642af8b82151c3bf4197936e004a0c7c2811fcd032e310926880e71bc4659404b80e6121c5ab80cb0d3a012c10c91ad0f261bc490687d08197012c039848716ae0864303818f030a24bc69c82a70dd24814065418f809601cc2438b5704320abc3e891390ce21bb490640cb80e6121c02582af25e61f42039c0cb1c0a01cc0258b570436124415740cb80e617a49fc85ff0096110c62488d3032e1e243a78b572b460aba039c69d27aa189415c404b80e614dc0c78d3908864fe42ff93d50196189495c88d32b8e381415785d30aae2d5c13f80e909d23f7493c83b10ec22ef49c4804a831f110c9fc85ff0196189495c88d32b8e15d470240cb8d3a063c9fc93d50c06163caad8e192ac2234c0c2818d01964fcc1c18bbc831f04fc2c788d280e7063c0394197a35a1a72039c073000e1a72039c0730a6d063e9a493d480e74fe451f8b571c0a0f944698551031e34e403992f526322ef2039c18f1a720f944698a4f0bfe110c9ea92b916ae38140cb82d5250e01cc00d82cb2b8a1a2216ad3d50c0e0b520cbc18f1a722d5c70293d50c0e065c16ac7af0d9d065e1f288d3149e17fc22193d525724a1ca6e838b032e01ce03982f6832f16e41628195032d063e1f288d308864f5411c818e832f154426c85f31a4612aa039c073032e23aa0c7c5df149e0b54088818f0eda26e2527c907262a146ca26418f831e065c4dc42d58bbe293c0c7814705aa39fa527c5df0aa217fc3b693771a1e146c98a83b32af51db603988ea87cb38141f28575a7aa24bc3b681850ae91f46580844b15f51db62ef892f28e608e4022876c87cb2d5c70286071a720f943d7c4612562121e3e88b6087cb34e47028b570542293c5de84c3090e41fc28a94dd07160bd483a906106fe0f92243cd391c0a2d5c2e9860314a21ebc3238487055e155c2bb821f16c129467029177055d121e301844b090e35d45ad4a4f8ba6549251fc53727aa110cae38a358b6a464a517c5db0be9289e28d80e88e1b51dc30b44df81d2421426f42b18ba61c320f4c2712ab607a410682b085070a0ca544a21811a2c924ddc32109ba26ec25c8f74942716fc28c91ad1daa29da503c3d7140d282e23393ab27e9281e19294450dfe1cb420b49f7857e3efc4f4d25100dd277e34b91a10d3246fc04f9337021e0f549874975884228821adc01b00c20d6c07482a08e8703644d187428f0b188c2fc46b385021bf43059473125e08e435994ad0f09223e2ed85208eaf54e4698458f832a03322a1c58f0aa6150c3408bf88a87163c2a985430d022fca2a1c58f0ad2154c5d585d1095e277c44793950c0243b423787570a862f744d98be6911f22f45fe458f8a46163c13990588b1f2eac2e8888f0bda1e243a7858f17da27a45fa458f9756174444785ed0f121d3c2c7855f12ea2fbc99e8a0725561f4c5f3846f1366))) (q (q (ReplayFast.packedGroup 6 0x51b4792405380d63e5c0178e4b00ee047479280011d163e7c0158eed013a2ae433b805280d700bc0408e4a80ab1bdc3878678805700bc725835100aa3e84035811d1a063714015808d1e4901ae02a8fa11f3e3c941af848d00023a2c15d82c7059a3e5c7cc83bf064a0f5c03f4055886a580400f811a805f3e7c0008e8b00d600bc7928087025202147d080551dda10d41ae8f97077e022475a80c109064b2a044c0ad1a664b2a02acf2500023a2c09480991f3e02740a580530cee2ae402a8f970d2e0d748d08950810b0d4404280011d163e7c043814f0252123404c816101121a647cb91d7288a4efc7cc40859b8a0214015cf9b1f3e039c7ce848b1b8a0cd41b580011d1600a401540e780023a2c6e2802901ce0e3419080590c9e46740de8f9f1f2e51147cc91211f45039e6e2943b09063e7c0008e8b00523e5c19983bf00b2193c32a919d0e5a51142098f9907aa0b34ac78fa281330004745809901363ad404e8eed00d657f425440999f3a0004745808b005e582a040cd41058e13a4918405580023a2c08f809d1f3e020455c8dc501123e5a029c0531f1e081c7ca405380023a2c04e814b0d16043c20c80551f4a014c8948f9880a7052c032805306ee0c32044c2c7007a0d1497f408180023a2c0a58ce11f3a01bc04695471f8e3e847cb954b06ba3e6420c832d28d901be00080fe807f0f5c7cf402b99ce0162008d5ad246626d2000c001007e3ad40088f971f3e03cc6e2833300dd0006015800119fa392c32a869b007e3ad42418f25274a12a4776403f818e03840408eed02a219946e280391e4a00fc7cc80111f2e00ac000848300c20cfc7ce809519fa392c018812119d901be015806e81030204070803f1f3200042518103007255f2040c0e1009e00fc7cc80111f2e00ac9868e5d1f3610640348f250206053401c8061067e3e741b3809524310176016929c807f3e7c0088f97064a00ac67e8e4b007e3e6c02e8eb501e6371468094650c9e1bcc96485751e49017601f8f9b06de00ac0088f971f3e0c941ed8cf50d7a1bfc20c911d266e14da01fc02b19fa392c17f8f9f0002120c02e8eb507b600fc4ae8f25076255e49d2405d9f3e00447cb8325005603cc6e294650c9e4674a228fa1015a05fa01fc02b1f3e00447cb83250002120c1ed8cf50dfe447439f93371dda029c9868fa102aa563423a40118002004422980811f32017401f835d1f3501760408f991f3e0ca4196805d1f39020600883c9058a181ca8a403f805600446a08e4b0002114c7cf848306de00fc6e280f31d6a3c940438375024214da01fc36f005600446a08e4b1f3e0004a3283530cb20f5c38a8fa1010212747ce4011805600042418d411c9602240088dc528ca195434d8f25274a0b52008c089007e3e64a1d8f9b06de00ac0088f9d1a82392c7cf800109060d140798eb51e4a0f6c04383751756048468e8536811300fc7cc80111f3a3e7c196805c802300fc7cc8f9f00560da419480890e1e1c2c3298cfd1c9651946e280f31d6a3c941ed814d0021022601f8f991f3e0ca41b4808901023712044c03f1f323e7c0798eb502f63c92040c001090602441c0406fa8ca076a01fc03f0112371201fc03f1f3a0cdc02380011aa246ac55b838e807f00fc725806f1f3e0cd4a3286590e2a195434d808500560004241838106d60d9c7d08f9b261a02047764089808e0222037c02b03b60b1430380a51d6a029c77681510132000424186cf01ce46fc34c808080db04844fb403f99fa00ae7cf800100da392c0158f97007e3e74792813b1dda052c241811d012a058434f8715065e0e041b68fa500ab08547ca403f80563e5c0368e4b1e4a04ec776814b0002116c08e84831aa200fc6e2802d011a058434c865300b23e8c1908583071d00fe0368e4b007e00046a88079263a0cf41c7402b80da392c792813b1dda052c01f811d000201541ab802b00bb45ac6e2402b9f32120c04681610d321a6c329805d1ece00ac1968f9e80bb48c46a88e0903da07dc7c78f8b12ba251a02ac06d1c963c9409d8eed0296019408e800109063e7404a80551f32014c1b48b2480ab0154b028dc480ab01b47258f2502763bb40a58001090604747ce809502c21a64329845b1aa20154037805d00563d9c3cf8d93221233e4a7783390a0901be1a18f9c80db04740e48dc51e4a01b47ce8343031501b60e48dc500de3e5c02380011f3e04741ab8f99065a5194328865d1f2a08341038f8b00da3e3a1abc33726464d2c8d58013071d0d0e19a8f9e83933c941a18f9d000201bc7cb81c91f3e047424184a306ae3e6419483690be60dd60a6920907b6004434a43578676345c3b6434380de3e5c1a280f30ed901be03781c9810e3c92037cf9f03923ad4037869d02ff3bb400084830666519432a869b01034e94792406f83923ad408e806f1f320c94018817f0d3901be7928031023a0004241806f0cb61984379869b02c202040a78fa11f2a164c10682151f3649fc1ab41c9806204748e8811d0002120c34d92091e4905fea32808519c500060688cfd000205fc0e48dc5067b0d247d141c99c9600040e48f9702fe0c84a32864f233a3e8c19e8f9f1f3251147d083910afa3e941bb929f07aa11fa0e4c17f000206f61a18fa280033e747cf8689037a3e5c0bf8675000100468ce91b1060a) (ReplayFast.packedGroup 6 0x15e4240418b81d2001c0c580cd09021e8c5eb418b8a1612dc5b8417f8a9a163428b85b10106004c392828700f605f6485870c82f7070c0ef416b8a8a4d520b1c55526a905864e9851917720f74509415180a20e120a5c281224d048618c90ff024104a68139021065a376a092cc4316d6157c2e792ae82430b4426e411f819a2ee2087c9b701d103e66f9832d20d503be70183711bf9039e28b866a8197189c2e386810bda1e4c30d858f0de2142c065854514fe260a065ca170abe2852060c203268101762e8846700b902de2e0911b0f323b7c0c2872124bd02668d687930de218142b78680812f5504271953f0e010256686818d22c208e42ef91930ea6031c04b8095064252a4a7f826b291603cc40791c9057611fc04c40ad9bd206d47fa4099813208543c6904320ae3d0c8bf9052813308e413484a904261e346f490372086415c7858f4320a602348dc4095812e1d4c2ef892b0bf614843598094812f182c86e40959a1a45843a982390bbe24ac8ee9211030a025429983ea812b2f045db8b49294e2f12044d5311bd102162a3951901031ba4659407f91f20002037ca27077901ae02590f2808712bc122402b86d2273200ec02b003a09bc4a0402b803a00ac8d184bb12de0bc41748d7312ca53d2015c0cd2bae261c37d80432bae00aa021c01d00d615a4021406b803a082410281b28087407470881b71f11007600e804300d60bc417480f91c4101ae00e804301f2387a021c01d008649b426d4043abae0074066806b1a9a30fc0008043067615a4037406b803a017c035833b00fe10c4125407f803a017c035817d01de06ba035c4db087e12ec2f281ae808700744b791a306760bc42dc92d317b235ca00ec043003a00ec3cb404380860ba400e90f08087007401d8d7309ae184430a8043067e43c49eb88b906c211dc2524043803a0d2c18790f0803b575c0048d4d008601ac0408095067600ec042834507aa0c8407583fb2aca16bc00e85691c8602242b4800700120654918807e811303e431b401d81d6007c00e835d2c02022204ac03b067602140038c3e8113259427b4085803a097a03fca311d2601fc8578ea51a7a39ea040c03b00ab09f402a407f9f76430427190a480df555c82c406b803e007401d858b00860cec1768345075e00246a695d7064203ac8af95650b5e03ac26a83af00120f54a1d806b049202dc0ca9231222a0694150811700de3ea42558fa680df001c3668633187e24b40d08a9c8087010c035c03b00ab007c00e957280a72594126404384e603ac1d7804307ee118402a833f00123534aeb80530a9a433488a85b90c2618a431395db0492001c02590d7187e52242e79079286e1b34607805d8b8647c2029c19500123534aeb8052808700246a695d70b564b0c26b855104fa001c0f9804280ab0ebc0048d4d2bae03e4075915f2aca4b4c2d792c321ae014e13e8231000e010e44a8830807f29cc5c79493172100be10495b4805703345184011813a04944ba40019e4a010c0298e4b0002004402681f8802300bc0218f9d091e02540158f9b06e2053c0348b25023a010c0298e4b002235047cb40118002010c0298e4b005e3e74247802b1f3600440fc4001805e010c7ce848f012a00ac7cd837100023a2c190803f1f2e00cc15f83810e1e1bdcaa18f9e807f00fc7cc83210086014c725802f1f3a123c0a780011d160cec6e2805500d500fe190802b1f360b0c01780431f3a123c04a837107021c3c01f91d712bd010e0158f9b00ba3e5c01780011d163e7c0408eed008610648ba806e808700ac7cd806900ba3e5c0178371029e3e7c0218dc500023a2c1df848d010a1ca4044832100fe104a044cf9f00023a2c0158f9b005e01747cb80811dda0dc415f806f011223cc39e863106a90226230802b1aa20f541eb8d771f320c5c18e82cf2382385c651408580563e6c02e8f97005e0dc415f86f306a9020604e811f08422ae497c9442807f00fc017407f867e00fc7cc405d80ba45ac6e28f9f009a00ac7cd802f06e2053c034848d144101ae014929d23124afa02ec0011d1604740948d411c9500be0158f9b00023a2c7d0802f06de0d9c1b98f991f3a3e9402e806b1b8a00a494e864f236201fc7cb83371a2e0b1475a86cf02c501fe7d0802b1f3600bc1b78f9906e63e9402e8f9f00023a2c0358dc500524a7432886f5077e0afc171406b9f4200ac7cd802f06de3e641b38f9d06e63e9419f806f07da121a02ec00106423e8c4e083ed01fd00be0178f9480ab04746a04043809a0ccc046917100b900be0008105005e08547d2402f80860834103802b1f363e2c29880011d1635447c78fa30692470c7b3816b0cc6392c1c6802f071d010e7cf802b1f3600047458f9d00a6124c72582151f4a01546e2802900220cd494e95ef1f2e193c2b880430d6e3e3c03c922919f207347c58f6702d6520a02acf9f1f3a124c04a8fa100023a2c040807f1f3201ac7cb805529a501ae7d1834700a601aa03fc2151f4a00ac7cd807f041a081c7c58f8f012e15c4389839f0e823e5c2b282c5067633ba040cf9f00020c8419783291f2e3e6468b80fe80ff00ac10a820d24fd01ae1ac8e4a80a700047458129013100de28880ca805f340c98e959680570004745806b1f2e00ac776802f1c963e7c029801b006e0d946e284190666)) (q (ReplayFast.packedGroup 6 0x310a116c46711fe30a205ac297089a0c842ad94690baa1eac3d687b1240a1c6c399878b0e92118c93e80b5045a30a461d9421181d08b6190855b089a0a5c2ea94690f56481438d87b10e9202d439984630f661bc42338243045a2d6c603815d0a3623dc24c82ab054215cc6cd874a8487089c116c1ff0ab2308205ac297089a119c1ff8397016a0f0c20f8496844f51ec603406d8ba201b41138bb30ab652fc0748b46844f01b4226837f04031014100406d91ce01b44644223880a1252036c40500d9088665f8cbc8407449c4478784825f0a642a586c3025e54620fcc5c10f5107de0ca892e82f715140bd41f3809a0df204ac275012901b61bf85d108ce01b20f6c5cb0bd61e443a4878721c24dbc300946908ce27fc2b194b50929076e4a5815d10b5072614d88b283834d2486741ab853206aa0dec44729f506ce2ff86a0835f16cc74d41ab8a92359a0cbc1990f2d063e9a580f1a24e437c98493730692443c5ce801701e1062e2ff835b29ad05fe14082ea82fb0a042eb40e580b607040724165880e2eaa0b1cbeb15f2236c5ac816182ba1d5a0a8c2750ea50536150818e825b042c5804129821610a48aa4125a31a3012090c2e924e1047ea208299267e1ba208cc89f0e11043e2e190f281df1434ace40e7850253aa065c2810e85023e006838e811b022c312407b8aae282a036c8cd0c06226a02bc21f2b4900c628d95d6805f14345174027a2660dec984400d8a9a0ff403d811f0062033402b800d1f9a009c08c8195005e53640b18fab01960a2a017c031023253fc003402781d20654461400d801a015c0878031019a047c285807b01d2065443880270c060e9a013c07b006203a4003802705fe00bc9d0803100f603a40668195021e015c00688711426009c2e3806d24720c042a28a0c801b189c01784a50886183c01880cd00ae043c267811f0a2e01ec0748195000e21c42bc8161001a1b64065935480db00c4087850b163e2c140658b6480af043c026c51713a500f62e192368063043c28b850b187e009c17f807b005e261c6218bb9035600b49d08a9c805b157c50e9567273d009e017810f004e00b42c484a2805b00b403d810f0a16450428b803d0a9a189c2c8831d02420c64267801b075a274c03b82fb0062092407e83f119bd00c60828103048e57ea016c10f005e00b2013c10f005e009c016c57d0945009e073810f0a2e009c03d83610b1200b401890071772261c026820b1ed2134c693404da01e3f0c2988c42806300b40878517004e142c61f8987036a00c42af8c4280633edc108906c805b00f40878589005a0d8401385171c0e37f462189870a62373c1058031098900b60268dbb01263752013c10f005e01b41b080e70afa16240168027009b023c0468f30805b00b41b88379213d00b684d83732159009e017802701de3ed41089068804f189c01e86b9019a0d84073812900da120c017810f09a61624013802d0ad601340928f57201a053402b903f20d23b4c1518261000d04a6031806900ca39dc78b93d31a1204f466e4125829e054c0aa8ee322ea3ac2026c04d0e0a3e1c3278d2700b103be241802f019a043c269806d06c2039c2be8589004e00f4285851701de082c99d89d327a609cc09240ef805a01347d88f271f223edc034814f1a8628848378695023a05949e982190c6a393a013c04d2102421c8008f5100d20dc40a78a21023a4f4c73a905b004e08447c38fac80db0d8401e8dbb005e380c0a7810f019a15ac2418dfd01de01a4036858919f208146ff8db51b92022c0a8406d807a3754066803d1bfa36ec0498031807a36ec0178e03029e043c2698df50c4e120c252845b27a636d401892e500da36dc6dc938d0492040a092ce612072258479d903f1f963fac8178371029e475208fc627005e088208cc07b01d1043e2a6810f003600640cc8965246a1362087c07b0a9a189c01784a508b2367c307803d021e052c08c80e9024a001a08cc07b177201ec2a68627005e129422c803d08b6541c08784d701d20bdc162912b00ee04b409482490542046408f4129854204a2096c54d0c4e00bc252845900f6043c01e860f1b3e049611c82730b7a040c133902a823f3904476410f80f600f4313802f094a11642a695070b5612e425d85f5096e0c642688507021e2ee4074841a821f3d24011403d80f600bc2a68627021e047c26c944b0b6216e42d5803d0442343a08fc07b0a65043e03d853301ce443c39280392469039e01784a280f74fdc017c481005e08b4087402f823e05f4313807b01ce1534017911513a608240c58c3f0d9a085c092411f8a9a189c03d91150a32047c29995e100c2137401c85b9179203dc127411f8c4e01ec2a6859102fa00bc109958701ce44544e9851902fe03343668903125a047c28c854d059226ec87e84c5044e04b41968329179505fe0be802f0c4e01ec2a6859101ce44544e9851909a6554426784d304260d846418215035e001c4388903177224b41938f7524361604121822280f70d842a686270712127403d857d0b1205fc24f407b8a9a01ec2d8849e80f705f40738389002601ec1b0854d09b214cc17d849e805f1534313850b096e17842b3802f0b1905f6073822b032e153431381fb02fa083c24e8590831706cc1b080cd031633e429982fa8367153428c8d36835f) (q (ReplayFast.packedGroup 6 0xa4c03e800300c6019c0d58183009612241db88a6830718240c1853f05fa215212fc06500d21f9c400881d0fe60a544a286e10dc61cdc3d98d3522b634c440d84611c1a20620e5c13b28e505260e5825f02760524a3982810542019c7e4425f8292018c0338e5304f60a820a4c1cb028a018c52a820b041e08343418437030217742ed9583105e05247398e4d09c639b20a4c145027605220e5c14504be4d0c0e5425f828a4d1c71c4145828a097c031806900ce098472a425f854a051471c806300ce33ec12f828d0542472c2ef8362851b051414642a584be0834341814500ca018c71d427b80c6019c13d8e50851b018c0338e5284bf17fc22b95c704bd051612f854f2ada051468f86211a2a0a0c415862100ca01a469a84650e6e1ec4146915b21ba1fca146c06500d234d439c86e3050f019c0f7428380ca01a4033881d10822c04602939922a909ae032806723fa09ac40d9155100909ae398806500d234d20a2c1450c42097a133c80922aa208a12fc06500d2019c40a8837106614e43b486e303df45544014145827604f41288cdd18cd036e032806900ce188c22d80db04a2538c0a28cdd03de097c779813b18cd097e1b08251277e538c0f7806500ce41e48cc843508ee4a547538ef100ce019477b83db105105160a28e3908f2097c1b08478828b018c034814504c30834737414588b60514341825f886a4662128c5ff0cae0834a3b414982ea072c11d825081b7034422d814900f2342400d828101b5093e8c88d1e84570a5c146412fa30220e2075d3b50c9609a2050c0a1076a03aa050c0a101d6073406e83088143152c2e381cd10e22c7c05088b5235a1e1c87080a10a9604bc434885d03671e542429162825f46b43c986f114fe5522075c0eb027e556cab08185017204bc02580a10a96171c8d6935521da1e2414a85a10e360a941e19349114104be0e684c3025e03ac11c955b04e256048b240eb81d60a6484c412f81d60a6414a813f15ad03e62a5935481d7171c025854b163d028608e81bb0a96028414e818501d64d52050c11d053a152c0e684c30b3603e402583b5014103e60dd829d0a96166c075cd990095028614e854b0376166c9f98bad235a1134025854b0f121e4c3a786f1099212b405080f7283603ac5cb40f7825e483a050c04b014226a4075d4090d89004606c8010819323b45b5815d1865004604183a31b5e06cc12f80831b5e0e8c76580c924a606cc66b801101ee03e416282f9009203ac440822b0726081c294852720ed03e69ce82a1024e148c07c907a802336bc87d835d019206cc0418daf2b0a454c87d81151d960f541278f03204e3ce481490231d22397c24683710021097e1fd86ab07ed06ce92990fb08f9032606c80c881fb020c95c85a281d70e8c00d8a8b09f218549b040c987be36ba041c3a32ae244d404182e707464cac56f4083810606cc17382ed07464cac0649117004603ac22884c11c5d03268a9825f01d60324a84842f07f60cec07e425f85ce0e8c9959102849f0a841038d41041a204a0d9cecb076a0a82041c3a30c1a16a42d885b50c1e2d3c84e9153113e17fc1ae8083040e06ca124c06104dd091e4b8886d132226aa120c3af048219b413783e68487012401d834c8383090c0e084031816091c44081850382172c9b842478382100c0698c068383034c60a8881030a034c60c863d26b5034e0e08245001a1284069858f111a0f8c9aa41c18382091612182450bd212fc5e688c5048e001c181898d0b1e03340cc81a300aa572c0cb8e64848f4d2470991ad0eaa06143c4829d0e9e068c96b858f1319091606982450b1e090c25f95991319091612180d3097e05ac0d1424381b20ed4946800682cb4d2400340d381a6059411fd34909ce001a0b2c165047e17a4391423f84860594069823f0b963f3490e82d901b21aba11fc165047e090c25881bb0c0636640c2934e848705941e5816501a6100c20482430892300c767894314d1090e46e843d12863c5211fc905089232020b2c55901a60594631800d1fb1059630188811e9e06149ad40d381a604ac2ac804a81a7012c7b680d3009605940258cdb286a50a42e382d9243a30aa0b2c445080e3db460840d38256012c22185e701a60f4c11f841102c908fe2e382d9243a012c62a8c2a845b1cbc33d42279ad243ca0edc1db1299088e4b98bb704365202100ce6b0a1a567a0b0c2930f4103d6a2d893e816b0a04a54407b9db2414407a8ea280db01b40b0807a80db080414b844d08ce01b405a8223044e456c3d581f9050630d2113c28304f22a5a111c4670ba2187414b844d0f561ecc0fc86f12a462d8a036c297089a01b40b0822280db04740368e6b0401088e5b18b47123617041bf84050f3901ee100844d023a088c1138b4706fe101403d8b66844f39ac0364223840202d40ff8223181251ec9b68b648447080411f81ff098634c43d986f1044e548c5ad4201852e090c1118201016a30fc11f822d181d08fe14b844d08ce17441ff823f0e8a1eac24a86190ada017211fc71b1d0e4adc29f90a084030a5c121844d0ad6120c5dc85290401088e14b8243089a119c2b5848318761b042e085d503f212d42ec8c3f0e8a2a74614805d181e08fc5dc85290445090e226846711fd08b614b844d284208b4085846323ca1cd42ab878b24fa) (ReplayFast.packedGroup 6 0x256a3f946713d9018631c90d4809f55d449a852080730684012c28100fd006613f8e6b00fd002e1f483e6800b001482a806100720d6474a90511cd23d040a7848d25c9001603080390a660d6400594eb0009002e0058e94800b000c03080391d2a578481a85331efa009400d8019012a410418b83ed063213e4762905128aa0014027809b077e2ae447a8001119619cc0b482db0c5d025603095e1206a009400b83591cd20af47a08087012a3c2408a930d0832411c1b789e906a902561ac8e6900c2578481a80391d2a3d0404e9051077e33a203ec98b21be09e40258b6f161e01f4623949f0062317462b80818b82151c02b407d96de301404a8a1f043221aa034c0d905da36b40f54043853a010a033c53302250196226815708da125a031c5452545000e03187890005018e0329205050e018c001d1ad0005018e40a80030f12018c03e883700ce04fc1388d2b01b5019e0748761240a01a4033880701021ff4138884f03d214f47e98513105d01f6001878900fa03a470c858f2ab655840c888371182146405381751df501f6001858f240a200c03e80810fc501f60328067052a0a3c11a87f480c720540318789000604fc902807d0ffa201c040c06500ce352a03ec0030b1e1fa43c486c30a9201f40c280810fad01f6057800280c720543c4874f00fa151c06d825100ca01a40318e1904e208e4aad9561031a06148da84c9105e12b42f185bd01523c14731813b060d02a62f180a905a6008a06dc4c300ca018c0338e1904e2556cab093291ca24a64777407d8f121b0c001807d0b1e556c0c287e900c6019c2a4808103ca0a543ea407d80fa213a040c06300ce078203ec00300d2019c3b191ac8007036c07e808100fa0194033800301fe1f8c86f87ef1ab21a348fe91550fc903fe040800300fa0a0407e806501fe05743f7934b031e1fac2218453294a1fb207fc003010201944b187e4800703f414d808100fa018c033811f024604a40ae87dd00061a3c33881ab130a00343ad815903c9000e03e80fd05360204001812f00ca018c09987d9089e04e405c8281020a03fc15091e3095238ea099c07d08b20a040c74129824603f414d806500c604a409b81330892113c05c87db21f61f62094c6910dde55ac07e412381fa0a6c032806300ce0864091812903c6180c09b86910dde483a091c123030a086408f80fd00fa019c0ae814502fa1934580417d80fa048c0acc185027905163fd813d8c4605f2094c6710dda483a091c0fd04320a6c03180671312077208fc0fd0536018c0338123043a047c0d5412382460614497807c824703f414d807d0006018c0338123130a08640ee86c70d22437c425412380fa03f414d806300ce45f42fb882f0246152c25794950991048e03180670fbe08640ee811f8ce21bb415340fd80fa000c07e87cb0c4204bc3de87b501021edc10c82990db6437441787b91a0a1eea07ec003025e1ef43da80810f6e086403180670a92047a040c1590102051409e80fd180a2104224812f103a01f4032806900ce2c048aa8129294a1b741ca859d0b4a20fc36a83ef0bba3b2c23083f7249a1fea07ec12f076e0a0a040c07d0c4604f40a2806500d2019c0e587670e6e048c04081830892352421580fd053614ec41640fd80fa188c001824f025e205c07e8818830705144154081801a051409e807d0c46072c3b3873702461da4371812f0102060a0e5c07d0c46051403480670396048c29e81df005e20ba091c06500d2210c2248d49084e048c41d41df80d2019c29c853d1eca20bc2ed85112279072e03e806900ce072c41985390a7a3d9436d882e83971ce4371812f00ca019c133807d00d2019c29e81ca827b000c0ac87c5027a01f4311814500061f0c127806500d2352421587bf0f8203f622c80fc82b30514001806500d205643e18d35027b1ce4371813c82b304bc0ac8297053620020e5c0ef105d0566226814500fa04bc032806900c6072c40d8d350e721a4c09c80b928e61fcc0ac8800839704bc0a28d5904d61a320c0c5c126b905263119146828b04bc0328067028a05240c08809104621548aa86e10d2235644d98848830305140a4812f00ca019c0c081cb045620020e5c065050d060e0328067101645544124181828a052403480670dbe1b843af86911ab614f4417807d025e03bc41088511ab226cc423414980fa000c03480670f921f2c09e86df0ebe356c29e87c7105e145cace4145810220ca09ec003025e019403387bb22aa1ef2040c08101b704bc40a408180d2019c29c87690dc601940f7407d81b6215c097882700061f3c14d880d00fa481404087e081b7000c3e7812f104e036c4268d590d1a47f409e40db825e209c06d8845001a214c03389b30fc21fc40c4854b03bd036e31380db0e721b8c09ec07d1019036e00187cf089201940348d49084e048c41e407d825e209c032806722a9000e41c812f01b6000c13a80030292019403480631cc6072c7824003900605140a4825f05422764032806900c6019c8aa86e31e1a3f5c7378d910f6604f409d8e991e8e000c838861d086617140c0400380ca019c8aa86e30f661b8439b806908c2000c3fd8d351a621fe470687f680071184032806722aa1b8c3d986e10e6e1b7c33886dd0daa047403485d300061fbc69a8d310fda38343f54003846a))))) (q (q (q (ReplayFast.packedGroup 6 0x87c11390f30402270a035c133176e04bc07d8137027625cc10f805101de032c07f806a82770a4c52e413782662edc4de821d053204bc15180510462032c140804b044d04ce02886db01f504be76a80fb025e01442ed8bb10a8e450c5db412f81de0142093c5c10a96501a07dcbb301d70014028897309c200e40028a7a81a71b6c5db408f92e6023c2a88bb100a2183430a95c7176e03a400280d301d6087c5aa84c714d903ae04780510c1a1854ae38bb701d20014069821f03622b545aa8a6d046a27aa069c005011e014430686152b8e2edc069853f01d6155c5da40eba936342c3b8829321c24e7c52e40d380a2183430a95c7176e03a429f8b550eee29b2047c0e9168e27ec5da8973011e2ec457480cf831205ea054c0cb00a1023e07486150c1a0144a19823104460014074814d00a301440748d8d000a2ee42c7812680e703a4002800680a301445dc80051d8501460748b47177225cc2c78073176e003400991ad0f261bc4a20805080e725cc8d680730f25019e033808e814b138c000409788921d2a047d315032a1c2426c84b912c901d603a8517040e0a04815407b8cde05c203ac5170c42153400682810bfa1652033c19500cd000e0aa800280cf145c28c801300ce3504475406789e612e448389650e75018610781fa80a7071c99a404984ea001428a8ff2805f188c017401b800a09cc00d4047845e09da005c321001500ee1388d2a80473d54ae58fcc8007000c2c340218006466a00fc0032481006e287801f096e006a00fc50f003e361c2f184b709f6495c6d180230a1e0cec00f84fb001e4efc823802105da0bc41898311096e2dc482891111b0e178c25b925703723fcca778895118a0504a7940238a1e007c9df9047004213ec18885e328aa0d3c01d8d3f042a09a2010c4fb0a1e0c8425b84c3067e0cdc6f39455287e40d46848e691dc20824a77401f8a1e12dc2f18500801f143c00e850f00130704828400584e608e41258005008a4582002c00f000a084c0058023175600244b980e90092149429182050416007c009819502c601d48d687930de2014c0108047146501260d6800e8047003c1088d94801f36cc9a48239000a0024011801f0bc609a4007800b12e6081c033821504de36f40d791bd0091008e8b0800b01d22eac00780092692008c0b180cd0b9617b45d8879301421bc4029c9e500a3280443a9523139d008e001800b01d2003c71e804501722eac0008051001208e406c8bcd00963614234802303220ecc8de8bb9176607b45d74023830a2ec49dc8262801f0024002800b12e608e4074824d125634340228bb10a46149c0c2818d0bc64fbc052824900460e0c7b793251a225044030850901e64d242bf857d0902075c7f784a3048a01ea004c2390bbe023c686824d008a00241348249031a09b405280231a2224ac00287530a42014c10a93b28013023c686800904de0014109818d04720934022892b0bbe002c04b8613224a1884067852109da256c73f80a90c5611a423d800f1fa210b204bc5df0bf1023e2ef80e9011e08c4310800501d208c42c28589047203aa047c00b01d203ec06985df04724694047800b176225cc09781891ee22eb471580d300ce09bc2ef800504720994000820d042a3f040b78133012e13ac90840979fea09547f59419012e472415e8fe8826727d4002412f801627ea07dc7530445034e04785df04722bc4134408f801603a48be8223046235ac09780e922fa08c400582230472092c00285df001608e40cc8191099e39fc86f847b001e3fc203dcb5911b639f45fe404980162ec450180e91c7a0614024859b177101265d6800b1d920f7421e8a4d1512178c2a14005847209cc12582730472093406380451d96023c0058049176e38949a4897301d2361c00290511bce01ec0e6818d01a63fcc10f8b59264a256c89140d3a3ee1de4734408f80923894139800b01d253fc03d81950a8501ee11882231fe50126005804929fe38941398ecb20a22f34006854280933b2c1398239049a178c7128d87000a4144024819523ba40d41d481c1038901261399051000a361c11c824d018e01147658e250bc606140058973047203a4024866900f6034ca0890f080f72d645fe8a0902f62be2024c57b29dd011ea82855f241e235c0ae8be68043002c4b980e915ea2d4c53f8a04803706b4563400b84e6006c005806707d5007e291800d0a49006e709801f04e6006c070800b04720124756826f251a02e406c8ceb0bbe178c2918046803f006c1398239034e006c13980e1001608e41378021003e0b2c2ef824d1c2602e40b98047a082379c196807a804308e42f182cb003f2f4c709401b801608e4139801b0bbe178c033824b1d9605cc27282f5011e0e3200dc2730472019c07d826f01b2011c687400b80160b44167801b003e008411c82730492256c7b7831c801709cc09992e306320c5c033826f0422002a099d2e306320c5c033826f0016090411c93ef07d204cc8ae824a826703a4b04400b84723b340058268825f250449740538b7212f40294129846206542a894eb113e094a091c11f1e960634ab9411f832648aa08acc1d181e1c7461941138e8e126c9b540ff8b82170c55240fd8c4614cc2eb40cb819603648b740db88ca11bc5584017802e0152053c8af1721027665291691939) (ReplayFast.packedGroup 6 0x12401c802700aa016c5c68035008627b202dc055009200fc01c802700b6271455e8fdf0085016e02a80490072009c02d844f10f21ad462c405b80aa009c0938a0e80ab17040248027003207544cf893d245e2682024c0cb00dd00fe013806f005e054413a8231006235ac06585df125e51cc02294ff1362066a01cc02700de00bc433890d117621f410c803911260544118891313fa0124487403990ce009c43e8219005e24342a585c100de000c00c945d0d6a43cc230890f22d201ec8a4804a804f00bc0138c20805b13847358515013a2e2ca9d932d195a1b9c63f846121c24f948cb402780de006401c8055004e04ac0168279125e061461385c112fa02140fe8b8c805b009c09580550b820064613854712fa545c01c8055004e309c0958019055e1b94037918114e638a45c6402780aa00e4037862321ba00fc22c805b004e32bc560802d1961009e02d802f1dce01bc31190dd2302006403681d9004d016e00c8f5500b501b60178ee700de188c86e8019043e009c75c93811f9900fe037918100aa00e42e080190266309c02d85472a2e2d7a013d1810b820abc3728027007e2e32013c21f004d016e2e089850d92267a02ac06f0006147402d814b00a9016e13f8d2a80ab01bc02a80cb08bd01562a7815101460bf201cc06f0006176c37c806f000645a40958e6b003223844be8b5f184e307c0ae80a8800701546148051005e00640658281000600e4200840b00da016c63f934b193901b64ca934b1335016e140800500b600dc49a8c17004a0684557405b80a20b7c1408203009632842a380b680730a0406580e9000a014401780191316315c5ad85c10072176c01b878518ba012c602854706fe4d42001c281019603a40028051005e000c62b8b5b11e200e42e085db006e1e1462e8685180900e64c58aa100723162001c97d11c2014402d828101d2006422780950132000c05386fd16f6044c5c685db006e2b743c28b9100da2e22001c5d3089e0b7ca07956b0dd21bac3a7871b0daa4dac1e383c1017602f42d085a50736132c12d825d030e000a04cc00515210256227805100b60b7c14080e90032026405386fd0129029e31083cf172102662278051050205741e780990dfa4d2c3108ca08133014416f80958502001481995e126e5016e14080cb01d200140178019121a2e2c098805b02ba327407e807da6964dca02dc0e91716001455d85c31e0255ac37486e7240a43849cf8b2701c2016a018c095014d00be0178109005e154402a803100fa019c65a407d80fa0014018802f00ea03bc4c28caf00722b0203ec02f13de0a04018802f00aa38c465a403180620014074802f00aa0064614897d15222d7c077821f15fe3414611406f80aa30a2018c133005e015400c8901013201bc0188c5f187e170c8f7406f813201bc03e40998a82309203ec02f032a01544788c5f00fa146c1de8b5a80df00bc48089ef0266015400c85c30e961dcc04c851b134a30fc2ad8577043e01ba04cc551032a0462017c055185202648c08c27005e07fc0998019021e27b44b38b5b0b86236405a8b8c821f025401781ff0266006450788e10a9207fc018810f00fb262c03e8c4715424cb43218c0522d23162099ce45180500be04c8055184e00bc61440d3854235b2017c0e916be03a404a8099046225f40178643184500be028850d005e0e2ca4290148133015403a8c2880ab02642e3805505823d5472282910bda1e4c3788a7f18060ed40ec405580aa00649aa4055813250e4039809901d622040cc81911182015404c813301d50266069813b235a00143c390e1013205042a38c27115a458a0a0c01926aa02648d687890e9e22040c292d71f9902662c78019026e163c09d91ad0f0e438400280d301f62e2c8b1809908c24fdc654413b8b1e00640dd8abb164e1a04542805b01c204de78a935481c314ac65340d38b1e04dc0dd8abb164e267464e80d3046a490c07492ab194a31fc041831318ae10344a98e8508c203841fd4137826e006460f88b311c104de00c8ecb00964d5407d8b5e8267163c006897d235a1e4c37888e1026627b4a9d8a3a826751045af406f84fa2e4a00cc8cf02760a5c4ab8add00de2cbc13c80191cd624a4532406f82760a5c0378b27119e2b7409b81bb2ab604cc595413b919e01bc45d890d027624540dd91ad2ab61e240c2874f25ae244209dc86704f2006473588930342243a037c8cf0276163c0ca8141052e22ec037891482832b740378b2e827704dc43e829713ad04de14a829d114904ce8d687890e9e061496b8b270b1e275a097c29502d503eeaad819501f503fe1388917056503ee1388d2b1dcd037e06f88e481d730842a58a0e81a70954003408f80d20012035d4ab00090146028808f01d601ac31182810bf216a42ed80d302922f6a069c0eb00a201ac31182810bf2176c0658bc301a6235422786fd17560b9457a40d380d6023c0288a3529c501ae00280e900d62d1a054d2b50de20602035c0ff0152234414d806b01f625cc0698bb7043e4e045f340d38db60142054c0fb00a2034c07f8133025e02a44b98057160102a6054804a826701442e085c3176205fc60240ff92e603ec0288281006e2edc10f80ff054624e407d8051050200dc1498393040e13d481240ff825e03ec02880cb050225cc0258037176e)) (q (ReplayFast.packedGroup 6 0x1e2422685bf1dce557459b4049a35a1e1c87085c7003245dc65c403182ca00b402484e700e600640298b372692006465c91ad0f0e4384565823522b6490c9be8d81199600c400140538032014c97b8b3480a7059401684e700e6006497b8cb7269246b43c390e100322b2411a92432a2234c466480030062323a020c2b928fa19f430586130b7616bc0208c9e806b006401a8b6280934d242978006805b014c02a858f005a24c40398049090600b478c858f26aa035c45b405580a6255402a88610b1e016c14a893680b70334039804900b625e40cb840d20f25264001405b8b1e0124241804b116e4d5202ac019023a015449882970b1e256202ac955023a0124241804b003201544c28979081a016c2f88fab0f121e4c90286f12a4625ac3ad80fb01ca253a02dc04900aa26144bc840d0be21e4c378952300921034241804b1f5601cc066858f007e064446080171265015602480190ad601544c7858f0b8e22dc76e4055809210342b5848300963eac00c89810b1e22da024c049000e01cc00b8053019a163c0cc819111822614446893f0a920ed402586a926a90126024956101720ed48d687890e3653fc446899700960492024c04900a700644c04049a69201cc2c7885912fe250c00688b71dfe4d5201ac627052600d429f8048807f0664066402788863cd4025401987c206ec7658303007e130c77391ad0f121d3c00c802709920614440402789622c1a00cc053007e46b43c390e10f16130c2df8ee70032171c01380550e2e0a4c02d4055a35a1e243a7928f05ba0b8496b85c70f0e43841dc83bb02da08dc02a805ba2ee2da202ad1ad0f261bc43c390e122c653e4906868126d20de4049814f106a0082013d1ad0f261bc46208b67052632cc4c14019807e014c013955b2ac202e400c818d04e2386411c84c31dce46b43c4874f030a1324256871b0b7e3104a4b8c3d0bc639fc00195c32abe30bc0f888e880a700fc60692f7181500fe01f805316b60064039854f00aa30143138389006a2bea02ac03f00a62d6c9a488dd235a1e4c378952315f5014e9a491ad0f0e43840298055039253fc69888de80ab014c225803f235a1e2438d805480a700fc70991ad0f124d2438d80531e3a015694694ff01720c2a029d1ad0f121d3c0c292d711d246b43c4874f030a006403992d70a9e014c3138389006a2c1a029c44f235a1e2438d928d29fe02e48c68c12807f02bc3148019045e564cab04035a35a1e4c378920d28061a0200cc035003202840398389260e128a00cca17004e006201ac019027e46b43c4874f006a00fc96b403580aa151c01a8019027e46b43c4874f04aa130c2f4955b1c3209c40c2958103364ca491184cd0002059c0bc80531fa6147c1da805b0d5a1c0c031855327623f3c44681a280c73f4c8d6878f0c8e4c447ea80e309de3f2a02dd1ad0f121d3c91182550351015601a8019027e558405c9349110a0ed4514844f29fe192451b403f830a556a01cc439000500d60508019027e0a7c68d401987c2006424180a113a20f8400c8483014221dc1f08019090646b43c986f12a4602844f34019806a1df401c8881030a006401f91ad0f121d3c2df84cd05b2456404b8002807f130c9ec40198986037c8d687890e9e22040c284cd0032218201cc03f00aa21cc78e803880ab00fc43b91ad0f261bc4a2091ad0f12217477f82ac807f46b43c986f10f1200fc02a80f71dfe1a9202ac86f007e01cc8d687890efa130c2df874b13a214fc8d687930de21a049068553042e1a1c296403f96b6113c4f380398efa03e201ac0a11421006616c803909861df400c803f0a5a015402d93030069016e5ad918b26aa00bc1d281d8807f1df401f805500920e2403940558efa028450889e713a21afc3ca403f80321df426182f30a961dbc3bd9305000a0c7c44e815d005e21da00cc77d05be014400c803f00aa14fc179854b235a1a043c985530de20a9c10b8687113a4aaca7f8a0c80ab0edc9aa804b071201269aa87d30886129a01fc9e70b8e4fec5b34019898614b400c89e7007e120c0504019803200d432283bb112100fe261852d05be2da44f38681043646b40c485c726aa15748f98789089e02340f3403984aa0c0a01ac019054d00c61d593eb227e1142017c0dd286a1e94a6083090d4e3c8c5a8402d99b601ca012c5b70185006610c821f1431003e7de85bc8007003c8c08b5f004a3084007828100060a8c00c82a101ce01d4094819500623f9a012c00326922a440168025184d00b62a3897d13ba3092012c97d04aa00b427081a1004a003a016cc230db6003e614800f0032001a013d1ad0f121d3c4f992d6801f003c6148019027d003e610802f006a30a48d687890ec248140168027148632c40e1828901d2018c560800f195d00d661491ad0f1600b42df856b28724bdc52082950e2e0ed4a678c5a801f09c4007402f984200b4614802f1656255cae589d6805f30840018b2d002627c4a3e402d8b1e30a2013c52f000500669a4800380de460403780cb005e000c0378039007e00d401685c122d2009c00c8967127a266c2a58990803300640138039007e01bc001803522d200bc0168b5f0096049c50f8a3b02ba34ec0548a2d293e290a016c02d157500d6013802f0032012401a899d147a2e2c0988c570432170c07590f2806b) (ReplayFast.packedGroup 6 0x2742e182b102c34d24032414f88ba110c0a7815f813201ec01685c300ad053e098845b08ba056c03a81f309fe0ac40a7415b80a60566149808481c703ec0ac80e300a603ec016808500e6042c53e8387011a53fc04b40e380a6021409585c108860324071816082b312bc2e0813108b6117404c807500a60e6423285cf0eca08d40a74157819a43ca0aad3490075053e9a48096829b01ec042821f005904362ab807a80230434008414b801604bc1e640598642016205ac321016902be19080ae82930c841824051865601420a2c32d00a105061988050827f0ccc028413b866a014209bc41908f9045e20c81168237106408d40038876000a099c441000504c622b8002825f1154001412b88a6000a094c3ab0005022e2ff8002804b00944d7402f98aa00ba012c5b3004900ae191802a80bb112c02e402b811600aa077c59f0849030e06180ee824f062401640c38ab2030a092c0e9019104660428075132201ca08acc0516b6264400c41118222000a089c7ab0c39043e11a85d305261d2c3bf91f12b4a058436991fd08e611c40498259124e434a003c007187503fe003811481fb001c12340c9800e032207dc007187d03e60038a0681ef001c44c40ef800e240a075c0070b91039e00386cc81cb001c29440e3800e217a070c00714ad037e00386c081bb001c40840d7800e05da066c0071129030e00386328183001cafa40bd800e08a205dc007286d02de00387cc816b001c20a40af800e105a054c00718a5029e0038c9a8147001c59140a1800e2b9a04ec007173502660038c0e812f001c54e4095800e286a046c007183902160038b6a80f7001c6224075800e30ca039c00711d901be003891e80db001c4434065800e29e2031c007155901860038a2a80b7001c5254055800e27e2029c0071615012600389e2808f001c535403f800e2c6201dc007139500d600388c68063001c458402d800e261a013c0071471008e00389988043001c4a4401f800e242200dc0071325006600388fc802b001c621400b874a000a004c0910041001e00383b50016163c004800b000e006c00a8073019a0644441801924e2184415c4019802e4a1a004c00b0012006c00c80150b8e01cc37d81c10bda1e2438d804b000e3eac29f828b285a513c938862905b2008c95b8ab4802b4bdc00480190096007c8d693550f1248141458015211d007e00d800705460064005801f1602009c4f08b1700e6057c37d8b20804f002c00c8b01235a1e2400d80090096001c2df854d083a18a4285941301820b649cb80270ed6074ca9486fb1146420c4ea4027a35a1e1c870800308ca4b342a9907d03e9007e005801b0012001c14a801f083a18a44df8023a826142c2a691ad0f0e1b442e38681046a154c12c907d033a140a00fc295235a1e1c870801b0032002c52480731a621bec51b401b801200640258007001600b406681852676006c20e84df0a3205d400f91ad0f121e3c3c387610eba438401188e3004e15142e682950abe14d4ab78a1d259a18041a8846114c613c47068002804f012c0138e5714ce17340d081d12425009e9218a98804728540258f2f0b9a0a54582401f8b8e2c04a24801f197a04bc522401f9ade073a00dc04b0b7e46b43c4801b0e96163c00f8b01052a291c97b8a48803f46b43c7875d003e008c97b9447142d008e4e4802324862d02011ca1d1391007e12b801f167a31d44e4925914a5007eae58a148037163ca164009a692002c2c78019001246b43c4804b0b7e006ca16874a8037220c97b8fc48013001c005807304e2146400e8008800f006400580070a7e007c0668191007e01cc0139354800f002c2c78073000e184c22180230a3200c400d9354806346b42aa85c70c35008e00584430b1e50b49aa801f8016006e2c7877c800f0594005858f0032006c03980cd0322001c5128196803717a4316942d0c2e17fc438812b26a90066005800d0b8e08fc00c8031003650b401a82c100463b0200dc031003208fc005802d00e6508400385c7001a006c00f942d006b089458f40318b8e00b4005823f003200c4006942d163e3f142e3802d001608fc00c8031001a50b458f87750922220a018c0cd032200fc039800d0d7621bc74f95cb1e9d007e437888928623a7a00cc58f001700d400f800b0062156400c93d9026d00d600f800b006200641da88aa803f002c018801913b600ec00f800b006200b40249355005a00c4005801f0076011c00c8131089e248c43f95cb006a2492024c0470032288c63693552b9604c401a8c6e808f012c00c89db26a900ee00593d8806b1d64039401f801600c400c89db27b207047d5801918c5002e0058019186d002e00592f7003230e2005c00b0062153c00f841d000e0e2411780612641007e0058047001600640398389006a2c0a005c01918560124018800b000e245c15b400b80a601242b5801f038200ec005401fa6fa000c1d591ad0f0e43848b1846127d9002e8d687930de21e443a4801900162c74a918b5c80170194226801908ce18046d59513092a15840ad881f0016007a029c0490a9e46b43c7875d006200b400c8053083a001c44b822f143a248428980612a55014e01893c5003200c402491ad0f0e4384454805326aa03fc77440538032570438381b31e9a22fa024c04900624bdc00c91ad124a))) (q (q (ReplayFast.packedGroup 6 0x409c810901f204a03e46818e5f0056068454d92f1152900c609580f0805f111c2248862805b4eb44bd4027800e006403e402580420064150402380023fbc01192cf1bb9008e01181b51bca03e46ef40239fd603e47f84021a302001a00fc7a7204100766ed9027028a04fc810831b203d006e07c90288033437c0034017827a001a009c00704a6035400985dd0dfa184412585bb0b7208ec09b83f30e3202ac26e8315009d004e00580e9000a0a849878013205200562378465132d004e38f82051bb63dec0db8fe68017002c207400d8196001a005c281000d00260968918800f00240038109000e005400680750012004400584670119002e0038015001a002c0048011011e5324034861d0f661ec43788749024a001c00a800d0016004c07380c3001201a400882a9013a1e0424b4015802e038400980cd0029005e0038009002608c4066808f01a50056005801301ce030c8798084800f001c005c02f0011001e02980070016004c0048011010a02340398a7d003a01d40648756800f005400980eb01be030c00b80070b82002400893ad014e028c02b8022802f002406c814a802b004c042400b802a005c00980850186030400385c1280e004c07380090022008c06180070b82501c0098009275a002c06c932f01f9005e060801301ce030c00385c10012004402a802700da17444c891f109fa016a00ac0c10026039c06180070b8200540ab8054802b01ec06185c1002648040424013876a0026009800929fe558444680b901fd002604b8017005a026402985d3003e006400a802501ae001c0fc86d3046a09640cf80bb09fe491c12d809f04ba1eac8ad8153273e157438b8751010612cc04a81f90d62086c0c4926b037e44cc1708008802f006c07d801301d223ec13e8017049643c439381208037007c2ad8053003e006400a85cf00364c6401d8063052a170c477401b80a6006400a80bb0042006c14a803c804b004c00a80410cfa034415c819900f2069200cc0c30026139c0254015802a007c04c80130062556c0ca8007031a061470c80e90aae12c42cb92d70e9a438401a804b00a64ee4142861f00321184012808c806b007c2ab80130062556c0ca80070176061496b874f0ee615dc10b82768063025c00f8031032a001c0c285d323da0052018c097003e00fc01a801309ce00c405d80c300e656ac02940358062011c02580130176014cad58034808f007c01fc56b021a005201ac67d00e500c62e18098803f01ec00f81130025007e13e80128033170c1cb85d10c81004e04280530026030c00c4013a692014c04280970032012c149801301a23af408394f7240a1ba40a682a68033004c05d815e8027014c00c9349003200140188013007e13fc003854f0176030c075874b0dd21eac0238035241a085c9d6801f009201bcae7827301f6047c07640498ffe368428980e2808f004c01f84ff0062006407580bb0186176402394ff0151011e2ec810b0f321c84348877f0e62001401f8007039a0e645408233026a06f409c8d7f010e0b84038865f0e5602ba00cc013007e00c402380eb09fe02ec00381cd0092018c1fa801880930e6404b80c3046a0fd42e98035016e43bc258810e808f004c018803f09fe02ec0238049013a01940ac82b0809302ec0a7807501a2050c08380ee808f0a8498e95dd031500c6009803f09fe001c05d801d009600c45ad8293022a1dfc0a791fd269203441e28062807f153c03340318b86004c00e804b017600c417082dd02b21d2c01f86e9010a01d4a918126807f02143bf91fd0e961eac369801d21e61e840498075005a025c2e982352a5a456ca7b825b033e11ac98b4031802a004c00e804b02b2446200ec08b0c4e04ac91e4013810a02ec00980e70186007427f802d012a1d2c3748a7f00a5007604c8013005a02ec018800d0186039c2e186090dc6011c03280050a320194002809d00ba09cc00e8b5c8063003406180e70b861d2c37480310092016ca91806c8063030c3a586e914fe483c018815d1601004e05d814f01ba00fc030854d001a004c026804b13e242240cb866701ee041c07285c3157e491c580406189fe02ec01f80dd005a02f43a586090dd21b8c02394410129011e05080550512005201fc047005a170c27f8061007e2d6c031854d009a08e48448015030a05ea023c0dd008e02f6016804b001a02540428053000e033c00a4047817a4d2402340bd81761d2c3748155005a29fc0b040bb817a02ea07bc1110ccd02f629f80bd00ce03da093d34900e504662378c1681cb166460240838992049c04a401181960394003808301d217048a98eeb0232039406580df00220302072c0d90dae03640ad80cb0106494c09780e5071603a406682312029056e06c815a825f0364097815b90f6134c0f5412f81060364929854d1b3a184c1c69114822718a415a408380d2036404181130a2604ba041c0cb22a6020c0ad83b501cd056e06591530186001c07d84af0106030476f83a305b255c2089c0d90226032c1d194c1018636bc16c8db1010603841da80e7025e001c44580fa825f36743078daf05de0e8c1898efd08a1044e6ce812f01960e8c6d78db124a60ce428f8137273903be2228465052603bc874859d0225053e0ad845b02621174221805302c6053c04c802d012a170ca03416396b6) (ReplayFast.packedGroup 5 0x3449589ad22c202e40098151130a0074a7f89810a8e00444c888630e3a2192005c007000600740a8823100262614006801728e602e471294ff00163cfc795800f043a0e8200ac00700d6000a009c007000605444c280170026269c002892f030a558ca5489a88027001c00b8003003a25a40a88985000a07dc0ff8231127e03d40258d69240100464b6956312d5003e5ad8b5d07fe25a2005c00b0e3a2d345ae400b96b605744314003800e000c8c082a08013005c110871d0f19000e0019027000e002c0078103126a18fa001c007002e000c79c8009011617f4a5490270026177409480112aaa04140008d2501aa00541c8893a802b005c48c80771d01004e004801708fe40a4246801307b20f5c75f90211aee02c4ac181328027305c5588c8b2632265a008c00700be409c06580170bba55d40948341221e0d1c1fc893b203e03cc60283bf1d21000e00380090116005c06894eb232604c42dd85af0b7208f4001902908fe55d437e8621204e003c008879b068e547c16b92cb02850046003801708fe1bf43109027001e0f540688e9129d6376c080802907da4084008839120490046003837b06d2024412180592a3a193c15d919d0291003e00b800b0726376c09d90248007001c8c985b90b5e16ec004813129d6022c00b84610072000c059901f001e52a401b800b0726376c0a09024801f0344748803308c204740078d772b063afc04d80bf2306408433f9300801f001c8c985af0b760344748811d07aa409c1f983bf018a450411680b48013001c00b81370022004c0128d7d2052007c00a85dd2aea1bf4309902700120344a759193134616e411e83f302361c640074009803e009400b81372052004c08b8f3900123c0a00fc01300fd002600b9027091a0022009c0070042032c00b94a9006e002c00983930542376c812814100a2407c00f902a802b00540d081188023001c013914d0bba004400b81372aea1bf43058613054240a4813802b01a253ac8c989a30b7208f41f9811b0f4e003e3cd8147203e376c007830f027d00ae00390271af61bf4310860b002e0044025914d1e7212340ed8ac514ea480410f8643138e3f9c561811f024608241028fed2821009e00b813701b640a4012c0210541007613c80068033001c47b8004802f001c010801926961e142ed801700160a8400e4017800e4d2c01880070042449c0138349068e0d0428d85fd0f0a16bc8c985ab0b5a032c9a58017135a00bca638025094611842d3812312f60b5c1ce8422804b531c01789ad10b200b200bc007224e009c1a483470682009428d85fd0032005c3c285db267616bc8c984830002)) (q (ReplayFast.packedGroup 3 0x2c00181510002005460b80190422409c1ff800f18e90006003800300d6001c00182390bbe09a413680010026002c0068151182e08541039473017203cc00480ac80330064001401f800e138400181510ad2004c00582390bbe007c86e860b28e6522c012826d04d200040798089036a081c0104025800e138400181510ad2084494140219fce3fd47f582110149007e003800300260034002801711ee001c0a8801d125e4d240c294730172007c45e83d0803f324463785ef1a75004ea7f80028023190cab18b94801f00745ad864318d6020458a400b800e000c11c9193000e000c00294a9000e002c001892f030a) (q (ReplayFast.packedGroup 2 0x2c10890272042407c23f801a8017001c00185df001e08e4000818d21ba182c0099473018e4724a4580090016005c136826901e611fc10380228003001c0078003001a0064a398045269200240c280170096002c00e81510cd20004008891d1972010c524400f9a1a000a004c007003e004c00b800d0096) (ReplayFast.packedGroup 1 0x70502001c00180052952001c00780090026000c11c85df002e43743059473018e00040c6948b2392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30798 : (runProg 6 (evenMask 217) (s30798,get4 s30798 0) p30798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4371 u93 93),Z7705,(R u1 Z3 1)⟩,⟨(R Z1128 u94 94),Z5251,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2244,(R (R Z5708 u38 38) u102 102),Z2244,Z2244⟩,⟨(R u62 Z3190 62),(R Z6865 u108 108),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4932,Z7797,(R u7 Z315 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5446,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z5792 u117 117),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3425,(R Z7059 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5022,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1773,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1773,Z1773⟩,⟨Z2661,(R Z6112 u80 80),Z2661,Z2661⟩,⟨Z3649,(R Z7349 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u38 38),Z5620,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2913,(R Z6552 u28 28),Z2913,Z2913⟩,⟨Z3837,Z7547,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4447,(R (R Z7734 u28 28) u31 31),(R u65 Z33 65)⟩,⟨(R Z1203 u23 23),Z5270,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2310,(R (R Z5726 u38 38) u102 102),Z2310,Z2310⟩,⟨(R u126 Z3301 126),(R Z6891 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4969 u93 93),(R Z7823 u108 108),(R u1 Z402 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5465,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2501 u108 108),Z5820,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3489,(R Z7165 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨Z1818,(R Z5556 u93 93),Z1818,Z1818⟩,⟨(R Z2715 u84 84),Z6248,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3713,Z7389,Z3713,Z3713⟩⟩,⟨⟨Z926,(R (R Z5168 u84 84) u117 117),Z926,Z926⟩,⟨Z2105,Z5641,Z2105,Z2105⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R Z7594 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4623,(R (R Z7752 u28 28) u52 52),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z5288 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2347,(R (R (R Z5747 u38 38) u102 102) u117 117),Z2347,Z2347⟩,⟨Z3327,(R (R Z6937 u31 31) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z462 u12 12),Z4986,(R Z7848 u52 52),(R Z462 u12 12)⟩,⟨(R u1 Z1668 1),Z5485,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),Z5845,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3525,(R Z7250 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5067 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1854,(R (R Z5581 u93 93) u117 117),Z1854,Z1854⟩,⟨(R u62 Z2774 62),(R Z6328 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3756,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3756,Z3756⟩⟩,⟨⟨Z1023,Z5212,Z1023,Z1023⟩,⟨Z2157,Z5666,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6801,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4087,(R Z7633 u28 28),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z7773 u31 31),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1373,(R Z5421 u93 93),Z1373,Z1373⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3376,(R Z6994 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,(R (R Z5004 u38 38) u102 102),Z493,Z493⟩,⟨Z1732,(R Z5515 u93 93),Z1732,Z1732⟩,⟨Z2613,Z5980,Z2613,Z2613⟩,⟨Z3595,(R Z7299 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5116 u38 38) u84 84) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R Z5601 u38 38) u102 102),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u63 Z2839 63),Z6468,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3803,(R (R Z7485 u80 80) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z1099,(R Z5232 u93 93),Z1099,Z1099⟩,⟨Z2210,Z5685,Z2210,Z2210⟩,⟨(R u121 Z3058 121),(R Z6843 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4183 u84 84),(R Z7678 u108 108),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4407 u93 93) u117 117),Z7713,(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5256,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2250,(R (R Z5712 u38 38) u102 102),Z2250,Z2250⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6874 u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4952 u93 93),(R Z7801 u52 52),(R u7 Z337 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5451,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2458,(R Z5798 u117 117),Z2458,Z2458⟩,⟨Z3443,Z7084,Z3443,Z3443⟩⟩,⟨⟨Z605,Z5027,Z605,Z605⟩,⟨Z1789,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1789,Z1789⟩,⟨Z2665,(R Z6156 u108 108),Z2665,Z2665⟩,⟨Z3670,(R (R Z7360 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨Z877,(R Z5148 u84 84),Z877,Z877⟩,⟨Z2073,Z5625,Z2073,Z2073⟩,⟨Z2923,(R Z6565 u28 28),Z2923,Z2923⟩,⟨Z3859,(R Z7566 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4519 u38 38) u102 102),(R (R Z7738 u28 28) u31 31),(R u1 Z37 1)⟩,⟨(R u87 Z1210 87),Z5274,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2320 u61 61),(R (R Z5730 u38 38) u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3305 126),Z6895,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4973 u93 93),(R (R Z7828 u52 52) u108 108),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5469 u117 117),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2505 u80 80) u108 108),Z5825,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3503,(R Z7179 u31 31),Z3503,Z3503⟩⟩,⟨⟨Z663,(R Z5047 u117 117),Z663,Z663⟩,⟨Z1823,(R Z5561 u93 93),Z1823,Z1823⟩,⟨Z2722,Z6264,Z2722,Z2722⟩,⟨Z3725,(R (R Z7421 u52 52) u80 80),Z3725,Z3725⟩⟩,⟨⟨(R Z943 u23 23),(R Z5173 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2119 121),(R (R Z5653 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3881,(R Z7599 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4659 u117 117),(R (R Z7759 u28 28) u108 108),(R u65 Z71 65)⟩,⟨(R u90 Z1328 90),Z5295,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2358 62),Z5754,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,(R Z6957 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4991 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1694 65),(R Z5495 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u52 52),(R Z5853 u117 117),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3534,(R Z7260 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5071 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1863,Z5588,Z1863,Z1863⟩,⟨(R u62 Z2787 62),(R Z6368 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3762,(R (R Z7456 u31 31) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R Z1049 u23 23),Z5219,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2180,Z5670,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4107 u117 117),(R (R Z7643 u28 28) u31 31),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4914 u84 84),(R Z7779 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1389,(R Z5428 u93 93),Z1389,Z1389⟩,⟨Z2408,Z5772,Z2408,Z2408⟩,⟨Z3384,(R (R Z6999 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5008 u38 38) u102 102) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1741,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1741,Z1741⟩,⟨(R Z2637 u52 52),(R Z5996 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,(R Z7304 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z5120 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R (R Z5605 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6493 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3809,Z7494,Z3809,Z3809⟩⟩,⟨⟨Z1103,Z5237,Z1103,Z1103⟩,⟨Z2230,Z5690,Z2230,Z2230⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩,⟨(R (R Z4211 u38 38) u102 102),(R Z7689 u28 28),(R (R Z4211 u38 38) u102 102),(R (R Z4211 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4423,(R Z7723 u108 108),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5261 u38 38) u102 102),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2259,(R (R Z5717 u38 38) u102 102),Z2259,Z2259⟩,⟨(R u126 Z3201 126),(R Z6883 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4956,(R Z7810 u52 52),(R u7 Z341 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5456 u38 38) u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2467,Z5804,Z2467,Z2467⟩,⟨Z3456,(R (R Z7128 u28 28) u31 31),Z3456,Z3456⟩⟩,⟨⟨Z632,(R Z5032 u117 117),Z632,Z632⟩,⟨Z1794,(R Z5544 u93 93),Z1794,Z1794⟩,⟨Z2697,Z6184,Z2697,Z2697⟩,⟨Z3692,(R Z7367 u31 31),Z3692,Z3692⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5153 u84 84) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5629,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2928,(R Z6577 u31 31),Z2928,Z2928⟩,⟨Z3863,Z7581,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4537 u38 38) u102 102) u117 117),(R Z7743 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5279,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2332,(R (R Z5735 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3318,(R Z6899 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R Z4977 u93 93),(R Z7833 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5474,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2512 57),(R Z5832 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R Z7195 u80 80),Z3509,Z3509⟩⟩,⟨⟨Z669,(R (R Z5059 u84 84) u93 93),Z669,Z669⟩,⟨Z1831,(R Z5566 u93 93),Z1831,Z1831⟩,⟨Z2735,Z6284,Z2735,Z2735⟩,⟨Z3733,(R Z7437 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z971,(R Z5185 u84 84),Z971,Z971⟩,⟨(R u121 Z2126 121),(R (R Z5657 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3885,Z7612,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4683,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5303 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2370 u38 38),Z5758,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4995,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u65 Z1701 65),(R Z5504 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R Z5864 u117 117),Z2596,Z2596⟩,⟨Z3572,(R Z7264 u31 31),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R Z5100 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z6412 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3778,(R Z7461 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z1078,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1078,Z1078⟩,⟨(R Z2187 u122 122),(R Z5676 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6829 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4121 u84 84),(R Z7649 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4923 u93 93),(R Z7784 u31 31),(R Z270 u38 38)⟩,⟨(R u90 Z1421 90),Z5433,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2415 63),Z5777,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3390,(R (R Z7007 u31 31) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5013,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1754,(R Z5525 u93 93),Z1754,Z1754⟩,⟨Z2646,(R Z6024 u52 52),Z2646,Z2646⟩,⟨Z3619,Z7336,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z828 1),(R Z5125 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1992 7),Z5610,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6508,Z2888,Z2888⟩,⟨Z3826,(R Z7512 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z1114,Z5241,Z1114,Z1114⟩,⟨Z2235,Z5695,Z2235,Z2235⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6852 u31 31) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨Z4247,(R Z7694 u28 28),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4435,(R (R Z7728 u52 52) u108 108),(R u65 Z22 65)⟩,⟨Z1193,(R (R Z5265 u38 38) u102 102),Z1193,Z1193⟩,⟨Z2295,(R (R (R Z5721 u38 38) u102 102) u117 117),Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6887,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4961,(R Z7819 u108 108),Z387⟩,⟨(R u62 Z1515 62),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2478 u64 64),(R Z5812 u117 117),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3471,(R Z7139 u31 31),Z3471,Z3471⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5037,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5549 u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2704,Z6212,Z2704,Z2704⟩,⟨Z3707,Z7378,Z3707,Z3707⟩⟩,⟨⟨(R u90 Z910 90),(R Z5163 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2089 57),(R Z5634 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),(R Z6592 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3873,(R Z7590 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4547 u38 38) u102 102),(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5283,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2342,(R (R Z5740 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨Z440,Z4982,(R Z7842 u52 52),Z440⟩,⟨(R (R Z1658 u80 80) u94 94),Z5481,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),Z5840,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7237,Z3519,Z3519⟩⟩,⟨⟨Z677,(R Z5063 u84 84),Z677,Z677⟩,⟨Z1847,(R Z5575 u93 93),Z1847,Z1847⟩,⟨(R Z2743 u61 61),(R Z6304 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3741,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3741,Z3741⟩⟩,⟨⟨(R Z991 u28 28),(R Z5208 u93 93),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2141,(R (R Z5661 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u121 Z2962 121),Z6772,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4063,(R Z7621 u52 52),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4904 u84 84),(R (R Z7768 u28 28) u52 52),(R Z163 u12 12)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5310,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2386 126),Z5763,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,(R Z6980 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4999,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1712,(R Z5511 u93 93),Z1712,Z1712⟩,⟨(R Z2608 u122 122),Z5956,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3589,(R (R Z7288 u52 52) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z772,(R (R Z5109 u84 84) u93 93),Z772,Z772⟩,⟨(R Z1895 u38 38),Z5596,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2828,(R Z6436 u108 108),Z2828,Z2828⟩,⟨Z3784,(R (R Z7472 u52 52) u80 80),Z3784,Z3784⟩⟩,⟨⟨Z1088,(R Z5228 u93 93),Z1088,Z1088⟩,⟨Z2196,Z5681,Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R Z6835 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4151 u84 84),(R (R Z7656 u31 31) u108 108),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4927,(R (R Z7791 u31 31) u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1427,Z5441,Z1427,Z1427⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5783 u117 117),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3417,(R (R Z7032 u52 52) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z586 76),(R Z5017 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1761 u102 102),(R Z5530 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2655,Z6048,Z2655,Z2655⟩,⟨Z3642,Z7340,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),Z5615,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6532,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3830,(R Z7520 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R Z1123 u94 94),Z5245,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2239 u108 108),Z5700,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6859 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,⟨Z4339,(R Z7698 u31 31),Z4339,Z4339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7707,(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5252,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2245,(R (R Z5709 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u62 Z3191 62),Z6866,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4933 u117 117),Z7798,(R (R u7 Z317 7) u23 23)⟩,⟨(R u76 Z1439 76),Z5447,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,Z5794,Z2454,Z2454⟩,⟨Z3427,(R Z7064 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5024,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1779,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1779,Z1779⟩,⟨Z2662,Z6120,Z2662,Z2662⟩,⟨Z3651,(R (R Z7353 u28 28) u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u38 38),(R Z5621 u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2916,(R (R Z6553 u28 28) u108 108),Z2916,Z2916⟩,⟨Z3839,(R Z7548 u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4455 u117 117),(R (R Z7735 u28 28) u31 31),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1205 u23 23),Z5271,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2316 u61 61),(R (R Z5727 u38 38) u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3302 126),(R Z6892 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4970 u93 93),Z7824,(R u1 Z405 1)⟩,⟨Z1606,Z5466,Z1606,Z1606⟩,⟨(R (R Z2502 u80 80) u108 108),Z5821,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3498,(R (R Z7168 u52 52) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z656,(R Z5043 u117 117),Z656,Z656⟩,⟨Z1819,(R Z5557 u93 93),Z1819,Z1819⟩,⟨(R Z2716 u84 84),Z6252,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3716,(R Z7394 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R Z938 u23 23),(R Z5169 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2112 121),(R Z5643 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z6636,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,(R (R Z7595 u28 28) u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4635 u117 117),(R Z7753 u28 28),(R u65 Z68 65)⟩,⟨(R u90 Z1316 90),Z5289,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2348,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2348,Z2348⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4987 u117 117),(R Z7850 u108 108),(R (R Z464 u12 12) u26 26)⟩,⟨(R u1 Z1672 1),Z5489,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5847 u117 117),Z2560,Z2560⟩,⟨Z3528,(R Z7252 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5068 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1856,(R (R Z5582 u93 93) u117 117),Z1856,Z1856⟩,⟨(R u62 Z2777 62),(R Z6340 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3757,(R (R Z7452 u28 28) u80 80),Z3757,Z3757⟩⟩,⟨⟨Z1032,Z5213,Z1032,Z1032⟩,⟨Z2159,Z5667,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6802 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4091,Z7636,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4911 u84 84),(R (R Z7774 u31 31) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R Z5422 u93 93),Z1375,Z1375⟩,⟨Z2402,Z5769,Z2402,Z2402⟩,⟨Z3378,(R Z6995 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z505,(R (R Z5005 u38 38) u102 102),Z505,Z505⟩,⟨(R Z1734 u38 38),(R (R Z5517 u93 93) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,Z5984,Z2632,Z2632⟩,⟨Z3596,(R Z7300 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z782,(R Z5117 u84 84),Z782,Z782⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R Z5602 u38 38) u102 102),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u63 Z2842 63),Z6472,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3805,(R Z7487 u80 80),Z3805,Z3805⟩⟩,⟨⟨Z1100,(R Z5233 u93 93),Z1100,Z1100⟩,⟨Z2212,Z5687,Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R (R Z6844 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4195,(R Z7680 u52 52),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4411 u93 93),(R Z7714 u108 108),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5258 u38 38) u102 102),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2253,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2253,Z2253⟩,⟨(R u126 Z3195 126),(R Z6876 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4953,(R Z7806 u52 52),(R u7 Z338 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5452,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2459,Z5799,Z2459,Z2459⟩,⟨Z3445,(R Z7097 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨Z1790,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1790,Z1790⟩,⟨Z2693,Z6160,Z2693,Z2693⟩,⟨Z3689,(R Z7361 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z885 u26 26),(R Z5149 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5626,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2925,(R Z6568 u28 28),Z2925,Z2925⟩,⟨Z3860,(R Z7568 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4523 u38 38) u102 102),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u1 Z38 1)⟩,⟨(R u87 Z1212 87),Z5275,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2321 u61 61),(R (R Z5732 u38 38) u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3306 126),Z6896,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4974 u93 93),(R Z7829 u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5470,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R Z2506 u80 80) u108 108),Z5826,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3505,Z7183,Z3505,Z3505⟩⟩,⟨⟨Z664,Z5048,Z664,Z664⟩,⟨Z1825,(R (R Z5562 u93 93) u117 117),Z1825,Z1825⟩,⟨Z2723,Z6268,Z2723,Z2723⟩,⟨Z3727,(R (R Z7434 u28 28) u80 80),Z3727,Z3727⟩⟩,⟨⟨Z958,(R Z5176 u84 84),Z958,Z958⟩,⟨(R u121 Z2121 121),(R (R Z5654 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3882,(R Z7604 u31 31),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z87,Z4663,(R (R Z7761 u28 28) u52 52),Z87⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5296,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),Z5755,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z472 90),Z4992,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1695 65),Z5496,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u52 52),Z5854,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3545,(R (R Z7261 u31 31) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R Z5089 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1865 u108 108),Z5589,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2790 62),Z6404,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R (R (R Z7457 u31 31) u80 80) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5220,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5672,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z3021 57),Z6813,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4111,(R Z7645 u28 28),Z4111,Z4111⟩⟩⟩,⟨⟨⟨Z247,(R Z4918 u84 84),(R (R Z7780 u31 31) u52 52),Z247⟩,⟨Z1390,(R Z5429 u93 93),Z1390,Z1390⟩,⟨(R u63 Z2409 63),Z5774,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3385,(R Z7000 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5009 u38 38) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1746,(R Z5522 u93 93),Z1746,Z1746⟩,⟨Z2642,Z6004,Z2642,Z2642⟩,⟨Z3616,(R Z7306 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R (R Z5606 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,(R Z6496 u28 28),Z2878,Z2878⟩,⟨Z3823,(R Z7497 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1105,Z5238,Z1105,Z1105⟩,⟨Z2232,Z5691,Z2232,Z2232⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6848 u31 31),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨Z4219,(R Z7690 u28 28),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4425 u38 38) u102 102),Z7724,(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5262 u38 38) u102 102),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2264 u12 12),(R (R Z5718 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3202 126),Z6884,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4958,(R (R Z7813 u52 52) u108 108),(R u7 Z342 7)⟩,⟨(R u62 Z1504 62),(R (R Z5457 u38 38) u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2472,(R Z5807 u117 117),Z2472,Z2472⟩,⟨Z3458,(R Z7132 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5033,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1799,(R Z5545 u93 93),Z1799,Z1799⟩,⟨Z2698,Z6188,Z2698,Z2698⟩,⟨Z3694,(R (R Z7368 u31 31) u52 52),Z3694,Z3694⟩⟩,⟨⟨(R u90 Z907 90),(R Z5155 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5630,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2929,(R Z6580 u31 31),Z2929,Z2929⟩,⟨Z3864,(R Z7584 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R (R Z7744 u28 28) u108 108),(R u1 Z44 1)⟩,⟨Z1235,Z5280,Z1235,Z1235⟩,⟨Z2334,(R (R Z5736 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4979,(R Z7837 u108 108),(R u65 Z430 65)⟩,⟨(R Z1654 u94 94),Z5476,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2515 57),(R Z5833 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,(R Z7199 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z673,(R Z5060 u84 84),Z673,Z673⟩,⟨Z1833,(R Z5570 u93 93),Z1833,Z1833⟩,⟨Z2738,(R Z6288 u52 52),Z2738,Z2738⟩,⟨Z3735,(R (R Z7440 u80 80) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z973,(R (R Z5187 u84 84) u117 117),Z973,Z973⟩,⟨(R u121 Z2128 121),(R (R Z5658 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),Z6713,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3886,Z7613,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4687,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5304,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z5759,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R Z6973 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),Z4996,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1703 65),Z5506,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z5866,Z2602,Z2602⟩,⟨Z3574,Z7275,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5102 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,Z5593,Z1885,Z1885⟩,⟨Z2825,(R Z6416 u31 31),Z2825,Z2825⟩,⟨Z3780,(R Z7463 u80 80),Z3780,Z3780⟩⟩,⟨⟨Z1079,(R Z5225 u93 93),Z1079,Z1079⟩,⟨(R (R Z2188 u108 108) u122 122),Z5677,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6831,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4123 u84 84),(R (R Z7650 u28 28) u52 52),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z290,Z4924,(R (R Z7787 u31 31) u108 108),Z290⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5435,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2417 63),(R Z5779 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3412,(R Z7008 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z574 76),Z5014,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1758,(R Z5526 u93 93),Z1758,Z1758⟩,⟨Z2647,Z6032,Z2647,Z2647⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z5611,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2894,Z6512,Z2894,Z2894⟩,⟨Z3827,(R Z7513 u31 31),Z3827,Z3827⟩⟩,⟨⟨Z1115,Z5242,Z1115,Z1115⟩,⟨(R Z2236 u108 108),Z5696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,(R (R Z6854 u31 31) u52 52),Z3115,Z3115⟩,⟨Z4319,(R (R Z7695 u28 28) u52 52),Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4439,(R Z7729 u108 108),(R u65 Z23 65)⟩,⟨Z1195,(R (R Z5266 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2299,(R (R Z5722 u38 38) u102 102),Z2299,Z2299⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6888,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4966 u93 93),Z7820,(R u1 Z389 1)⟩,⟨(R u62 Z1516 62),(R (R Z5461 u38 38) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2480 u64 64),Z5814,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,(R Z7140 u31 31),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5038 u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R Z1815 u67 67),(R Z5552 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2706,Z6232,Z2706,Z2706⟩,⟨Z3708,Z7382,Z3708,Z3708⟩⟩,⟨⟨(R Z913 u84 84),(R Z5165 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2091 57),Z5636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2939 57),(R (R Z6593 u31 31) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3874,(R Z7591 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4575 u117 117),(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5285,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2344,(R (R Z5741 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3323,(R Z6923 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z447,Z4983,(R Z7843 u108 108),Z447⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z5841,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R Z7239 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z683,(R Z5064 u84 84),Z683,Z683⟩,⟨Z1848,(R (R Z5577 u93 93) u117 117),Z1848,Z1848⟩,⟨(R Z2744 u61 61),(R Z6308 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3742,(R (R Z7446 u28 28) u80 80),Z3742,Z3742⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5209,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2147,Z5663,Z2147,Z2147⟩,⟨(R u121 Z2963 121),(R Z6786 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4067 u93 93),(R Z7625 u52 52),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z164,(R Z4906 u84 84),(R Z7769 u31 31),Z164⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5418 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2390 126),(R Z5764 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R Z6988 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z483 90),Z5000,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1715,(R Z5512 u93 93),Z1715,Z1715⟩,⟨(R Z2610 u122 122),Z5968,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3591,Z7291,Z3591,Z3591⟩⟩,⟨⟨Z773,(R (R Z5110 u84 84) u93 93),Z773,Z773⟩,⟨Z1897,(R (R Z5598 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u63 Z2830 63),Z6440,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3787,(R (R Z7479 u80 80) u108 108),Z3787,Z3787⟩⟩,⟨⟨Z1092,(R Z5229 u93 93),Z1092,Z1092⟩,⟨Z2198,Z5682,Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R (R Z6839 u28 28) u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4159 u84 84),(R Z7665 u52 52),(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4928,(R (R (R Z7792 u31 31) u52 52) u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u76 Z1430 76),(R (R Z5443 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5784 u117 117),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3420,(R Z7036 u52 52),Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5018,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1762,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1762,Z1762⟩,⟨Z2658,Z6056,Z2658,Z2658⟩,⟨Z3644,(R Z7341 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z5617,Z2030,Z2030⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6533 u28 28) u31 31),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨Z3832,(R (R Z7522 u28 28) u31 31),Z3832,Z3832⟩⟩,⟨⟨(R Z1124 u94 94),(R (R Z5247 u38 38) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2240 u108 108),(R Z5702 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6861 u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,⟨Z4343,(R Z7700 u31 31),Z4343,Z4343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4391 u93 93),(R Z7708 u108 108),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5253,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2247,(R (R Z5710 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u62 Z3192 62),(R Z6867 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4934,(R Z7799 u108 108),(R u7 Z335 7)⟩,⟨Z1452,Z5448,Z1452,Z1452⟩,⟨Z2455,Z5796,Z2455,Z2455⟩,⟨Z3428,(R (R Z7073 u31 31) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z5025 u117 117),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1787,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1787,Z1787⟩,⟨Z2663,Z6124,Z2663,Z2663⟩,⟨Z3661,(R Z7356 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z864,(R (R (R Z5145 u38 38) u84 84) u102 102),Z864,Z864⟩,⟨(R Z2054 u38 38),Z5622,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2917,(R (R Z6556 u28 28) u108 108),Z2917,Z2917⟩,⟨Z3854,(R Z7557 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,Z4459,(R (R Z7736 u28 28) u31 31),Z35⟩,⟨(R Z1206 u23 23),Z5272,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R Z2318 u61 61),(R (R (R Z5728 u38 38) u102 102) u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3303 126),Z6893,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4971 u93 93),(R Z7825 u52 52),(R u65 Z415 65)⟩,⟨Z1620,Z5467,Z1620,Z1620⟩,⟨(R (R Z2503 u80 80) u108 108),Z5823,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3500,(R Z7172 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z657,Z5044,Z657,Z657⟩,⟨Z1820,(R Z5559 u93 93),Z1820,Z1820⟩,⟨(R Z2717 u84 84),(R Z6256 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3719,(R (R Z7413 u28 28) u80 80),Z3719,Z3719⟩⟩,⟨⟨(R Z940 u23 23),(R Z5170 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2115 121),(R Z5648 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z6652,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3879,(R Z7596 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4643,(R Z7756 u28 28),(R u65 Z69 65)⟩,⟨(R u90 Z1317 90),Z5293,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2351 62),(R (R Z5750 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R (R Z6942 u80 80) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4988,(R (R Z7851 u52 52) u108 108),(R (R Z466 u12 12) u26 26)⟩,⟨(R u65 Z1689 65),Z5491,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2566,(R Z5848 u117 117),Z2566,Z2566⟩,⟨Z3531,(R (R Z7255 u28 28) u52 52),Z3531,Z3531⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5069 u84 84) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1857,(R Z5584 u93 93),Z1857,Z1857⟩,⟨(R u62 Z2781 62),Z6356,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3759,(R (R Z7453 u31 31) u80 80),Z3759,Z3759⟩⟩,⟨⟨Z1041,Z5214,Z1041,Z1041⟩,⟨Z2161,(R Z5668 u117 117),Z2161,Z2161⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩,⟨Z4095,(R Z7639 u108 108),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4912 u84 84),(R Z7777 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1384,(R Z5423 u93 93),Z1384,Z1384⟩,⟨(R u63 Z2404 63),(R Z5770 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,(R Z6996 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5006 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1735 u38 38),(R Z5518 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2634 u52 52),Z5988,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,(R Z7302 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u12 12),(R Z5118 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5603 u38 38) u102 102),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R Z2848 u23 23),Z6484,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3806,(R (R Z7488 u52 52) u80 80),Z3806,Z3806⟩⟩,⟨⟨Z1101,Z5235,Z1101,Z1101⟩,⟨Z2213,Z5688,Z2213,Z2213⟩,⟨(R u121 Z3060 121),(R Z6845 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4199 u93 93),(R Z7685 u52 52),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4415 u93 93),Z7715,(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5259 u38 38) u102 102),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2254,(R (R Z5714 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u126 Z3197 126),(R Z6878 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4954,(R Z7808 u108 108),(R u7 Z339 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5454 u38 38) u102 102),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2461,Z5800,Z2461,Z2461⟩,⟨Z3451,(R Z7109 u31 31),Z3451,Z3451⟩⟩,⟨⟨Z615,Z5030,Z615,Z615⟩,⟨Z1791,(R Z5542 u93 93),Z1791,Z1791⟩,⟨Z2694,Z6172,Z2694,Z2694⟩,⟨Z3690,(R Z7364 u31 31),Z3690,Z3690⟩⟩,⟨⟨(R u90 Z895 90),(R Z5150 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5627,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2926,(R Z6572 u31 31),Z2926,Z2926⟩,⟨Z3861,(R Z7576 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4531 u38 38) u102 102),(R (R Z7740 u28 28) u31 31),(R u1 Z39 1)⟩,⟨(R u87 Z1217 87),Z5277,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2323,(R (R Z5733 u38 38) u102 102),Z2323,Z2323⟩,⟨(R Z3315 u127 127),(R Z6897 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4975 u93 93) u117 117),Z7831,(R u65 Z424 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5471,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,(R Z5828 u117 117),Z2507,Z2507⟩,⟨Z3506,Z7187,Z3506,Z3506⟩⟩,⟨⟨Z666,(R Z5051 u117 117),Z666,Z666⟩,⟨Z1827,(R Z5563 u93 93),Z1827,Z1827⟩,⟨Z2726,Z6272,Z2726,Z2726⟩,⟨Z3729,(R (R Z7435 u31 31) u80 80),Z3729,Z3729⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5179 u84 84) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 Z2123 121),(R (R Z5655 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),(R Z6676 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3883,Z7605,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4667,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5298,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),Z5756,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,(R Z6962 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z473,Z4993,Z473,Z473⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u52 52),(R Z5858 u117 117),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3547,(R Z7262 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z5095 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1866 u108 108),Z5590,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2809 126),Z6408,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3775,(R (R Z7458 u31 31) u80 80),Z3775,Z3775⟩⟩,⟨⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨(R (R Z2185 u108 108) u122 122),Z5673,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u57 Z3022 57),(R Z6814 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4113,(R Z7647 u28 28),Z4113,Z4113⟩⟩⟩,⟨⟨⟨Z268,(R Z4919 u84 84),(R Z7781 u31 31),Z268⟩,⟨Z1391,Z5431,Z1391,Z1391⟩,⟨(R u63 Z2411 63),(R Z5775 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3386,(R Z7002 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5010 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1752,(R Z5523 u93 93),Z1752,Z1752⟩,⟨Z2643,Z6008,Z2643,Z2643⟩,⟨Z3617,(R Z7322 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z819 1),(R Z5122 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1987 7),Z5608,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2881,(R Z6497 u31 31),Z2881,Z2881⟩,⟨Z3824,(R Z7508 u108 108),Z3824,Z3824⟩⟩,⟨⟨Z1108,Z5239,Z1108,Z1108⟩,⟨Z2233,Z5693,Z2233,Z2233⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6849 u31 31),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨Z4223,(R Z7692 u28 28),Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4427 u38 38) u102 102),(R Z7725 u52 52),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5263 u38 38) u102 102),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2266 u12 12),(R (R Z5719 u38 38) u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3207 126),Z6885,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4959,(R Z7817 u52 52),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),(R (R Z5458 u38 38) u102 102),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2475 u64 64),Z5809,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3469,(R (R Z7135 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5034,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1805,(R Z5546 u93 93),Z1805,Z1805⟩,⟨Z2700,Z6192,Z2700,Z2700⟩,⟨Z3696,Z7372,Z3696,Z3696⟩⟩,⟨⟨(R u90 Z908 90),(R Z5157 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨Z2930,(R Z6584 u31 31),Z2930,Z2930⟩,⟨Z3866,(R (R Z7588 u28 28) u31 31),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4541 u38 38) u102 102),(R (R Z7746 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),(R Z5281 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R (R Z5738 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4980 u38 38) u102 102),(R (R Z7838 u52 52) u108 108),(R u65 Z431 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5477 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u57 Z2518 57),Z5835,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z7217 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z675,(R Z5061 u84 84),Z675,Z675⟩,⟨Z1836,(R (R Z5573 u93 93) u117 117),Z1836,Z1836⟩,⟨(R Z2740 u61 61),Z6292,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3737,(R Z7441 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z976,(R (R Z5188 u84 84) u117 117),Z976,Z976⟩,⟨Z2131,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2131,Z2131⟩,⟨(R u121 Z2960 121),Z6724,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4051 u84 84),Z7615,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4711 u117 117),(R (R Z7766 u28 28) u52 52),Z141⟩,⟨Z1341,(R Z5307 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z5761,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4997,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1704 65),(R Z5509 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z5869 u117 117),Z2605,Z2605⟩,⟨Z3575,Z7284,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1893 u38 38),(R Z5594 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2826,Z6424,Z2826,Z2826⟩,⟨Z3782,(R Z7469 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z1080,(R Z5226 u93 93),Z1080,Z1080⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z6832,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7651 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4925,(R Z7788 u31 31),(R (R Z294 u69 69) u72 72)⟩,⟨(R u90 Z1424 90),Z5436,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2423,Z5780,Z2423,Z2423⟩,⟨Z3413,Z7009,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z575 76),Z5015,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1759 u102 102),(R Z5527 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2648,Z6040,Z2648,Z2648⟩,⟨Z3633,Z7338,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5134 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),Z5612,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6524,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z3828,Z7515,Z3828,Z3828⟩⟩,⟨⟨Z1118,(R Z5243 u117 117),Z1118,Z1118⟩,⟨(R Z2237 u108 108),(R Z5698 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6856,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,⟨(R (R Z4327 u38 38) u102 102),(R Z7696 u28 28),(R (R Z4327 u38 38) u102 102),(R (R Z4327 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4443,(R Z7732 u52 52),(R u65 Z31 65)⟩,⟨Z1197,Z5268,Z1197,Z1197⟩,⟨Z2302,(R (R Z5723 u38 38) u102 102),Z2302,Z2302⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6889,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4967 u93 93),(R Z7821 u52 52),(R u1 Z392 1)⟩,⟨(R u62 Z1520 62),(R (R Z5462 u38 38) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2482,Z5817,Z2482,Z2482⟩,⟨Z3473,(R (R Z7141 u31 31) u108 108),Z3473,Z3473⟩⟩,⟨⟨Z652,Z5039,Z652,Z652⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5553 u93 93),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2709,(R Z6236 u80 80),Z2709,Z2709⟩,⟨Z3710,Z7383,Z3710,Z3710⟩⟩,⟨⟨Z917,(R Z5166 u84 84),Z917,Z917⟩,⟨(R u57 Z2095 57),(R Z5639 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R (R Z6596 u31 31) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3875,(R Z7592 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4583,(R (R Z7750 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5286,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2345,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2345,Z2345⟩,⟨Z3324,Z6924,Z3324,Z3324⟩⟩,⟨⟨Z458,Z4984,(R (R Z7844 u52 52) u108 108),Z458⟩,⟨(R u1 Z1663 1),Z5483,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5843 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z7245,Z3522,Z3522⟩⟩,⟨⟨Z687,(R Z5065 u84 84),Z687,Z687⟩,⟨Z1850,(R Z5578 u93 93),Z1850,Z1850⟩,⟨(R Z2745 u61 61),(R (R Z6316 u31 31) u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3752,(R (R Z7448 u28 28) u80 80),Z3752,Z3752⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5210,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2149,Z5664,Z2149,Z2149⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6796 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4071,(R Z7627 u108 108),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4907 u84 84) u93 93),(R Z7771 u31 31),(R Z166 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5419 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),Z5765,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,(R Z6990 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z5002 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1720,(R Z5513 u93 93),Z1720,Z1720⟩,⟨(R Z2611 u122 122),(R Z5972 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3593,(R Z7296 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z774,(R (R (R Z5111 u84 84) u93 93) u117 117),Z774,Z774⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5599 u38 38) u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u63 Z2833 63),Z6452,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3789,(R Z7480 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z1097,(R Z5230 u93 93),Z1097,Z1097⟩,⟨Z2202,(R Z5683 u117 117),Z2202,Z2202⟩,⟨(R u121 Z3047 121),(R Z6840 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4163 u84 84),Z7668,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4929,(R (R Z7793 u31 31) u108 108),(R u7 Z302 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5444,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5786,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z5019,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R Z1764 u102 102),(R (R (R Z5533 u38 38) u93 93) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2659,(R Z6068 u31 31),Z2659,Z2659⟩,⟨Z3645,Z7342,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2036,Z5618,Z2036,Z2036⟩,⟨Z2910,(R (R Z6536 u28 28) u31 31),Z2910,Z2910⟩,⟨Z3833,(R (R Z7529 u28 28) u52 52),Z3833,Z3833⟩⟩,⟨⟨(R Z1126 u94 94),Z5248,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,(R Z5703 u117 117),Z2241,Z2241⟩,⟨(R (R Z3123 u108 108) u122 122),Z6863,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,⟨Z4347,(R (R Z7701 u31 31) u108 108),Z4347,Z4347⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4399 u93 93),Z7712,(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5254 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2248,(R (R Z5711 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u62 Z3193 62),Z6868,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4935,Z7800,(R u7 Z336 7)⟩,⟨Z1464,(R Z5450 u117 117),Z1464,Z1464⟩,⟨Z2456,Z5797,Z2456,Z2456⟩,⟨Z3430,(R (R Z7078 u80 80) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z599,Z5026,Z599,Z599⟩,⟨Z1788,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1788,Z1788⟩,⟨Z2664,(R Z6136 u31 31),Z2664,Z2664⟩,⟨Z3663,(R Z7357 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z868,(R (R (R Z5146 u38 38) u84 84) u102 102),Z868,Z868⟩,⟨Z2055,Z5623,Z2055,Z2055⟩,⟨Z2921,(R (R Z6564 u28 28) u52 52),Z2921,Z2921⟩,⟨Z3858,(R Z7561 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4463,(R (R (R Z7737 u28 28) u31 31) u108 108),(R u1 Z36 1)⟩,⟨(R Z1207 u23 23),(R Z5273 u117 117),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R Z2319 u61 61),(R (R Z5729 u38 38) u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3304 126),Z6894,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4972 u93 93),(R Z7827 u108 108),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5468,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2504 u80 80),(R Z5824 u117 117),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3501,Z7176,Z3501,Z3501⟩⟩,⟨⟨Z658,Z5045,Z658,Z658⟩,⟨Z1822,(R Z5560 u93 93),Z1822,Z1822⟩,⟨(R Z2718 u84 84),(R Z6260 u31 31),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3722,(R Z7416 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R Z942 u23 23),(R Z5172 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2117 121),Z5650,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6660 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3880,(R Z7598 u31 31),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4651,(R (R Z7757 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R u90 Z1322 90),(R Z5294 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2354 62),Z5753,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,(R Z6955 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4989,(R Z7852 u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u52 52),Z5850,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3533,(R Z7257 u31 31),Z3533,Z3533⟩⟩,⟨⟨(R Z703 u94 94),(R Z5070 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1860,(R (R Z5587 u38 38) u102 102),Z1860,Z1860⟩,⟨(R u62 Z2783 62),(R Z6364 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3760,(R (R Z7455 u31 31) u80 80),Z3760,Z3760⟩⟩,⟨⟨(R Z1046 u23 23),Z5215,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2162,Z5669,Z2162,Z2162⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6810,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4099,(R Z7641 u52 52),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4913 u84 84),(R (R Z7778 u31 31) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1386,(R (R Z5427 u93 93) u117 117),Z1386,Z1386⟩,⟨(R u63 Z2407 63),Z5771,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,(R (R Z6997 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5007 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1740,(R Z5519 u93 93),Z1740,Z1740⟩,⟨(R Z2635 u52 52),(R Z5992 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,(R (R Z7303 u80 80) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z811,(R Z5119 u84 84),Z811,Z811⟩,⟨(R u7 Z1981 7),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u87 Z2858 87),Z6492,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z3808,(R Z7491 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z1102,(R (R Z5236 u38 38) u102 102),Z1102,Z1102⟩,⟨Z2226,(R Z5689 u117 117),Z2226,Z2226⟩,⟨(R Z3069 u127 127),(R (R Z6846 u28 28) u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4203,(R (R Z7688 u28 28) u31 31),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4421,Z7717,(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5260 u38 38) u102 102),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2256,(R (R Z5715 u38 38) u102 102),Z2256,Z2256⟩,⟨(R u126 Z3198 126),(R (R Z6879 u52 52) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4955 u38 38) u102 102),Z7809,(R u7 Z340 7)⟩,⟨(R Z1472 u61 61),(R (R Z5455 u38 38) u102 102),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2463,(R Z5803 u117 117),Z2463,Z2463⟩,⟨Z3455,(R Z7119 u31 31),Z3455,Z3455⟩⟩,⟨⟨Z621,Z5031,Z621,Z621⟩,⟨Z1793,(R Z5543 u93 93),Z1793,Z1793⟩,⟨Z2695,(R Z6176 u80 80),Z2695,Z2695⟩,⟨Z3691,(R Z7365 u31 31),Z3691,Z3691⟩⟩,⟨⟨Z897,(R Z5151 u84 84),Z897,Z897⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5628 u117 117),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2927,(R Z6576 u31 31),Z2927,Z2927⟩,⟨Z3862,(R Z7578 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4535 u38 38) u102 102),(R Z7741 u28 28),(R u1 Z40 1)⟩,⟨Z1223,Z5278,Z1223,Z1223⟩,⟨Z2325,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2325,Z2325⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R Z4976 u93 93),(R Z7832 u52 52),(R u65 Z427 65)⟩,⟨Z1637,Z5473,Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z5829,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3508,(R (R Z7193 u31 31) u80 80),Z3508,Z3508⟩⟩,⟨⟨Z667,(R Z5058 u84 84),Z667,Z667⟩,⟨Z1829,(R Z5564 u93 93),Z1829,Z1829⟩,⟨Z2729,Z6276,Z2729,Z2729⟩,⟨Z3732,(R Z7436 u80 80),Z3732,Z3732⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5184 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5656 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z6688,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3884,Z7607,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4679 u117 117),(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5301,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2367 62),(R Z5757 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3351,Z6964,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z476 90),Z4994,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,Z5860,Z2590,Z2590⟩,⟨Z3550,(R (R Z7263 u31 31) u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R Z5096 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1870 u108 108),Z5591,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2813 126),(R Z6409 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3776,(R (R (R Z7459 u31 31) u52 52) u80 80),Z3776,Z3776⟩⟩,⟨⟨Z1077,(R Z5223 u93 93),Z1077,Z1077⟩,⟨(R (R Z2186 u108 108) u122 122),Z5674,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6822,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨Z4115,(R (R Z7648 u28 28) u108 108),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4922,(R (R Z7783 u31 31) u108 108),(R Z269 u38 38)⟩,⟨Z1393,(R (R Z5432 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u63 Z2413 63),Z5776,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,(R Z7003 u31 31),Z3388,Z3388⟩⟩,⟨⟨Z535,Z5012,Z535,Z535⟩,⟨Z1753,(R Z5524 u93 93),Z1753,Z1753⟩,⟨Z2645,(R Z6016 u108 108),Z2645,Z2645⟩,⟨Z3618,(R Z7333 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5123 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z5609,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2882,(R Z6500 u31 31),Z2882,Z2882⟩,⟨Z3825,(R Z7510 u52 52),Z3825,Z3825⟩⟩,⟨⟨Z1112,Z5240,Z1112,Z1112⟩,⟨Z2234,(R Z5694 u117 117),Z2234,Z2234⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6851 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4227,(R (R Z7693 u28 28) u108 108),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4431,(R Z7727 u108 108),(R u65 Z21 65)⟩,⟨Z1182,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1182,Z1182⟩,⟨(R Z2267 u12 12),(R (R Z5720 u38 38) u102 102),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6886 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4960,Z7818,(R u7 Z344 7)⟩,⟨(R u62 Z1510 62),(R (R Z5459 u38 38) u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2477 u64 64),(R Z5811 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,(R Z7137 u31 31),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5036,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5548 u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2703,(R Z6200 u31 31),Z2703,Z2703⟩,⟨Z3706,Z7377,Z3706,Z3706⟩⟩,⟨⟨Z909,(R Z5158 u84 84),Z909,Z909⟩,⟨(R u57 Z2086 57),Z5633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2935 57),(R (R Z6588 u31 31) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3868,(R Z7589 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4543 u38 38) u102 102),(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),Z5282,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2339,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2339,Z2339⟩,⟨Z3321,Z6916,Z3321,Z3321⟩⟩,⟨⟨Z436,Z4981,(R Z7840 u52 52),Z436⟩,⟨(R (R Z1656 u80 80) u94 94),Z5479,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2535 121),(R Z5839 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z7233,Z3517,Z3517⟩⟩,⟨⟨Z676,(R (R (R Z5062 u38 38) u84 84) u102 102),Z676,Z676⟩,⟨Z1845,(R Z5574 u93 93),Z1845,Z1845⟩,⟨(R Z2741 u61 61),(R Z6300 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3739,(R Z7443 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z982,(R Z5190 u84 84),Z982,Z982⟩,⟨Z2136,(R (R Z5660 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4055,Z7617,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4723,(R Z7767 u28 28),(R Z162 u12 12)⟩,⟨Z1355,(R Z5308 u117 117),Z1355,Z1355⟩,⟨(R u126 Z2384 126),Z5762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z6978 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R Z4998 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1706,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1706,Z1706⟩,⟨(R Z2607 u122 122),(R Z5918 u31 31),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3579,(R Z7287 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z762,(R (R Z5107 u84 84) u93 93),Z762,Z762⟩,⟨(R Z1894 u38 38),Z5595,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2827 63),Z6428,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3783,(R Z7471 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z1082,(R Z5227 u93 93),Z1082,Z1082⟩,⟨Z2194,Z5680,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z6834,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7654 u31 31),(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4926 u38 38) u102 102),(R (R Z7789 u31 31) u52 52),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u76 Z1426 76),(R Z5439 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2428,Z5781,Z2428,Z2428⟩,⟨Z3415,Z7016,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z580 76),Z5016,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1760 u102 102),(R Z5529 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2649,(R Z6044 u80 80),Z2649,Z2649⟩,⟨Z3635,(R Z7339 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),(R Z5136 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),Z5614,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6528 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3829,(R Z7518 u108 108),Z3829,Z3829⟩⟩,⟨⟨Z1121,Z5244,Z1121,Z1121⟩,⟨(R Z2238 u108 108),Z5699,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3119 u122 122),Z6858,(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨Z4335,(R Z7697 u31 31),Z4335,Z4335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4445,(R (R Z7733 u28 28) u31 31),(R u65 Z32 65)⟩,⟨Z1200,Z5269,Z1200,Z1200⟩,⟨Z2308,(R (R Z5725 u38 38) u102 102),Z2308,Z2308⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6890,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4968 u38 38) u93 93) u102 102),Z7822,(R u1 Z398 1)⟩,⟨(R u87 Z1584 87),Z5464,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2488,(R Z5819 u117 117),Z2488,Z2488⟩,⟨Z3475,(R (R Z7143 u31 31) u52 52),Z3475,Z3475⟩⟩,⟨⟨Z653,Z5040,Z653,Z653⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5555 u93 93) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2714 u84 84),Z6244,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3712,(R Z7388 u108 108),Z3712,Z3712⟩⟩,⟨⟨Z919,(R Z5167 u84 84),Z919,Z919⟩,⟨(R u57 Z2099 57),Z5640,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),(R Z6600 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3876,(R (R Z7593 u28 28) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4595,(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),Z5287,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,(R (R Z5745 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3326,(R Z6928 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4985,(R Z7846 u52 52),(R (R Z461 u12 12) u26 26)⟩,⟨(R u1 Z1666 1),(R Z5484 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z5844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R (R Z7248 u28 28) u31 31),Z3524,Z3524⟩⟩,⟨⟨Z696,(R Z5066 u84 84),Z696,Z696⟩,⟨Z1851,(R Z5579 u93 93),Z1851,Z1851⟩,⟨Z2772,(R Z6324 u80 80),Z2772,Z2772⟩,⟨Z3754,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5211 u38 38) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2151,Z5665,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6799,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4083,(R Z7632 u52 52),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4908 u84 84),(R (R Z7772 u31 31) u108 108),(R u76 Z182 76)⟩,⟨Z1369,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z5766,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3375,(R (R Z6992 u28 28) u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z5003 u38 38) u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1726,(R Z5514 u93 93),Z1726,Z1726⟩,⟨(R Z2612 u122 122),Z5976,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3594,(R (R Z7298 u31 31) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5113 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R Z5600 u38 38) u102 102),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u63 Z2836 63),(R Z6460 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3801,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3801,Z3801⟩⟩,⟨⟨Z1098,(R (R Z5231 u93 93) u117 117),Z1098,Z1098⟩,⟨Z2207,Z5684,Z2207,Z2207⟩,⟨(R u121 Z3048 121),(R Z6841 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4167 u84 84),(R Z7669 u108 108),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4931,(R (R Z7794 u31 31) u52 52),(R u7 Z306 7)⟩,⟨(R u90 Z1433 90),Z5445,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5790,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3424,Z7052,Z3424,Z3424⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5021,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1765,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1765,Z1765⟩,⟨Z2660,Z6108,Z2660,Z2660⟩,⟨Z3647,Z7346,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2047,Z5619,Z2047,Z2047⟩,⟨Z2911,(R Z6544 u28 28),Z2911,Z2911⟩,⟨Z3835,(R Z7531 u31 31),Z3835,Z3835⟩⟩,⟨⟨(R Z1127 u94 94),Z5249,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z5705,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6864,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4355 u117 117),(R Z7704 u31 31),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30798 ok30798)
