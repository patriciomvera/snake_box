import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s41664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 963864886311043116) (lf 2886000675) (lf 2886000675)) (node (lf 7084410014100092207262) (lf 1103478676466827296) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843407) (lf 7453250300183650320406) (lf 1843407) (lf 1843407))) (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 128104984289447) (lf 14362280022) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575865442438) (lf 1103500669115629636) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131957033582760) (lf 891800694532128800) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1220629) (lf 13691347020) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 8486421113790339317824) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 7305658325498614562824) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 7453367404769078444074) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 10469802012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642841239) (lf 1103469878763061256) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 1044926382410612748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 10773096719422698307588) (lf 126456051843126) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1597507) (lf 909817292534661156) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1044946174291296278) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90068884532267570048622602) (lf 131956831289446) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 134705745428568) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 7674611236765148987428) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044238822162438) (lf 983047) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 62126769446957) (lf 1053947873974894656) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965263) (lf 7305793433487435923464) (lf 7583965263) (lf 7583965263)) (node (lf 16577650871) (lf 1044942877501194288) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084564) (lf 7822194198753371848744) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 171531867439144) (lf 1103466580496564236) (lf 171531867439144) (lf 171531867439144)) (node (lf 16577650887) (lf 1044946173620207628) (lf 16577650887) (lf 16577650887)) (lf 3244321))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 116561118134336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 127554489901094) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7969759136447480545306) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 954848892238331932) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 954863184614424630) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1044916486537379848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317723713584) (lf 1044949473765752868) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14563860617) (lf 1008911878976176192) (lf 14563860617) (lf 14563860617)) (node (lf 132504104607917) (lf 963886876543598676) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430988) (lf 1044949471886704648) (lf 131956429430988) (lf 131956429430988)) (node (lf 3227907) (lf 909831585716060222) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 7084369471799921393704) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 134705744805900) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564384981) (lf 7453340371076686266388) (lf 14564384981) (lf 14564384981)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 131955086458956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561454579844) (lf 1103496269726875696) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108608643239) (lf 1044925284241145888) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1204243) (lf 94567329103916) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 8043699252721969889338) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 6051252706886319079432) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 7674737338654227218470) (lf 1007715) (lf 1007715))) (node (node (lf 50031738740763) (lf 123154631426144) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 1035947769116541018) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 7969660049559096819724) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7969930297422576746566) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225552) (lf 119858310889516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11732412989545260630046) (lf 1103492969447112726) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853197) (lf 7305631311597431685142) (lf 14832853197) (lf 14832853197)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 94566053871660) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 909815093511405600) (lf 35738356162593) (lf 35738356162593)) (node (lf 14698602655) (lf 7305766419586253045782) (lf 14698602655) (lf 14698602655))) (node (node (lf 1400971) (lf 3506547) (lf 1400971) (lf 1400971)) (node (lf 128104447385737) (lf 128657491050586) (lf 128104447385737) (lf 128104447385737)) (node (lf 4765294601) (lf 1103500669249847366) (lf 4765294601) (lf 4765294601)) (node (lf 13355992209000575549514) (lf 909815093041643552) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1243039678052057092) (lf 14362435670) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7449600047) (lf 8634031095177303195712) (lf 7449600047) (lf 7449600047)) (node (lf 12322920481182758551622) (lf 1044926382142177288) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023543) (lf 1044943976610185258) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 10469965852) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 1103478674856214536) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1044928581433901068) (lf 48934106488855) (lf 48934106488855)) (lf 3293463))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 105565599039546) (lf 95119098552453) (lf 95119098552453)) (node (lf 5033746499) (lf 134705745002532) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 1044953870872805398) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 16107110512) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 5460866824533992112136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 7969786163542802956324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12282159251) (lf 918834388870463542) (lf 12282159251) (lf 12282159251)) (node (lf 91880723694654925561987088) (lf 963882477154910284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192781) (lf 1044942874816839688) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007675) (lf 1044946176036126768) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 1103475376589717516) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1044953870201716748) (lf 1777753) (lf 1777753)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707747) (lf 12885721152) (lf 100616656707747) (lf 100616656707747)) (node (lf 5704884293) (lf 1103490771766001706) (lf 5704884293) (lf 5704884293)) (node (lf 55531981545509) (lf 7453367395972985421850) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 11275427880) (lf 1695919) (lf 1695919)) (node (lf 33538124898341) (lf 8486466144289054965814) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 6124994647185017716744) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 7453250308979743342630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942537) (lf 1053954472319729740) (lf 14563942537) (lf 14563942537)) (node (lf 1080969475564880044) (lf 1008922872817385556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933443) (lf 5534689831825006821388) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 8633913988392851816488) (lf 1302679) (lf 1302679)) (node (lf 4094124077) (lf 1103490770289606676) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 7674755343157132083220) (lf 1794139) (lf 1794139)) (lf 3375405))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912794691) (lf 1103489673596534846) (lf 6912794691) (lf 6912794691)) (node (lf 135805189808295) (lf 1044926383752790048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 12214951990) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 954865383637680186) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 7305631303900850290696) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 1044946175365038118) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 7084306414808068325404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3691405351) (lf 1053965466160939104) (lf 3691405351) (lf 3691405351)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 1044949476315889738) (lf 3326221) (lf 3326221))) (node (node (lf 12953329823) (lf 128654404042796) (lf 12953329823) (lf 12953329823)) (node (lf 12953575611) (lf 1103469879971020826) (lf 12953575611) (lf 12953575611)) (node (lf 15101304989) (lf 6125057705276382412822) (lf 15101304989) (lf 15101304989)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 102266795671606) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 1103500666699710496) (lf 4362477601) (lf 4362477601)) (node (lf 1761439) (lf 7305793441184017317910) (lf 1761439) (lf 1761439))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 128657893703776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973352517) (lf 1103496271471706186) (lf 5973352517) (lf 5973352517)) (node (lf 129758144512202) (lf 7010510435711887654948) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 10537312389) (lf 15033524320) (lf 10537312389) (lf 10537312389)) (node (lf 11745452199) (lf 963875881427320896) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 7231916385199915925512) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 909820590599782442) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020865789331144716) (lf 7527136358968959959068) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107986125593821334) (lf 909801899371872264) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511405016791359471638) (lf 7453340366678639755276) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 92370051022980) (lf 119859250413626) (lf 92370051022980) (lf 92370051022980)) (node (lf 14161584323) (lf 1103490771497566246) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7969714100451206758426) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 1105931) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 8633913996089433210934) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509478091) (lf 6124949611188743929864) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897071) (lf 7453367401470543560740) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429905047) (lf 981884783653765174) (lf 14429905047) (lf 14429905047)) (node (lf 97318524526761) (lf 1008918474770874444) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573325) (lf 7969885227341442498568) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 1044953872617635888) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665770) (lf 1103489670241091596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288983) (lf 7969687075554907602964) (lf 6510288983) (lf 6510288983)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 12885884992) (lf 127005875314855) (lf 127005875314855)) (node (lf 6778560517) (lf 1103496269324222506) (lf 6778560517) (lf 6778560517)) (node (lf 1603345245796859940) (lf 1044946174559731738) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 3288473613) (lf 1053934681110429736) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 1035927976699265078) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 7674521149379438624776) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132506990543024) (lf 7305766428382346068006) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 118757323341960) (lf 1053958870366240852) (lf 118757323341960) (lf 118757323341960)) (node (lf 3959873587) (lf 1080980466855444564) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 6124985642184786214924) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 1044946177378304068) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293663) (lf 954855486690852904) (lf 53330676293663) (lf 53330676293663)) (node (lf 4094009373) (lf 134705744871444) (lf 4094009373) (lf 4094009373)) (node (lf 12765696388194831515674) (lf 1044953870738587668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211569))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 131955623329876) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 909831586588475454) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 7453340377673756033056) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 12483387450) (lf 12013707411) (lf 12013707411)) (node (lf 1062944631225090188) (lf 8634058113476532584506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 720650714552205320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 1044953871946547238) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (node (lf 7986470967) (lf 1053968764695822438) (lf 7986470967) (lf 7986470967)) (node (lf 12544308436063486509076) (lf 7453178237092054122508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260687) (lf 127557845237848) (lf 3260687) (lf 3260687))) (node (node (lf 15100813469) (lf 8633941012189639344172) (lf 15100813469) (lf 15100813469)) (node (lf 12953575599) (lf 1103490770692259866) (lf 12953575599) (lf 12953575599)) (node (lf 8265136760400524181660) (lf 7453223278585886048278) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 1103475378200330276) (lf 12953567408) (lf 12953567408)) (node (lf 193520556769360) (lf 7674737329858134196246) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 15704342628) (lf 58827831877675) (lf 58827831877675)) (node (lf 1477229061658427460) (lf 972891876976427088) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 129207784521898) (lf 7674593222366639472676) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 954848892909928580) (lf 15435874315) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1450033) (lf 1008911876358930496) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1044931879700398088) (lf 5436465229) (lf 5436465229)) (node (lf 2023639) (lf 1044939578966261808) (lf 2023639) (lf 2023639))) (node (node (lf 88521223348365) (lf 1008892086491807772) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705079) (lf 1103500665089097736) (lf 8120705079) (lf 8120705079)) (node (lf 135804250415303) (lf 7453376395475658784780) (lf 135804250415303) (lf 135804250415303)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 128655343566906) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235342531) (lf 1103496269055787046) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7453232287984164061210) (lf 7181492323) (lf 7181492323))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 918834386253217846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 7969624018563054534664) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 7674755351953225105444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659209) (lf 1080963975187660854) (lf 10134659209) (lf 10134659209)) (node (lf 132503030849705) (lf 1053954471044661324) (lf 132503030849705) (lf 132503030849705)) (node (lf 123159329751244) (lf 7969903241739952013320) (lf 123159329751244) (lf 123159329751244)) (node (lf 2015422) (lf 1044943977952362558) (lf 2015422) (lf 2015422))) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276699) (lf 909804098797781004) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 7453232284685629177876) (lf 66526963769429) (lf 66526963769429)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 123158993305676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 1103486374122078256) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 972862189290061850) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957257) (lf 963864887586111532) (lf 5435957257) (lf 5435957257)) (node (lf 11068316686594672459788) (lf 1080963974181027894) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082885) (lf 7453178234893030866952) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 7453367402570055188518) (lf 958547) (lf 958547))) (node (node (lf 32437673631771) (lf 1008926172627337306) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550856883) (lf 1035945568885309526) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 972885279034245188) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293649) (lf 105564659515436) (lf 53330676293649) (lf 53330676293649)) (node (lf 34638576148511) (lf 1103478675795738646) (lf 34638576148511) (lf 34638576148511)) (node (lf 14698504347) (lf 7453178242589612261398) (lf 14698504347) (lf 14698504347)) (lf 3424567))) (node (node (node (lf 92368171745412) (lf 3441009) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318121824421) (lf 14362116182) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023109831) (lf 104461859930174) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108036326) (lf 1044942876427452448) (lf 16108036326) (lf 16108036326))) (node (node (lf 14161207443) (lf 12886040640) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 1053944575440011322) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 7453223270889304653832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 7969786166841337839658) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 116558702215196) (lf 120409073901723) (lf 120409073901723)) (node (lf 30239992635415) (lf 1103458883646619656) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 7453223273088327909388) (lf 121510330671253) (lf 121510330671253)) (lf 3195157)) (node (node (lf 1335331) (lf 918828888695078956) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 1103500666297057306) (lf 12819325103) (lf 12819325103)) (node (lf 15101288607) (lf 7453232285785140805654) (lf 15101288607) (lf 15101288607)) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 981879284820557868) (lf 6644129827) (lf 6644129827)) (node (lf 1581121) (lf 1103486373048336416) (lf 1581121) (lf 1581121)) (node (lf 1843359) (lf 7969759134248457289750) (lf 1843359) (lf 1843359))) (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 128104447402121) (lf 123159932829786) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466157489704943750) (lf 134705745264708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108036264) (lf 7674755349754201849888) (lf 16108036264) (lf 16108036264))) (node (node (lf 46731190509573) (lf 14228185172) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449468971) (lf 918839885153534016) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 7453232278088559411208) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 7674728333653995716650) (lf 958565) (lf 958565))) (node (node (lf 8043618172539877081226) (lf 126454307012636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 100617327796375) (lf 1103472077786349576) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 7231889365801174908940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211543))) (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 128655075131446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 909817292937314340) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 909809595483504662) (lf 15101272273) (lf 15101272273))) (node (node (lf 918820095354028164) (lf 3416479) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90068884532267569981440010) (lf 15436021862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 127557845344344) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 7969759141945038684196) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044239291965446) (lf 1106040) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 62126769446953) (lf 1080969471739166784) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 7453367386077380771848) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693419988264583256) (lf 7453376415266868084784) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084556) (lf 774711502937882664) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1405189058732671016) (lf 1103469879031496716) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14430036119) (lf 909804097925365772) (lf 14430036119) (lf 14430036119)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 117660629778496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6778560579) (lf 134701315375142) (lf 6778560579) (lf 6778560579)) (node (lf 15772442819) (lf 7453277323980437848090) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 981870490002604060) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 8043744286519220420662) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 5682272789415183171592) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723467824) (lf 1044953871812329508) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10805747849) (lf 954875280517398604) (lf 10805747849) (lf 10805747849)) (node (lf 132504104607913) (lf 981901275053113428) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728595) (lf 936823496666382344) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7969930293024530235454) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 8633895973994342301736) (lf 12819095707) (lf 12819095707)) (node (lf 102816283967642) (lf 127552745070604) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 7453367392674450538516) (lf 15101272279) (lf 15101272279)) (lf 3260715))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 13691191372) (lf 1384489) (lf 1384489)) (node (lf 954875284410613892) (lf 1103500667773452336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805324288199) (lf 7305658338692754096160) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 12214255623) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 918836586618650682) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 6125039683181291503624) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007699) (lf 1044943976341749798) (lf 1007699) (lf 1007699))) (node (node (lf 50031738707987) (lf 131950724448368) (lf 50031738707987) (lf 50031738707987)) (node (lf 837769598262853778) (lf 1053962167626055770) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569875) (lf 1044916486805815308) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 1044949476047454278) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516209168) (lf 123156845821996) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691405495) (lf 1103496267982045206) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853149) (lf 7453205264187376533526) (lf 14832853149) (lf 14832853149)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3408201) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1035922480349102124) (lf 15235063971) (lf 15235063971)) (node (lf 4362575921) (lf 1103492970118201376) (lf 4362575921) (lf 4362575921)) (node (lf 1794255) (lf 7453340372176197894166) (lf 1794255) (lf 1794255))) (node (node (lf 1663115) (lf 3539315) (lf 1663115) (lf 1663115)) (node (lf 128104984289417) (lf 14630715482) (lf 128104984289417) (lf 128104984289417)) (node (lf 5973352519) (lf 134705745281094) (lf 5973352519) (lf 5973352519)) (node (lf 13355992209000575549482) (lf 1044949473497317408) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10537312403) (lf 14630838362) (lf 10537312403) (lf 10537312403)) (node (lf 11879702699) (lf 954868682172563520) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7674755355251759988778) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 7084369465202851627036) (lf 15944730714125) (lf 15944730714125)) (node (lf 855784546461073558) (lf 1103486371437723656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 47834326425623) (lf 7453277316283856453644) (lf 47834326425623) (lf 47834326425623)) (lf 3162395))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 774711505958748292) (lf 112162668904506) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97322144410151951708749891) (lf 1103478676869480486) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709622460577) (lf 127553416052758) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 139275) (lf 3539325) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 7084387493895012302902) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 5534653800828964536328) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 1044931881579446308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429642899) (lf 954863185889493046) (lf 14429642899) (lf 14429642899)) (node (lf 91882494649641645491191848) (lf 963882478497087564) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7584096337) (lf 882780301137838088) (lf 7584096337) (lf 7584096337)) (node (lf 1007677) (lf 909823889134665776) (lf 1007677) (lf 1007677))) (node (node (lf 2214846491) (lf 112161460944936) (lf 2214846491) (lf 2214846491)) (node (lf 33539064422427) (lf 792710508083281932) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348821) (lf 6272568606372032331796) (lf 53332287348821) (lf 53332287348821)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774371) (lf 126456722931776) (lf 127004935774371) (lf 127004935774371)) (node (lf 6778626117) (lf 909820591069544490) (lf 6778626117) (lf 6778626117)) (node (lf 1603345245797105732) (lf 7453376403172240179226) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 927837191354269830) (lf 819747500218302504) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 24741897609229) (lf 963870383869182006) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 7231799291609604079624) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789224625) (lf 1044928583178731558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87970997764232) (lf 963886877818667092) (lf 87970997764232) (lf 87970997764232)) (node (lf 1080969475564880040) (lf 116556286427220) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 837761897721184296) (lf 1564831) (lf 1564831)) (node (lf 4094124061) (lf 1103492969312894996) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 7969903248337021779988) (lf 50033349713947) (lf 50033349713947)) (lf 3457325))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 14227898452) (lf 3288670247) (lf 3288670247)) (node (lf 6912860231) (lf 1103490773108179006) (lf 6912860231) (lf 6912860231)) (node (lf 1108013067185963206) (lf 747685506456010784) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 5570256915) (lf 12482723847) (lf 5570256915) (lf 5570256915)) (node (lf 792728653582860428) (lf 963872582892437562) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 7453205256490795139080) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 909818391576526886) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 8633832917002489233436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691405335) (lf 1080987063925211232) (lf 3691405335) (lf 3691405335)) (node (lf 12544308436063486623812) (lf 7305586270103599759372) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162383) (lf 127556905713738) (lf 3162383) (lf 3162383))) (node (node (lf 15100813471) (lf 11543707692) (lf 15100813471) (lf 15100813471)) (node (lf 106115691372719) (lf 765696606900404250) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 7010501420816051503126) (lf 14832804045) (lf 14832804045)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 11806208975238779502624) (lf 972865488697360416) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1008926177661403294) (lf 7453367393773962166294) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881915957384) (lf 131956428636256) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436383241) (lf 134705745313866) (lf 5436383241) (lf 5436383241)) (node (lf 129758144512170) (lf 7231871364596804927524) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 14295474325) (lf 819211) (lf 14295474325) (lf 14295474325)) (node (lf 12819226795) (lf 8486484164185122619456) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 7453277314084833198088) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 1044949474168406058) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 864776897073512476) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107989974220062870) (lf 1103492968507588616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748167) (lf 7453367388276404027404) (lf 119311441748167) (lf 119311441748167)) (lf 3293467))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (node (lf 15235326147) (lf 909818392046288934) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 720660610156855322) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 756690508633669660) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 7896071254737473241142) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 7231754255613330292744) (lf 120410282221763) (lf 120410282221763)) (node (lf 110620845065368920025317422) (lf 1044942876695887908) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 1008906381418037302) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 112158239916108) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595533) (lf 1044943974328483848) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941725) (lf 7453367415764194721854) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 1103490769752735756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 7453205263087864905748) (lf 66526963769431) (lf 66526963769431)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360931) (lf 116561923440716) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042086981) (lf 1103500667370799146) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 909811794506760218) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 1080956278874701864) (lf 5435957261) (lf 5435957261)) (node (lf 11068316686594672508964) (lf 1080963973644058678) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1495239061920104460) (lf 1044917586049024008) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132506722107568) (lf 7453340380972290916390) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 118757994446984) (lf 116557561659476) (lf 118757994446984) (lf 118757994446984)) (node (lf 3691405347) (lf 981902374564741206) (lf 3691405347) (lf 3691405347)) (node (lf 14430150867) (lf 6272559594774731063308) (lf 14430150867) (lf 14430150867)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 35736342732817) (lf 92367030616104) (lf 35736342732817) (lf 35736342732817)) (node (lf 1564735) (lf 1103469879702585366) (lf 1564735) (lf 1564735)) (node (lf 14832853147) (lf 6051225692985136201750) (lf 14832853147) (lf 14832853147)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 14228062292) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 1103500668712976446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108013067185733798) (lf 7305793446681575456800) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14161191059) (lf 12885426183) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 981886981401952314) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 6125057697579801018376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 127554489794598) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691307031) (lf 134700912828448) (lf 3691307031) (lf 3691307031)) (node (lf 119311307530437) (lf 7969687071156861091852) (lf 119311307530437) (lf 119311307530437)) (lf 3293455)) (node (node (lf 123708011454621) (lf 864785694508711980) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 909811794976522266) (lf 12953575583) (lf 12953575583)) (node (lf 15101288663) (lf 7674584207470803320854) (lf 15101288663) (lf 15101288663)) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 119858981978166) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953567392) (lf 1103478676735262756) (lf 12953567392) (lf 12953567392)) (node (lf 193520556769312) (lf 1044943975268007958) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831894059) (lf 16107044964) (lf 58827831894059) (lf 58827831894059)) (node (lf 1477229060987322376) (lf 134705745363024) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175177963) (lf 1044926384021225508) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 1053947873035321408) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412365) (lf 7453340364479616499720) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023607) (lf 7453367408067613327408) (lf 2023607) (lf 2023607))) (node (node (lf 121506840682637) (lf 85769960849436) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120623145) (lf 134705744773128) (lf 8120623145) (lf 8120623145)) (node (lf 119311441649815) (lf 7674737324360576057356) (lf 119311441649815) (lf 119311441649815)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 131953878499386) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161633475) (lf 1103500667102363686) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 7969741122048971030554) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 918834387595395126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 1044912088490803208) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 7969903257133114802212) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 1080963975456096310) (lf 14563860629) (lf 14563860629)) (node (lf 132504104607919) (lf 1080976068808933452) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422773452) (lf 1044946173351772168) (lf 131955422773452) (lf 131955422773452)) (node (lf 3162371) (lf 7674755366246876266558) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 936825696159399948) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 1044926382947483668) (lf 8120901717) (lf 8120901717)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 13691027532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561924366530) (lf 1103489672657010736) (lf 116561924366530) (lf 116561924366530)) (node (lf 13208400242012121219110) (lf 7305649331493499338784) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 94567328940076) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 7527136375461634375738) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 7674539163777948139528) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007735) (lf 7674728331454972461094) (lf 1007735) (lf 1007735))) (node (node (lf 32437539397651) (lf 119855827943514) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388643) (lf 117655798054998) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 7305577262904345001996) (lf 14698602707) (lf 14698602707)) (node (lf 3260681) (lf 127556503060548) (lf 3260681) (lf 3260681))) (node (node (lf 10625612834976808796176) (lf 112161729380396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96111964126363120197550110) (lf 1103486372377247766) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 693636813369327638) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178809))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (node (lf 963883583311200390) (lf 1103490773510832196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033582760) (lf 7453376406470775062560) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 12013756563) (lf 13690830855) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 1080966173204283450) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 7674584199774221926408) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1044931881982099498) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 1103463281693196296) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 7969732107153134878732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227925)) (node (node (lf 2617548835) (lf 8633995055385167888428) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 134705744920602) (lf 12819325087) (lf 12819325087)) (node (lf 15101255887) (lf 7674593214670058078230) (lf 15101255887) (lf 15101255887)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1008900882584829996) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 1103489671583268896) (lf 4362592305) (lf 4362592305)) (node (lf 14698602703) (lf 7453277321781414592534) (lf 14698602703) (lf 14698602703))) (node (node (lf 1155211) (lf 3424627) (lf 1155211) (lf 1155211)) (node (lf 97318121808009) (lf 14630551642) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436399685) (lf 134703328641092) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 7969903254934091546656) (lf 1925227) (lf 1925227))) (node (node (lf 1243008891726479364) (lf 14228217940) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4228243495) (lf 7896161332227578953792) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 1044942877098541098) (lf 958549) (lf 958549))) (node (node (lf 1286173) (lf 128653330300956) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 1103473177297993736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 7453250294686092181516) (lf 1761367) (lf 1761367)) (lf 3227927))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 131953610063926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5033730115) (lf 1103496268921569316) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 1044949472826228758) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816082665643) (lf 131957099724906) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979607107) (lf 134704670818392) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1044928583044513828) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 983051) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695639569) (lf 8634031101774372962380) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510223437) (lf 7674728314962298044424) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 7674755358550294872112) (lf 1007723) (lf 1007723))) (node (node (lf 990878240020267148) (lf 100066832859176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 171531867521064) (lf 1103472078054785036) (lf 171531867521064) (lf 171531867521064)) (node (lf 16577650839) (lf 7969930265536739541004) (lf 16577650839) (lf 16577650839)) (lf 3293473))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 119859653066816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128323) (lf 1103478677137915946) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 7453340374375221149722) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 1008892087766876188) (lf 1433759) (lf 1433759)) (node (lf 33538393350187) (lf 8265105215404137693238) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634058124478159274122) (lf 5903633718300100444168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057856721) (lf 972867686848200740) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942549) (lf 981896878281670732) (lf 14563942549) (lf 14563942549)) (node (lf 864788446912544936) (lf 1008922871475208276) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 1044953869933281288) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 1044949475510583358) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 819747499211669544) (lf 1302683) (lf 1302683)) (node (lf 855786745484361882) (lf 134699570544652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 7674728321559367811092) (lf 15101272277) (lf 15101272277)) (lf 3309867))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 117661971955796) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924366468) (lf 134705745100848) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608413863) (lf 7453232291282698944544) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 8043735281518988918842) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 6272613635771236352008) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7674755353052736733222) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 92369446043676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 123153356193888) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 666609718046916620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260685) (lf 1044953874094030918) (lf 3260685) (lf 3260685))) (node (node (lf 10805829789) (lf 11543543852) (lf 10805829789) (lf 10805829789)) (node (lf 106115691405487) (lf 1103500666028621846) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 7674566193072293806102) (lf 15101305045) (lf 15101305045)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1053936878858616876) (lf 11476983971) (lf 11476983971)) (node (lf 4362575905) (lf 909815093914058784) (lf 4362575905) (lf 4362575905)) (node (lf 1794207) (lf 1044939577221431318) (lf 1794207) (lf 1794207))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 15033204832) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436399625) (lf 127556637384774) (lf 5436399625) (lf 5436399625)) (node (lf 13355992207350703931434) (lf 936836690805915680) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14295408787) (lf 14630871130) (lf 14295408787) (lf 14295408787)) (node (lf 11879702695) (lf 8265105220901695832128) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7969903260431649685546) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 1103489669972656136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104419557713788998) (lf 7969786150348663422988) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195163))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 94569275629730) (lf 116560715481146) (lf 94569275629730) (lf 94569275629730)) (node (lf 13356277955) (lf 1103486373450989606) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 6125039693076896153626) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 7896044233139708969014) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 5682227753418909384712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 7453340379872779288612) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282224791) (lf 963870384875814966) (lf 12282224791) (lf 12282224791)) (node (lf 91882494582086001678942224) (lf 981896877006602316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 7453376393276635529224) (lf 62128917192721) (lf 62128917192721)) (node (lf 208915397509180) (lf 7969930285327948841008) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 2214846487) (lf 116559507521576) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 1103478675124649996) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 7453160227091591118868) (lf 5973401685) (lf 5973401685)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 128655746220096) (lf 100617059377319) (lf 100617059377319)) (node (lf 6778691653) (lf 1103492970789290026) (lf 6778691653) (lf 6778691653)) (node (lf 1603345245797105700) (lf 7674755346455666966554) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1140957193) (lf 819747500486737960) (lf 1140957193) (lf 1140957193)) (node (lf 33538124898317) (lf 1008906378800791606) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 7305586267904576503816) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506990739664) (lf 7453277330577507614758) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 972865490509791368) (lf 981901276328181844) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1080969475564863656) (lf 8855491114249139077204) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839151123) (lf 5903624713299868942348) (lf 5839151123) (lf 5839151123)) (node (lf 3416479) (lf 1044943978355015748) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 7822338313941447966760) (lf 1318945) (lf 1318945)) (node (lf 4362575917) (lf 1103496267847827476) (lf 4362575917) (lf 4362575917)) (node (lf 1558312547387064394) (lf 909808495971876884) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 126458065109076) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912925767) (lf 909831586185822270) (lf 6912925767) (lf 6912925767)) (node (lf 1108013067185963174) (lf 7453250305681208459296) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907620) (lf 8265123232001670463546) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 7674566185375712411656) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 7969930279830390702118) (lf 2007251) (lf 2007251))) (node (node (lf 87421711769747) (lf 94568469331996) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309031) (lf 126451891093604) (lf 4228309031) (lf 4228309031)) (node (lf 12544308436063486623764) (lf 7453160222693544607756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211535) (lf 1044953874765119568) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454623) (lf 819749698234925100) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372703) (lf 1103475377529241626) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832803997) (lf 7231862349700968775702) (lf 14832803997) (lf 14832803997)) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 112162400469046) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 134705744969760) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 7674728322658879438870) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044931881915941000) (lf 15033368672) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5973254153) (lf 134703731294282) (lf 5973254153) (lf 5973254153)) (node (lf 129758144315562) (lf 7305658340891777351716) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 14295408773) (lf 1138788) (lf 14295408773) (lf 14295408773)) (node (lf 12819226791) (lf 8634058116775067467840) (lf 12819226791) (lf 12819226791)) (node (lf 1695943) (lf 7674638242969750470664) (lf 1695943) (lf 1695943)) (node (lf 7986667575) (lf 1044953872214982698) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 918820093944234012) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653868811560468630) (lf 909801899774525448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384967) (lf 7969876222341210996748) (lf 14564384967) (lf 14564384967)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 94569275629700) (lf 12483067962) (lf 94569275629700) (lf 94569275629700)) (node (lf 13624729795) (lf 1103492970520854566) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 7453223280784909303834) (lf 6778806339) (lf 6778806339))) (node (node (lf 647199) (lf 774704907143184412) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 8043645207327418089526) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 7453115184498247565320) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 7453376408669798318116) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7896026205551422750854) (lf 100064887078966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 8634112166567665778764) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 891787500392595464) (lf 132506252353743) (lf 132506252353743)) (node (lf 16376496348) (lf 7969876249829001691198) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228112407) (lf 11275108392) (lf 4228112407) (lf 4228112407)) (node (lf 94905178115550791936065562) (lf 909804098395127820) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901719) (lf 7453223277486374420500) (lf 8120901719) (lf 8120901719)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 117661435084876) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042021381) (lf 134705745051690) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 1044949473094664218) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 2214731785) (lf 11543863340) (lf 2214731785) (lf 2214731785)) (node (lf 11068316686594672508940) (lf 100063612010550) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1495237412451287052) (lf 675614718278418440) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085497268139327664) (lf 1044939578295173158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118757994430600) (lf 1008923973604081750) (lf 118757994430600) (lf 118757994430600)) (node (lf 3691405331) (lf 1008923970986836054) (lf 3691405331) (lf 3691405331)) (node (lf 14698586323) (lf 6493920523659648335884) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 1044949475913236548) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 100067101294636) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 1103473178237517846) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569931) (lf 6125012669280108625942) (lf 14698569931) (lf 14698569931)) (lf 3309873))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 119861129461846) (lf 2751766537) (lf 2751766537)) (node (lf 127007486173379) (lf 134705745215550) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108012517094375590) (lf 7453367399271520305184) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1053944574500438074) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 7231862342004387381256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 7305703380186586021930) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 7986405415) (lf 134704134053968) (lf 7986405415) (lf 7986405415)) (node (lf 117112149942421) (lf 7453205258689818394636) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 15101075617) (lf 7822338316140471222316) (lf 15101075617) (lf 15101075617)) (node (lf 105015911309471) (lf 1103492969715548186) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101288655) (lf 1044925283570057238) (lf 15101288655) (lf 15101288655)) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624206496) (lf 1103489671851704356) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556703776) (lf 7674755344256643710998) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 983140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1477229061658411016) (lf 127557308473424) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 15906726093) (lf 7305676355290286866468) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256632915856606773254) (lf 15704612970) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737416605737) (lf 105561170149440) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434573) (lf 7969849198544423469064) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 7674728336952530599984) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 1053928082765594652) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120705065) (lf 134699302109192) (lf 8120705065) (lf 8120705065)) (node (lf 14430134471) (lf 7674755338759085572108) (lf 14430134471) (lf 14430134471)) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 12483231802) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15235375299) (lf 127554489851942) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1044926383350136858) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433739) (lf 864776899690758172) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 7896161326730020814902) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 630578722004631560) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 1044946175230820388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805764233) (lf 981886982677020730) (lf 10805764233) (lf 10805764233)) (node (lf 106114751766697) (lf 8265105231896812109908) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670284) (lf 909801898902110216) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3187075) (lf 7969903271426765963326) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 11275272232) (lf 12819112095) (lf 12819112095)) (node (lf 104466155454634) (lf 1103496267310956556) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967257) (lf 7453250299084138692628) (lf 8120967257) (lf 8120967257)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 126457528238156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 954875284410613892) (lf 1103490772168654896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238163494748198) (lf 7453223284083444187168) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436088337) (lf 1053936880133685292) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 864793389747929146) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 7969687068957837836296) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 119856096378970) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 1035945570093285462) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 7453151215494289850380) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 7674755370644922777670) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884652048) (lf 116559775957036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732417495893935505438) (lf 1103489670912180246) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 6125039690877872898070) (lf 15101305051) (lf 15101305051)) (lf 3277113))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 128104447402149) (lf 128657222615126) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035941177349128326) (lf 1103492972534120516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582760) (lf 7674737335355692335136) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 14161240211) (lf 13691314252) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 8043699256020504772672) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1044925282630533128) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 7305766430581369323562) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6862900449933387776138) (lf 119857237147676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93696104730988573316399126) (lf 1103464381204840456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406036) (lf 1044925282898968588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277077)) (node (node (lf 2885984291) (lf 918828890037256236) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 1103473178908606496) (lf 12819292335) (lf 12819292335)) (node (lf 1843415) (lf 1044926383081701398) (lf 1843415) (lf 1843415)) (lf 3547567))))) (node (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 1035922479141126188) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 1103490771094913056) (lf 4362592289) (lf 4362592289)) (node (lf 1794263) (lf 1044931880639922198) (lf 1794263) (lf 1794263))) (node (node (lf 1269899) (lf 3473779) (lf 1269899) (lf 1269899)) (node (lf 128104984289445) (lf 126458467762266) (lf 128104984289445) (lf 128104984289445)) (node (lf 5973270597) (lf 1103496271203270726) (lf 5973270597) (lf 5973270597)) (node (lf 61030076604459) (lf 1044946174962384928) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981046450943836164) (lf 14362402902) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449468967) (lf 954868680830386240) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 7969741112153366380552) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 7453376411968333201450) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 131951865233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 1103475376321282056) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587159) (lf 7969759128750899150860) (lf 48934106587159) (lf 48934106587159)) (lf 3277079))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 95119098552483) (lf 12214796342) (lf 95119098552483) (lf 95119098552483)) (node (lf 6644342851) (lf 1103500666968145956) (lf 6644342851) (lf 6644342851)) (node (lf 15101206689) (lf 936831193247776790) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828892453707914) (lf 3473789) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 129204361732267) (lf 15704457322) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 16443572334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994218401956012) (lf 7453277329477995986980) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671546515) (lf 1138808) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446929) (lf 954875279242330188) (lf 62126769446929) (lf 62126769446929)) (node (lf 7583965261) (lf 7969876220142187741192) (lf 7583965261) (lf 7583965261)) (node (lf 1007707) (lf 7969903263730184568880) (lf 1007707) (lf 1007707))) (node (node (lf 990879889489035404) (lf 102265856147496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1531963) (lf 1103473177566429196) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 1044949472155140108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (node (lf 55531042021443) (lf 1103489672254357546) (lf 55531042021443) (lf 55531042021443)) (node (lf 1053968771877191842) (lf 7969849208440028119066) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1695903) (lf 1053928084040663068) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 963870382527004726) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 6051207670890045292552) (lf 1679437) (lf 1679437)) (node (lf 132507057856689) (lf 7305676356389798494246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563844233) (lf 112159514984524) (lf 14563844233) (lf 14563844233)) (node (lf 1080961229026328744) (lf 8855446078252865290324) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107603027) (lf 127552476528648) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 1044953873557159998) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 7084387486198430908456) (lf 12819095703) (lf 12819095703)) (node (lf 4362575931) (lf 1103489670777962516) (lf 4362575931) (lf 4362575931)) (node (lf 123159866687700) (lf 7453376399873705295892) (lf 123159866687700) (lf 123159866687700)) (lf 3326251))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 119860995244116) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 134701986463792) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7674593220167616217120) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3422724115) (lf 12214255627) (lf 3422724115) (lf 3422724115)) (node (lf 130304007577741) (lf 8265096210403906191418) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 7231844327605877866504) (lf 121510062301325) (lf 121510062301325)) (node (lf 111830139851395718072385586) (lf 7969903258232626429990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 6715371533333206204444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309043) (lf 1035951067651424352) (lf 4228309043) (lf 4228309043)) (node (lf 1744981) (lf 5682272791614206427148) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 127556637278278) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405471) (lf 134705744887830) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 720658411133599766) (lf 15101305037) (lf 15101305037)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1080958476622889004) (lf 12013854883) (lf 12013854883)) (node (lf 35738221944865) (lf 1103496268653133856) (lf 35738221944865) (lf 35738221944865)) (node (lf 1761487) (lf 855766399954960406) (lf 1761487) (lf 1761487))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915957412) (lf 126458870415456) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5973270537) (lf 134703462858822) (lf 5973270537) (lf 5973270537)) (node (lf 129207851638955) (lf 1044953871543894048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 963875880085143616) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 1044928581165465608) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 1044946175633473578) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799962132) (lf 7896026204447548293148) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1107989974220161174) (lf 1103490769484300296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104419557713788950) (lf 1044931879968833548) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 117660227125306) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624713411) (lf 1103489671985922086) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7453205266386399789082) (lf 1859683) (lf 1859683))) (node (node (lf 385041) (lf 1138695) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 8043618185729653817398) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 5903588682303826657288) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897103) (lf 1044939578160955428) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14429708439) (lf 963870385144250422) (lf 14429708439) (lf 14429708439)) (node (lf 91882494649641645491159056) (lf 1008918473428697164) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298487312) (lf 7674737322161552801800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007277) (lf 1044949474571059248) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 792710508485935116) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 7453178241490100633620) (lf 66526426882133) (lf 66526426882133)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (node (lf 5704818693) (lf 909820591472197674) (lf 5704818693) (lf 5704818693)) (node (lf 13134604253569890156580) (lf 7969903251635556663322) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 2214731789) (lf 1035920282600914984) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 1008906380142968886) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 7453160220494521352200) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506990739632) (lf 1044931881713664038) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 118757994446996) (lf 1008922874092453972) (lf 118757994446996) (lf 118757994446996)) (node (lf 1466419) (lf 1053958869091172436) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (node (lf 3482023) (lf 7674755369545411149892) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793629) (lf 918826689671823400) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362575901) (lf 1103500665894404116) (lf 4362575901) (lf 4362575901)) (node (lf 1558312547387064346) (lf 1044949472692011028) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3178801))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 128657088397396) (lf 2751782921) (lf 2751782921)) (node (lf 56630151012419) (lf 1103492972131467326) (lf 56630151012419) (lf 56630151012419)) (node (lf 1044962122311188646) (lf 7453277327278972731424) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403094675) (lf 12482723851) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907596) (lf 981886980059775034) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 1044923083607244808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 1044949473899970598) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 774704905868115996) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309015) (lf 128650914381924) (lf 4228309015) (lf 4228309015)) (node (lf 12544308434414017740820) (lf 6125012663782550487052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 127557308366928) (lf 3244303) (lf 3244303))) (node (node (lf 12953329821) (lf 864785693166534700) (lf 12953329821) (lf 12953329821)) (node (lf 12953575607) (lf 1103489671180615706) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 7305649325995941199894) (lf 14832738461) (lf 14832738461)) (lf 3211583)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624206496) (lf 1103473179177041956) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 7453376400973216923670) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 15435874404) (lf 1400875) (lf 1400875)) (node (lf 5973352457) (lf 1103500669920936016) (lf 5973352457) (lf 5973352457)) (node (lf 1062978719843958954) (lf 7453232293481722200100) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108525670533) (lf 15436144742) (lf 117108525670533) (lf 117108525670533)) (node (lf 855780697969082534) (lf 981890279936835648) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1712209) (lf 7969786148149640167432) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 7453340386469849055280) (lf 2023655) (lf 2023655))) (node (node (lf 86322065875085) (lf 963856090218020892) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362526761) (lf 1103496267042521096) (lf 4362526761) (lf 4362526761)) (node (lf 14564384919) (lf 1044942875085275148) (lf 14564384919) (lf 14564384919)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 909818392448942118) (lf 14161600707) (lf 14161600707)) (node (lf 6778806307) (lf 1044925283838492698) (lf 6778806307) (lf 6778806307))) (node (node (lf 647215) (lf 10470088732) (lf 647215) (lf 647215)) (node (lf 6862972516324592599178) (lf 8633941017687197483062) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 7674476113383164837896) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143398363182) (lf 1044943976207532068) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805764245) (lf 1053942377691824182) (lf 10805764245) (lf 10805764245)) (node (lf 106114751783081) (lf 1035940072535146572) (lf 106114751783081) (lf 106114751783081)) (node (lf 132506252353741) (lf 7674755336560062316552) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023615) (lf 7453376422963449479230) (lf 2023615) (lf 2023615))) (node (node (lf 10551816850933027127318) (lf 126455112319016) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105015911276715) (lf 1103492968776024076) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 1044925283435839508) (lf 6510288981) (lf 6510288981)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 119860458373196) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289283) (lf 134701583810602) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1044953871141240858) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 3288473609) (lf 3288473609)) (node (lf 11068316684945203691532) (lf 1035927977907241014) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1495239061920055308) (lf 5903651732698609958920) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958563) (lf 7305793449980110340134) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 117657073287254) (lf 1269787) (lf 1269787)) (node (lf 11289668611578869858322) (lf 1008923972329013334) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14295916739) (lf 7010429357724455305228) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 1044953873959813188) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293661) (lf 102266124582956) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576148527) (lf 1103475377260806166) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569883) (lf 7305604289999667413014) (lf 14698569883) (lf 14698569883)) (lf 3277107))) (node (node (node (lf 11342520453) (lf 3408241) (lf 11342520453) (lf 11342520453)) (node (lf 3288670217) (lf 123159664394326) (lf 3288670217) (lf 3288670217)) (node (lf 127008023044291) (lf 134702925987902) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 7674728328156437577760) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 102262635266106) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 7305649318299359805448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 7453277332776530870314) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 112160655638556) (lf 120409073885339) (lf 120409073885339)) (node (lf 7986405399) (lf 134704670924888) (lf 7986405399) (lf 7986405399)) (node (lf 119311307415701) (lf 7674566187574735667212) (lf 119311307415701) (lf 119311307415701)) (lf 3178773)) (node (node (lf 1008911880453079196) (lf 7896125292435443646508) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325111) (lf 909811795379175450) (lf 12819325111) (lf 12819325111)) (node (lf 1843419) (lf 7305658333195195957270) (lf 1843419) (lf 1843419)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 55528357404677) (lf 12214632502) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953452704) (lf 1103490771363348516) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401054597152) (lf 7969903249436533407766) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 128658296356966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 134704133947472) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7453250307880231714852) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777031044682629126) (lf 16107233392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695672361) (lf 8634112159970596012096) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510223439) (lf 1044939576281907208) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 7969876242132420296752) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 94569274638376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 171528109342760) (lf 1103463281961631756) (lf 171528109342760) (lf 171528109342760)) (node (lf 118211661586583) (lf 7969903243938975268876) (lf 118211661586583) (lf 118211661586583)) (lf 3211553))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 112163071557696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 134705745018918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7453250302382673575962) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 918820095219302428) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 8265096208204882935862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 7453151213295266594824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723713616) (lf 909817292064899108) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14563942551) (lf 954868683447631936) (lf 14563942551) (lf 14563942551)) (node (lf 132503030833321) (lf 963886875201421396) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429430990) (lf 7969930263337716285448) (lf 131956429430990) (lf 131956429430990)) (node (lf 3195139) (lf 1044946176975650878) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 6863008542915004121128) (lf 1319071) (lf 1319071)) (node (lf 104466155454618) (lf 1103500665357533196) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709622509781) (lf 7453277320681902964756) (lf 123709622509781) (lf 123709622509781)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447494) (lf 128656551526476) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112163408068740) (lf 1103492971191943216) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608643271) (lf 7674584212968361459744) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436219409) (lf 94566053412871) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577771) (lf 7822338323837052616762) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 1044919785072312328) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 7453376409769309945894) (lf 974931) (lf 974931))) (node (node (lf 32437673615379) (lf 1053962168901124186) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824099) (lf 8855446081551400173658) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 7674512144379207122956) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 1044946177512521798) (lf 3178765) (lf 3178765))) (node (node (lf 10625756967207516225564) (lf 117659287601196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11732417495893667069982) (lf 1103490770423824406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 6272613643467817746454) (lf 14832853205) (lf 14832853205)) (lf 3309881))) (node (node (node (lf 221195) (lf 3506545) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 131955757547606) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 1103496271069052996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249640) (lf 1044943975939096608) (lf 15638249640) (lf 15638249640))) (node (node (lf 7748434236364146507923) (lf 13690830859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 8265060184905422045248) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 7231871349203642138632) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 7453340383171314171946) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 123155772080156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 1103466580228128776) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 7453232280287582666764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293461)) (node (node (lf 3422855203) (lf 954857687056285740) (lf 3422855203) (lf 3422855203)) (node (lf 12819292319) (lf 1103475377931894816) (lf 12819292319) (lf 12819292319)) (node (lf 15101255839) (lf 747680008897871894) (lf 15101255839) (lf 15101255839)) (lf 3457347))))))
set_option maxRecDepth 524288 in
private def p41664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c31644c581161312895c06f061a032a894c1f50839449e1b69038a24b001403a512386f6413a890c2c1045d447e151800d02c9447601b8094a1ab018c01d81fd21aa0a8a3bac7750171446e031811ea23304b41c751178d0e12b288ac40707b9444e3b580b8a07740ec11f48839146220c373511181ae413a887c6cb069544360318269007601d2885c3ad07b5442685b87d2a20f10b423d510581aa09b417c904f80c6423c42087b9047a0034002904ea11f018c3ae8789211d1f563ea9038a0f741ec12147f390de1fca881c2e322031b2c1a350538172414c0f050ff88060b041a250fd81d206c404083ad06f6059487790810f1d418600980b920c21cfa87dc8410f8943de0d9807f21ed43e610382ee90131fdc40450f787b605943fa88410f25427684e80b8a1eb081c115476d8eda02e2879d0b903b543c685b8762a1df03a408e50ed8a96173a816c06f20590a76040829c8fc7228c3f150eb80c603540d681db023a43a684087a0904321bc3e1476990421fdc3b450e7853e439604890e38f8a21043b350e185c60d1286fc6650901437604282e3214d436e0f781a0a1b307d4316474b8e96208286bc1cd083543563e2801310821d1a869c30d04b143461e9841a8ea31d44415502d861a40b2867cfeb0c3520de4518836a19b42043e04893912a224a3b9c7730171209645188249fbb1ef47ee8328a19709341c650c98a6e1b42863c1ef034d1f861d987538ea61f82818c0bb2061431614f90c3817241843df50c191361ef285fc1cb019542f61008657048942ee44687b4a1731e8485bc88d0eb141a6033826d20d142d603280b920fa0492859c7cf065d42c645687e0a15f1efc843832ca15b22743b05035a06a0cb27cbc6e70e5a3e5c44050ab8c9a411e3739047109d42a67e5864c914b229439650a780aa0282852c08100ce0804848829f0f66428e44e87bea0f741ec3da50a183e6107a84fc067212142763b5889b0ebd426e09e841ea1330344168832ca12f021402580a08e9702e43a587748edf1dbc05c4805911a201284ac7b12121424e3dc8841100d4246100823e8fab1f543db5079806e0334819474380ca41e239ec06501ae09dc05c876b0ede1cf43a187550f0a423e03a8003023942360278fb4a117024419490898ec2421e44e87d0a10b022c841c50b019541e683c80b8a10322343c2507f81b6104481b507d8f0a41ee446876ea0f31dc43eacfd502391d263a487d4a0ef02140cc9030a0eb226c3c0507380ca00ec06a903380ea02e48198754a0e321bc3c8506f83de107a836c40303b5412e82587b0a0d706c408e5069807201d2833c4110651419644d87b0a0c722743c6480191362002830c89d0ed9417e04082f70822036c82b505d80ce09ac208823d03b6416e3d8889b0f39416627d905783b6415605c9053a0661e720c0c087030141463c3886f0f6d413e08e8075209b1e04825c89b0ea9412644e8778a08f22b44404235811208d27e3c08b1f8d4116032811ca0871e9c0fe9041808a088281fc7490f7121964518864a07b03740ed503b8f7202e43a48772846b0c4c15d422d845a006c11a4183810e060a81cc2010479060e07a8182a06f0ca481ac0b90f9e40ce44d876aa063014c050502f80de0c54816c20504b140ae0378315040a096a43dc6c10e9f1d3c43d502980a23ea2813c51709dd40960438182a04707d420f50218b7a14ac7f6501f841e084437e47518ea2226280ec7070e69406e09883909f431c2c39148a182ba063a3a6c74d11423e8280cc7230e02405e80688909fff3ffc3f047538ea6227e44f872ca02b403c30c50138e2211b42c650078e5a187480388a0a023186c807c843201b1d34450872ca01708240195009904a401e4518842a00b1c1c2a985c10bda044c2be4885910a1b9a413c895104d400e4118835915a20d2800c8351fff22b44474ffd8b9e1b9c41c8895110920b6456882c9ff70efc1e0835f05713fe619d80ca9fef00b401786469feb1bac7cf4ff386260ada7f8c31105713fbe34e85e1096e13ba7f6c7230c323fae449889510893fa638285ad0a8a15aa7f3c019005e11727f2c3e9077d3f8e2d1859d01fd3ec621a8fb09fc3022c288843509893f7e3d88fdd91361f3a7edc5150392168c3094fd991361fb27ebc48b1a653f5643787869fa7197c33186fc9fa31c647e14fcf817e030c0194fcd8e0619447e5c72d10a6225445242098412082c37e4fc980e2144423d4fc78a2613127e2c5e709e93f0e0df86129f83179c27c4fbf8d4a1cd27dec6271f77143c29f4fb9818a07da7dbc06b050a01e27dac06b051201e27d9c7170cf13ec60458511097d18a631487349f4b022c2178fa49f5f14347d6c071085a11f27d5c50d0a7d3ea603580789f4f01ac286847c9f4b136428584be9f47143423d4fa18e021cb27cfc5ef0e693e7639384a11f3717347ccc72d106a3e5e456889e9f2b083415b4f939122214645188509f231c9c7c7c2d31f1b1cb43e5887d114d3e2e3528f898bce1cd27c3c6fb0de609441c84f858e4e12842e84f8381e603f40d04f8181fa05fa7bfc5570ab200ca7bec3210d853dee394835107aa0f1c1d84f79841a0c441304f778e4e152c2e64f738b6214947b94b0d8b6a16f45864ac58b6a16f456247238e021c8a7bac5270a562cc27b9c46d0931) (q (ReplayFast.packedGroup 6 0x2e4049851d22be0cba28ec4c709f61aec28e853b1e15442e09b82fb0102442c6d78e3919b235c410082c7053e46263e0888d0eb2460a885c081026e0bec0d983ad2216080415187c1111a46228c9ccbf031632d2885c0811afe36e416380e503160a843c881648f731f443dc8ab79c863b343dacef700fe0eb418282010f69270603f80e5030e05923dcc7d10f0a01b417d87b91c7e3b2468681b301ae09b48858e6d0812461c6de805301da105c1b689c1156e0a348c98085014202940c2869d20ba1a5c0fc9190a327021417482270d2e46463218032a31b139429d518781ae061c8799068a2173b2406b81b305f604dc8af8dbd06da41a43f6c75511361fb41ef47cb8d3a1cd23dfc87d0f951ee617d87d10f0a442c3df918d19b238bc06b826d035e10248538daf0276393c1b691870f721ec4420889b0f4a1f6c0f0918f8b7a0e8a8c6c20101020bec1d687b585461f0444687b48f7f340c71c8e6504ee0bec06b81b3075a102403180810f7e0a8c00280750eaa226c3f683dc8f7f102417d87bf113a4632853c409035e035c100808105f6021483487550eb2226c44687bd0f420a7c0ed82c1058606148538e34a31b1fbc1ee518b830e4392885c08105f61f443c2910b040204dc8c4888d0f820a8c1d68cd91b5e460c8259186a3130bec3dac7b5230f019c1b691592071460e06b9068a23f13a4314510b81020bec3e887851a0638e403180d703660eb409b8db904ee00e407280750eaa226c3c587bd02ca061489247d18f0a1f447218ecd1dee0c1403f8201075a0a8c3df889d0fde06cc09e836d22ae442a3e8c785223e1f4409e9182a30b04e40cf51839cda102406d8e3f03660bec20b836d04d6270409c8dbd030e41740fd8e9f22db0a2478751638d4a0bb23e8c2fb0102080409e916d22c635c471782c7053e1efc44e87d104d645928bbc0d1058e06243e25175a2ea06240c38d5ca2eb35d40c58db28f8b02041d682a30f8a21043b38821000602428b2c2fb22c945b6100806705f6458c71781af01b610241b69176a2d71ed44469172a2c70804040806705f60eb415187c1111a1ed41b69162a24f1f0444687b500ce0bec893516581b61024194515386da4592410c08103660eb44108164a23f0bec7648e39010206cc1d6813d1cca036c8438d7f058e062415087c510821d9c3c99184a10f102406d83ad03660bec84382c1212e0614872c1db0f1b02043d1879f10de22743e1878d223d421e17d83ad01b610240d9808105421efc44e879f0272076c0c38db88fab421c3df4787a1ca0a823c2d1530f0a3b4c78b8eff1c16391407481b105f2019c1b9826b0fa91e163c38e431d9a3bdc702807f075a0c1410082a30f8222343c290ee8f0f45b48c1916b0f0d43a60d990ef21d2076a8b5c2fb010208048ba916b1bb14616048800302c945d6100808100ce0bec1bd918506f60804040806705f60eb48ba82a2a30b35c4163829f22eb45d43e0518385f63b2471c8df91afe02040d983ad01d20b1c15087c510821e4c0b28189031639948c0c1431b7145b63c7916d0f0f38fc3c38e00a2ff1a94277478786f643bc3c3886f0f6e019c17d826b047a45f60fd917b9d3e4234787517986520b047878289045545b617d916d1bb206d41bd811d22f2036c717517986f606d4100806705f60474717840922ef45cc8bac88d0f6a458a8b9c0810f421f040ed829f22e306141609096823b0804040806704d640e43dc87b5108222343c487c1023a0a7c07182c122df41dc6d7516d8402020417d916b875a0a8c3e0888d0f6a019c17d915522c709ac81c50ef8366019c1bd90ee8f1f38e46fc806503663b241d682fb0f1e061489291630f811e3e6fc80e900ca06cc1d6808102ca1e3c8b1c88d0f0a45548775153a2a6458c722509581ae01d401e8f33010a0b0405284e51e76123424b8f371e7a01c428a8595220d120e033910709061d54329889b2129459e0188232a20f01d401e91071e65456e010802f08f9454e8a98ecd1d92340c71c8df922aa1e02892c081010a0a8c15081fd0582429c74b47818366035c03183ad01020bec87787810f0e1e1444d886f111a1d5489287c30fe20a8418e910aa24b018c040908f10821f1489282a2a2a74554182915b19b2390c6ec80d704da454a8adc30500ce01fc0d99167075a080415187c10f7e223444e87b50fde40e48ad910aa2cf459c77b516980e2120a8b3c30503663804686911184da4442410c2a30f2320843c847f590821fd28b2c30500ce06cc885915d207145661359158a2c73b4c78b8d1b1c160be406b826d22c306c4827c373209d457e2028ef6a2bb1ed444687f0a2b710148acc26f1a25455e20284071cdd45561b6836f1bf1454e0da904e902f1fdc40b515191361e2a8a7c0e30239453604381c52271452e017801908c13ede0278fb6a29306ec06551478062118a8a2c12901fd450e102822ea2831b2c13f830d08360d2a861d0c3054544fe28a8674a27b18540f0512f80ce44ba03cc04b0cee01e23b8c771017143f603390fca277143406551398a1e032a84ed09d012944de14580788cfb1b2c33e477d90de1df286fc06f21bd44d687481e0a22f10a488b507ba0f602e2899c2ff2071200e4018811913a2042898c0890616032a261c08b098544be1b68244a0fb02e483e811ea25b) (ReplayFast.packedGroup 6 0x40e415190a30fdd1e3e10082f906ca3fc43d987b721461e8c3ee82a3075a336471780d7214e102444081af1b5e376409d81e1231e393a3c2c20105f20d943c28d1b04da3fc43d9903f21461d7414f82c120ee460c6e0478586ca456410082f91fe21ecc81f90a30eba0a8c14f83ad0582336483b91831b5d0e4e3c080b906ca0e4c3c28f171c863bdc18083ad0366080415187c30fe6455c1ed478587261e0405c83650f0a1e3c7368eff04d6036c71f81ab08120be402581391b7a061c7eb81db03f207ec3d28e9f0e9245e23c7c2f904021e3c7228e2f081206bc06d826b22d63fc23c7c26b0f1d1fc607288208f1f080417c8ff10f66428c151829f075a0b047389097035606147eb4393817204f41c5c38b0dea0e4a3c0c0b906ca38e47698ec91d9a0eb418087811afe0b1c15087c30fe6101481c47819c723b4c0d98ec906020eb476680b906ca02143c78d0301ae1e046fc806d0fe2399420483db20761fbc6dc90a300a603b415182a103f207f41608033115a3a5a3f8ce390f0237e406b81b306020eb409b8db9080a09dc01c83db00ea42dc3f8505d8f861fcc1ed478f9c723b4c7648ecd0f1e421c09e8e64a07706ac8c54fd781b6417228ec2f70a391f1618087c4915b00748b348ab80fa422a454c07d2139229e033903a9147019c83d489d8102435244dc1ad20e520861808820912b020c88b488d80d242f2445c1ad229d01e60358078911301c489b488780e244ea442c1ad223522060d6910490fb01f488e487385fe4292438c4971fad01d603180748d1b1c94346468b8e4a1a2a344c7250d11173639385cc8c9f1c0c327416580fe059211ec0670479025603e8094812f01f404b429f81020a7a0b3c07f02cd05ae03f816a812301f404844a9810612a2239c06908e505a603f81688483019c120424580ce091211fc067047d090e0338242824b0194092411f80ca047a090c0650241048e0328122894f020c25344ab810612aa049c07d012521be29484d08ae31c142b8456f8e0a15ba2b6c7050ad90a8e04082a2895b020c25643b18e520ec22e8c7270ba1173e39385ce876b1ca41da43b38e520eca2b5c7050ad50a8604082a08ca31c0c328464b8e06192a326c7030c9921ae44a888490bf225442f4831912a20c23ecc8950fb1214e44a88529033228c40c4741911a1d023d5c88d0f551dee446877a9097226c889473b91361cea407c89b10d51ff644d880e8ff71ff43fd47eb8ffa1faa3e6c7fd0f991e663fe8798836f212c0db48499096212241ec84b107920ce42588329057212c415481d90962072406c84b10191e5e4258796885721f4215486990fa21a2430c87d10c1206e43e881a90ab21f442a4747915a1d1a431c8ad10c5216e456885a8fef1fdc4394841908221c23efc8410fbd1ebe42087ae86af21bc1ab47dd90de1f723d1c86f0f451cfe44e873e8f5322743d4472d91561cb240fc8a90e591ffe453872c8dcf222c37347d791121b9a3cdc8870dcd1d1e44086e68a13207c284442b8ffe10aa1abc7d706ad06de3cd81b680271d1c00947458e8a004a3a0c74100251cfe39f80128e771cec009476b81aa018c3b55039875a06cc18083da9fe7018c0d580d704da00e40c3876a9fe3019c8994fdd81d2019483549c1835627027e4c50d21bd3ed603790d29f471c9c8764f9581123fc27c0c0891fe53de602e8fb4956f01c47d144bf811612fa054c0850151029604280a484b301bc12c44c181161302130c06f04c10976037825c84b701bc12d425f80de097a15fc089057d0ade04482b68573022415c42bb81120aea3e8c0891f290af604482bc8afb1c1c2be447d80e211f209ac06d0269028e04280a28143021405040a7810a029a2c1c7070b0515fe383857e8af71c1c2bd45818e0e16023dec0871f0105fe043817e82fb021c0be447f80e211fa240c071090111ee038847a8f6310d47e4478b80de3de23bcc4e90e691d6674b8fb51dd102e63c280b91da63c5c7228eff05f201fc10087791ce2036c3ac8d91058e09ac208851c8eb33c5c3bc8e7101b639140d58eff040201fc17c806718e231b404287bd1a3609b42078dc100a6104428e82c1212a02843ac8185111a1e840ed451d9fba0a7a207c26d01b606ac100807f05f2019c0728187230e00e4834840f0eaa226c39d878b0f62004c4e08167212240e431d854f075e14723dec0851e2e1de473880db1c8a06ac77f820100fe0be402581391b8210440c381db0f4621bc3e1829f0582425c05287b98bde06823bcceff0402391403f8f1705f204dc6e087791b220344163803f0316439a3bcce45026e37040728eff040201fc78b82f900ce31c46368085027a346c06b826d007241a43aa87571136227439d87b10f7a1de4009909120720a7c31d871306d20b0416182c51d5a01540508787830a1d8608385491f2d14763898f9681731e143e887b9156e0bec05c851d1c7233646b88e3f1c5e09b403e82c704020a7c3ea91648a3b06cc28e80670ec234346c28e6d01ae09b401b840903121dae87980748ec301fc17d83ad04020a8c3b0826d224d1d8617d8ceb22ee32d228ec07f05f63b246818e651afe0eb406b8189006e0b1c3c340b9a21638fc6c281371b7a062c7648d0d04da035c03381b300fe00e417d90690eaa1d5c3ac889b113a22343b587610fa6))) (q (ReplayFast.packedGroup 6 0xbdc14f87c10f861f1c85d90710fee08f41b29187199e04dc65f80e5064e1e0635a8d3c864f037c69b81bd015a1aec1938781030a07c40f78165074e1004064853d013e13a434a89f08f0301545c980a101460ba43c051a9a35245b465f51a99e2e33e28cec1430096037c1bb919d027a38748d4819b20d60ba48d5c4e9014941ae8c3906aa35304f470e804b014646362739187231938768c38e1ca33b04f48c38df11e2e36b2584c37704020bdc584919d1aea33ac163829f21f61d9c8cb8d7522ea463c6d9519d8402019c17b8081233a32d41638873053e194c3e090fb21021d9c8d38137199e06c4074811f0ee6161423884fb1a5a45a4210842d0026010c69151a7996a464c8c78cbea34b1fec396519d828646728d1c7b723431f741cf519d827a467c163919ca33f461c6b6519d84020bdc14f90fb0ece461c6d68d6d233700fc0c58090a3330204839851d058e35e28c7c03f01212c261bb8b09231e33ac8cbc1391699463e0a1916d826e461c6674b0986ee08045848ceb009645b488390af85ee42bc14f516d809644146d98f171cba0804072804b00ce0bdc04082c105d221cc14f87c121f61dec8b680a3030a041474380471ef239d28b6c0e5181645b43b981b11bc61cd42f385e109d63f6c73a8e7b008e108c3a0516d8d5e3a225a6d1871bc52c261bb80b922da2e4c65f80e5230e3c5c6678cf900aa463c16080a1014a066c584813f0e6a34e465f90d30d3a1a8469185830ad22d32584ccbf1e2e33e402a80e5230e333c8c782c1014a02840cd8321232e04fc69c91991a6e13a42728d230b0615a434a8b08a3331af469e519780aa07bc050518f9e2e33e45c9820105ee020414f851d0f82100c3bd918f030a066c082804721be348a8c7c055172606f40fb80a10146179c85e516d86ee45b4161813d230e463c6f851959f96193a8c7d08d1c4146365f087791c39462e6d6918786e645e67f890511fb945b605c837704020bdc14f87c10ef642ec11e916d06e645dc0728f17020a011c8bc813d1be23de47095179827a38828bbc13d1b5945b610082f7053e1f0485d823d01021474201804b037a061484b81f7014604f42f386a506e641ae5f0873486ef41ac1bb483390661f5a8b5c04f1f51459e0488005053d447607481ab0ec61d7c3b2908122a21e8c822816503b60d941d388ab880610023acc8350b990dde1bb8e6501b61d6468188ab01b606ac20890731d2e01548a78db922ae0b048b2803d1db2457c208806301b60bdc82f81db09f61e943a4832f0d760154899911ca2cb1dac8afc1850141455e17b8081065214743e9800520f5453e0d5818700721daa89bc4e5014944ce24b848d1dce3b7c893c577223f10b4230511da31a3b9288dd0fb053d445e0fe803b210d1d661bb8e6501b61d64455cd7f0312104416382f7010222ac002851ca2271a7c177510b808207f4871c09121c60a7a3acce6501b6012c20890730eb1441e1609105a12e43b63dc80a4a0e7020416181fd0a390dde8398d7f058e03441bb90ed028636e4879c18b01ca00fc0488c378ec61dec08243779afe0b1c1bb8d7f1b7200fc068818b01221d8c619c77b0b0f039408243779afe03441638c3718660bdc0a18d03006e04dc0a280751bf23b9c3aa81b101d2413483a90c106d60ddc08f82a1053e161c1d582031f2d41ae1388e9704ee41aa876c2771a0541ae8358d02a1cf028c88f81f6a1bf434c39a50d5886610c437e50d380aa0ba427680a4a17b0ba439a50a7880607bc19482c1014142961b281bd00d604f46fc806503623f747ea877109f642461fe80caa09b01d48268fdca0e741cc681827720e6340c06b80b921163a5c02a90a51b7206640519091028a01d4773803d092e3b642728ee4a14b3a5c06b80e5007201d43ab904921220614082509d814a42562768734a1231d743a48055037a30d417b80a101460b04174832908063e240fb508b81ae0bdc01d82c303fa421e14f87c120f742dc03a5073a0f609c4839507b828636e478b90739d2e41ae8468ee8a0d31ad47754f1785ee0b0c3f6c04507251e062738734872707f414f82210f561f0205cc0b906ca1e041c98f171c863bdc18083ad0366080415187c30fe60f823c2c18b0fe10e4e1c9878101721fb43c28e3f1dfe361473681b3081206241c5841704d641a468680370ed541a61358d851cda102471f818920d23a7c09c819f22da25a2834c2f904ca034402082d111551fb63c0826b01721e043c28e3f07260e2c09e87eca07740fc3ae80748fdb3bfc6c28d0d22be0d943f64881903a207a3f6c03701a20be40d987ed00e91e163c082f9072602e41b282010f0a35c41638881053d1e1610082f90f0a22063e090bb04d608f23dad0bb1fe11e16151829f075a0b1c6c843938f020e4c3c28f170f6a390a3c2c3930f0202e41b287851c7e3bfc68681b304da035c4408e6d08123fcc6de8053207600143b58075030a1d7483480a0a0770be411e8fd720ca06143e7903b014141a63a4903b85824592440ceff03660be41b2838b026e457c6de87ed23051e3e29f911f0a751e163c082f90726019c05c836501021e143c78d1b18da31c47228e7104da035c44081ab081e3fc47058dc1207e01b43ae877309f604c409d91071e7a123c79b478f84020be41b2878f04da33ac66c8409075a) (q (ReplayFast.packedGroup 6 0xc9e1bb820105f20474163829f0f861e8c06883270356062420881da823b0ddc207826b1ae20804040811d039a036c20890730a3a38d4160805509d206b46ec86af19b22ee45fa80a1014a067470f87791c99387e09d84971c9d2ee6135820101b60204208851d058241cc71a8055039a455a357c13901021474160909720e638d402a90ec89d3036c135841120e638d402a82010102147416086af19b22ee42748dae977300e48b246af84d6080406d80810822147416082f900ce425c8b981852176417c0ed909f0f4a1d2419786af1ca504761bb840f04d635c410082f91c5e047483b82c1026e0a7c6ec81b78f820dcc3da411d881e35c4717837704d602e45dc8cd9023a080417c83d31b5e460c3aa906521823fc414f82a306e60da416283b3036e1fa25dcc11d0a1209ac02580b517ea080417c83731fe21ecc3dd90a30fee0a7c16080a1014a066c3bc8e4d1ca61af435a411d84d60be408e814319b204dc06b904f1bb104765dc80d7023a33625dccdaf04d6020417c8067023a33648c1875520ca212c7f8909f09f60dcc3298dd91ca6141c72586638b46120208ec11d0a1304f46ec411d85f20dcc08e440f86ee0c9c70f826b0402036c04084110a3a0b048cc8bb9176a06ac8cf908b196a103c6ae8e230276367c24b8d9d0a1200f46c98059176e123c6d08d991f5e447c33185751b95142606d81ab092e0804040851d058a0be403380750eaa1d5c3ae90652182212c3a4909f05460cbc0ad86af0e7e40342378508a11709ac8cf81ab039a388c7aec13922e9388e13580db08220be4033905f03b61e843d290bb0e92427c19786af1b45387e19383771c46438c13681ab01b60804040908b0822147416084e89c2f10b48e545219c26385c8938e1e89d31044029826d01b60be403380a1014a06140ce905f03b61dac27d87a10f4a00f485d8749213e0cbc23586530a423d7427284e918fa1cd27aecf4f1f5a3d728d7d0b903b9457e28a847aa11709b484581ab01b60804040806708223fcc28e8db50582015420880a1014a061482f876b235e00f42728dc2a1c7036c135841120e633e402a82010102147416081ab22be438a8d8d1a31fe1438e208826b01b60be4033905f03b61e843d290bb0e92427c19786af1a79388e19383772362438c8e7826b0356036c10082f900ce04e4208905f22e6076c85d87a5213e1d2419786af1c45473e1bb826b230e0dda8d8c32706ee061484b82c104d646c28d9d08122170dcc7ee50e386ee09ac8d94c218596442a442c037019a438a238c20100ce01d43aa907520ca212c39d8885213e13ec210858508e230828e6c5eb0af90dde71c83771d91472e2d1847aa3930bfc1008067006a00f478d84e5014a0b0414f88732146194c3b68faf08d63c8a8e3c61703b946fe01c81ab00fe46fa8e2cfd50e8947068e0878ea387143429c51c18d8a1cd28dfc0d905fe019c03a8755236e212a606cc0d03ed46f60ce84e70145446e160911aa37710b42ca847aa37300c422f51b78a023caa8dac5011e211b9e3f586e6a3670c9c1bb8201039a012c8d982c122ad46c606d8201236146ce06d91b18102104428e51af9b9214046e648ab86ca22aa611c77d0e890c9e1bb826b064d1e1e6bc908d1b411d8616080a4864f0ddc10082f7064e035c3c38761184635d28d6c20120ca43048d4c23d054646261b283a70801421e06b918300ea00dc6ae47618f0e0c9c06b837704020bdc3b08137233e308e1638037210d1d863c3832701ae0ddc100806705ee02048c38c23058a0b1c5da8bb91aba039401c91830eaa1d5c85b906521821cec824823d213e0a8c31d837506d21d84329842109f611bc23e8d988ec31dbc0ac87609d0b168c8b44c2384020bdc439829f0ca61f0485b8c229843194c8b48d98981b17240c281668f0f3084193837701721e1c8c38de301da422c72e805502763a1460682c1014206748458e5d00aa461c6f18c0d0582029460584970ef23a0a606c1c704020bdc14f87c1217608f424783651cf630262d181348f2305943c882a28f0f3084193908b1cba01546068c0906ee080403382f7010236cc072918300721d543ab906521821cec824823d213e0a7c151863b0e260b0416283af0f0d455e87680a0a1cf14047444c21864e0ddc61080b89b9708241194c21837a035c61080551b9641dc0cc8137028a0b048ab8403230e2f8470f90e7092e38726e5cc2100aa080417b8dcb0f6640fc851875d053e460c8d682c1014a461c2728dad1b9204fc8d44dcb9842015410082f7213e194c8c38c230eaa1d5c8609049053e0b0405080a5030a066c6e580e5007204126e5cbcb1b5a04fc6e584970ef23722611d183184604fc6d64c23a30646b46e58497091e37247d78dc69843422c100806705ee02048c38df1027e04dc75d91891b6a0b0416280e5230600e43aa87570e764194824823d213e1c4c1b4863b1842015c7588569021130866118c210f0f1e1c05051ad81ae460c03a803d1b8546a624b8dcaa313035c10082f7222e0a7c8c48db496131ed43e0432786ee2c2406883271aea32d48cec13d233d27c609b8d5c864f2c241bb832719d627c478bce5d211a3a1a4f8d1871e2e378c09c8db2864f037c1bb919d172634dc8d48055064e0b0405080a503361de2193c0b906ee46748d480b10402) (ReplayFast.packedGroup 6 0x12c7d4440f8d2a2ac21f3c3e70195082e1728697041608c21bbce391d92103c73283771afe02e44558dbe9e5700a411848ab819e06240fe8041059602443b187ab04410dde05c8e391d92103c73283771da601ac04288ab01ba3c947724f27808a441c1c94f25861e3c8e0e59138915730d477b8e97137e22aa77bc04b061e0a1486e8ecd85c60d1c0528e6f8d423e7a455cecd010a0c3c03581fd1dee36e409c8df91cde22aa77bc1fd03560394022823b07261dec160917308060d141458ee89d9b021418781ab00d601fc0c28187212e43746dc82c11d2e04e40fe8df9137e019414f90a30eda39be27d90be9c8718f434b48ab835601fc03280e910961dc43c8879d1faa0e9c0e581db11563f721bbc301075a101c1bb8d7f0312033c3c74377880e0eb41808e4306ee36e409c8df922aa03a487b4377809603941bb88211d2e07e4142811c9c87101c1d68301030a061c8928db90f8604e43f9915520711e3e0d590e4881f02e47648e390f1e103c6bf81431b72390c0578dbf05af00fc16b4e43831626fc6108dbf9f6e3a5a207c415061e30d40a18db9081e02bc6df8e971c0b0a148704dbf80961054187804507260b0484b8d8b814a0d240cd8d138d421cd2207c40f137f0c0c775440f9c7204f46fc80e90362019403581bd010a032c27d807f0ee242943b99071080243ec1d3840f22491e3e7648e3901723b4c1d6878f1afe344c74b8285027a0e2c8aa83c1137d344e0fe878523011e3e71c8ed303663b241d680b9027a050c6fc91551b7203a482283770f063a5c83190dd081f06140b2437783fa0c040728045104245c41c9411d85c608aa05cc11d1c8601fc77b8ecd05fe019c05c83771a2645648c38e050f1e39bc0d580d5081e362c01b818900ea1d543ab875b109642b43d184fb0126077426386150a3614e4792440f81aa06ac03f82ff00ce103c7918fd710961d5403a91c9091a3c92207c0d5035601fc17f80671b7e3c948e480750eaa103c4254dbf81aa06ac0e3807f05fe019c8df91b71b7e1dcc076903f1fe20d9424b81350b363c9a753c0ed02691e3e77b91871c0a0bfc75380b101b203347928d8b1e561e3c7918f1b8cae427c3dd87f70d711e3e7958ef705fe317c2868f1b0ca6427c3dd87f70d661aec3c74f1b8a1a3ebc2408f1b0b3612547934ea7840201fc17f80671fe6362c01b80750eaa1d5c86090ad20920a7c16581371d4e36fc072818b0e76041c04984210ace131c2228f1b20bf017422e4ff39fe6194c3318f2b0cae3c8a7f9c2ff10e6427c160903f20ee1d746df8f29807201d2207c2ff016a472403a86630eaa194c832909e86ef0474766840f023a0ddc7378ecd1dee0804721807f05fe019c8c38e051fe6033c06e8d8b1e4a012c09c8dbf01ca061c82f8f231e5201141c9823b05821ddc052873b09ca108c78d505f9c8639bc6df818701ca3bdc03f850d20be3ca6753908d1e51417e10082ff00ce011411d877720ca1cec84f84210ca611f27f9cecd1c86461c7028e6f035601fc09c8dbf01ca080417f8ff31e46417c45386530cc5417e10082ff00ce46dc79286630b46194c55b909f084210b43d9873f008e3c6a7f9c20105fe3f5c45386571e553f5e2838f2a981b42b43cf4377823a3b341bb840f84c6099c8b58ea686ef047477b8ecd1c86461c09e8e0485af0b2c1c9423b808a041208ec377023a09ac71f80b9047639b40d5841105ae34342078d850f7f00dc0c4876a881f0be413580db035610448b08e011fe636f43df8f0b1c3e103a3dfc49702763c32207c0db081e06140ed876b0f4a00f43a48f0106521d862728760881f028405182c109ca0ca478087d3007a41ea16bce6d1c7e0b5c71f8e6d01b60be41358411081e442c70081ab0312076c3d0877b031204e46de803f0b0d13a63a983b085af0be41358411081e442c70081ab05ae04e46de818722fa3f5a16bc2f904d61044207910b1c0206ac06d807f1896313c1e98369027236f4072818703b61e843cf87a52176418c3a489c106520f241d887e70f7e3c4416b804520bd103e0d580db0f1241d43a4879d0652076c16081850312425c6c2423b86ee04741358e3f05f208ec06b840f1a1908ee1bb811d1c7e13a411d8c0d1b09385e28a8e16a10f10b423d4c0d84d6343401b80750eae412417c91611c0204dc6de80e50316041211dc11d06ee0be471f826b09d234348b08e01017206f46268e1f181a02d478881371b7a00e48c187550eae4194407823b0486194c32b8f070a2a168c8b4802f087210dc09a838907021bf211dce3f01ca01fc17c86b900ce194c11d86570e7e3c1c2108e858a2a3a1282fc36906ea1ea4824806703f6089411f873f021218c422386570a92388e215879a8cc714543314e1f80fe019c01a805300aa015c03a8dbd1d3e3c043ab80e503f641243d4873f0212111c1124c0d85f209ac8b08e01037a01fc03381371b7a03948c187550eba4544425874909f646d48538f0b1e22141c78386270b4630347e14bb986e63f74357d0510485147634d869689d30ddc08e826b1c7e0be4207c40f09d206c419344e9828636f407284e922fa08f2274c7b71faa4114193440f86e60c9e09e8e00823b0ddc10082f9023a0b1c14f87c1217642dc068808d01020c9c135851d1fe210441b98e2f1bb204dc843813d19b1)))) (q (q (ReplayFast.packedGroup 6 0x30d6100882121fa0394442c885027230cc6d948859866378a1bbc40f054208041bb8d1b104243f407287ef999e04dc65f4377881e0a841bb8d9121fa22121bbc40f05420bfc10080b906ee1fbc0cc8587186a1f0414f82c11bf2021403582ff0102019c0d891870ede098c27d834503d2032a1bbc04b081e0a841bb81990b0e38e66c58df9827a382a6dcc28b1e7d362e8c38d7f84c63ea261ad081027a1eaa2c3c201104243f40729176881f0a8417f8201081e14642c38d1b19d60eb415187c30fe644522c3c2ff0402161c0c282ff0402425c160829f0f82420461a8e71030e3704681c1390f5530d60c290970582012c7d4820105fe0a7c3e090bb04c627261b68ff0881f103c0c282a105fe080404080670fde346c65a83ad0366021415187c1214642043b690ef09f6333c4dfc06d22911fbe15082ff040202e43f78d91075a0a8c3e0908121de221609e8d6c8fdf0bfc10090dd212e0b0414f87c1210242ec09e87ab21de45546f882671fe11eae8858e0a881f061415080b906ee103c68d8cb5075a43741f08cf905ce0cc41e0869504ce2722207c2ff0402103c2c3cd9122ea0eb415187c1210243bc09c8d6c881f06142074519836606ac73843e1830a425c0508ceb00a6061c65f437781720bfc10080670b0e0ddc0628fd086ef02e404083770a32103c68d83e11a79103e84b804b06623ea21bbc0b91e7634dc6ce8377075a04f4173838b22aa0f04207458785fe080420183330b0e36443b2c3ad03660db482e82a28b0f437484b8cf91a36099c8a94519810236446d183e1875a06cc28090c286ef34dc84b8d9c85433b244df8ec9017238e41bb8d030b0e35fc1f087ab019a0a8473281ab006e018c03f85190eaa1d5c3ad884b215a1e8c27d809303ba131c30a851b0a723b9228cc51903561eac18780cd006e018c03f807504c63bac1a282c1110a0244006875f0eca454442587a302ce141c0ee85c91dbe18540e58fdb223a37e228cc1ab0f56033401b806300fe100c0ed879f0f4642b477480930a3226fc3b84519898e13ec28c8ee50d9614ea150c0b91d920ddc2c38d7f05420f823c7c6c90e690a864df8e391a0610543d5830f019a00dc6108e970fde1eac06681bd082a0c3c01b807504c60d1416080910ec61d7c84090c105420e9c20083651fba37e43c7813f1dcd1fbe3ab90ad01220b0483447ab861e033401b806300fe06140c4818b1cca36e420a81bd03ee051409b8ee71bf206c43c790b70c4e3bac772850106061dba3c7c07504c6125c1a5908b1dd10f861bb8d030b0e35fc06680371d9238e405c8ed306020eb40d983e11842362c6df878d1d2e1d7c131809101260b0426387ab1b721fbc7728c351cca1e3c0ee84030c2a0d14766c0c90a7130d61bb8d031d923b4c18085871afe03341f08c211d2e00dc71c8d8b1b7e098c3af809301220b043d58db90fde3b9426381b300c601fc61a80b91db2032427d83450ee21fcc7664ed98a7214ec36486288fdf016424991331db11eae6c5877701ca1e1408381f9089208ac02e8ed887c338e476483771a06161c6bf80cd0312062c7328db91da606cc1d6830100c61eac09b915507c11eae76981b3075a0c0403f87ef0fe6418c8518771054600340b585c90f5541a685283449fa3189c0fb4ecd880640e409b91548f5713ec77585011dca189c7e887388b0f0ddc6818c350172161c13187ab061e09d474b90dd00aa3b323d5ce391d9241a47328ed30f560ddc68180d51865429e365853ea0d31eac2c3826301723b2471c8c35214e06640cd8db920d23b4c1878415113a0d12834c0e5104207e40fe90691d2d1eae2c380b906ee340c0c287aaa14f0ddc681858701721eae86e82751d2d161e05c808506ee340c71c8ec9186a161c73280d50f5636fc769830f214e00ec01e80391d2e3b646dc90dd21a7434c0ce8734a14f03540d5806300fe1dac03a84030eaa42dc83a9151214e37e40748fdd02ca0d941d390e383961002853c06d038e032c27d89bf0edd3f5e2f587349b7f362c3aa8075000600144104d8b875a0c048a890c11fae003415147ab81aa06140c390dd1b723a5c02980a1058226fc88b458781720ddc6818ec91c7230d46df87ab1da60c3c20a87931d2e00ec2c380af01b23b941c982c1068a0d2436582908f27105418790dd00aa0b8c6c5458780ea1d5c82487930332161c6dc47ab8f5606646dc80e5104207e40fe8e9700aa0b8c11590a5850e3ba2834c05502393f5e1d681b302c936fe05c83771a063b2471c818521ba3a5c3d58ed3061e10540de81f70f2603643138ee48f2706f401d81fd00c601d43c98db9026e36fc6fc47938eae1ea4824875500fe039439d8221044a042416084470f2536fe03a904d0eaa0d948608401074e26fc15147ab9a06437474b803b186a0c041d691250f8242dc03a80d91dca1eac6dc907700a646f444ec2e70e691eae89287c10f5600ec0fe80e50726227411282c108861e4e05080571db10dde05c8ec906ee3f5c6bf8e390f2639940c48dbf019e26fc6104c3386020eb4203878e8f2735fc1318ec9028636e401f818b0f263b4c1878415068a0d2c16086bb18661d8c4368091015e02c4834508b8d963b923c9c18b01ca0c041d681b30f0a05940fc81fd0f263a5c87d804f22420a827f9c6a305e13f5e1bb82631157) (q (ReplayFast.packedGroup 6 0xa7c16083490d760dde35a8e52836f01ac18782ff040206dc3da83771c5e0dcc7f887b321460a7c1608345050a072c71a8ed9059602146b843778f6a01ac18781bd1d2e13ec06580851ae20dcc1bb47b58806105471781db06e61ed43d041b7861e0bfc1008185036e35c461b8d8b037a38bc0c68daf009a1fd26c5cc37030a06dc6b8806b061e0bfc1008e9709f6032c00b87f586e63fc46dc87b31c6a428c14287f4986f06140db8d7108061054717818d06e636bc71c81471c9d06de17f8201212e0b040db829e98430dcc7f847818d761e02166c30f05fe08040408067186e3994667806d038e3b9467581ab059a098c1338cf91a76308465a81891b16076c201834506960b04365829f1a7a34dc775d0a30a021db26c5c0810f3e1e748518d8b1095308604290e121ba032c201818520b10b3661b8ee519d606ac17f8e65199e071c036830f059a32d40c48c211db233e400b8f2b050e34ea166c1ab05fe08040408067010a3b6406582cd07c13b9661b820105fe399466781c700da0c3c20a8ee51eba098c1a282c1053e43ec3b38eea9ebb30dc17f8e65199e15a403681c71dca32d46108cf9082a0c3c8d6875f1a760a1c1a282c11dd704dc8d34ee5882a2e4c18782ff010a1e4c0658cf909f6099c28a8d3d1a5a195c439909f05821eec1a48d398fee1aec3594569882a071c18782ff030a04dc09f8cbf232634e407290dd19f2099c02291ad07261ddc1608109014215a402b8d229ccb0c3c17f82010102019c0d8910b230e1e0c7ea82631a76428c3b88d8b853e0b041a386cb1a7a140469b47f58fea0d1261bc30f05fe39940468eeb1b163b946108f5d027230dc0d58fb71cb930de17f8c211f6e098c17f808100ce39746da80e5007e3af461b809105820d1c1a286cb08063afc75c81db0a0241527aec30f211639740d58f5ca1170a140278139033e25ac105905d068d3d760e3806b061e397476c8139033e22cc1458ebc9dcb02347ae4d8b83963bac17f8d8b1842422c131806b1dca41b600b8fa89dcb3b2418782ff0402020403380cb09f6212c3b6879d21460a7c1608ee5068a41b46f1508b9f6e41a68c38df09b1702340c491751bc601346c54eeb827a105418782ff04023bac1318143068a0b0414f87c121f642043b3919b20af442c6d64eeb837a105418782ff235a1d7c7698c21172a37c41428143068a36b4160918e9da7062c0a1918a9ccb39947698eeb20ae39947758d750356071c035830f1eba3b6409c819f11660a2c6d0505d8d361a52775c1c700d60c3c17f82010102019c04280cb09f641741318eeb03561e343b98771030a43ec3d181db21fe0a7a82ec06b038e0c3c04280cb09f60bfc82e81ab0a2a3a2473d865710e6427c16087bb0fee1acc35d834705163a1a82ec06b038e0c3c04280cb09f6012c17f82010102019c3c68773030a43ec76c829f058202942f7919703413b4e769919f20af099c7db8d789da73b24769905717c23bdc76f5057810a01ac18781cb1dc93bae6058ef71dcf099c72e4ee585fe020403380cb09f646cc3b74edf84ce37c2769c0851d9201ac1878ed3230e378c0e58ed985fe020403380cb09f63a5c20190569da73b2418782ff0402019c0c281cb0f193b260d581b11bc5399609e8e649d2f0bfc100808100ce1dbc3b990bb21f646a2732c1bd082a0c3c17f8e65030a2e546b68be103321e4c6d68df101ca099c11d91ad0eed2e560de8415061e0bfc10081b101d21e441d3840106ca45e45ca8fdc9ccb06f420a830f05fe050c7328d6d1b5a437484b8df10582099c3f64e6585fe080403381b10f1a467c8858b9584c61e0c1a290a30feb0b0414f478d80d60204042909701960b3616084fb218903ae15082ff017203ac7228cd90f1a38bc0d78b951ae20b346ec87f5031a10ae09c8dae859b2e546b8878d1c5e06bc5fb8bf305fe0804040806706f639946d7803f031a222c07187830f123f543a290ad2092428c81f877122ce024c0838245059a11142a4863b08de10ac3ff4e6586f62e546b8804d1b72221271ccff10f6e3f543d187dd024607842d983a29b730bfc10082cb053e1f0485d8d7f1fe12e563c68e2f035e0bfc0b481850feb101c1b687a583b61e943e2c7f507bd1e363e2878d172314241b681991b5e06140da80e3208a1e0c824823b110b38d48468e508f8b05a43c6cd710a120dec0da837786ee1e160a18dae86ef0bfc100808100ce00fc07190450f061e247ea873f207e1dc4210824509f611bc329847d1c9505a617f820121ba425c71a82c104ce0a7c1b68b0881d70a8417f820101720ddc3c685190fde1e145c88b951a360eb441087c5054603ac16687c320e2227c3ac81688f0b0bfc61087851f6e3ab23c2c2010f0a43f444247ef811a0bfc100818922ea33ac73883ad05461f0484090ef0272378a3c6c201186a1e3468d878521fa1fba3c6c2ff18421e34756804f1c711e36100878521fa1e3261ac08d05fe08040c58c331a36464c1d682a30f8242048778137199d30ce61981431b8130ce17f8201075a0a8c3e0908121de1e3609e81431b59103e8aa8ff086ef0a8417f82010102019c20783770a3230cc68d8ceb075a43f43c682a3199e07743e190a30c2a41c43b681690b923f6c69685071a7930ce61a8d91186635d261ac2a1017230d40258db91f51) (ReplayFast.packedGroup 6 0x5660ad81b103520c3c17f808502b208bc20a91ad0eaa01d401a803d00720e9403683771e4a1454166848d06d2438475a43a5a0d22f843c94369810a0c3c246849706d20ddc1d28793050e324a1d2c5151d690da62908dac859b3ae46488792845f02140d5830f1d9201b41bb8f250a2a3a0c2468e7a82b302140d581a9061e0bfc100910d0eaa1d5c83290c1235a41247f882a3082a0d940ac815f1d9208ec1bb860f1d4e36ca0adc26f059a146410082ff06d20a7c160830f0102019c117875520ca212c84f8653074a056c01e80370072364c6ae813b1b3e125c6ce8faf1b32141c6d1415b861e080417f8369053e0b04117875520ca3fc41b282a3074a071c0338081109613ec1bb8027026a46b4201875b0f46056c3df82cb21ce3a0c215834711a21b2434a442b9cba0a1c743415b85fe419484f80670102212c1008d7503b6056c39d846f0b4636621d2c2ff0582467c1d2842b0f7e41a42018345050e0b668c38e20845f01d416c8035007a00dc01c8d93176e35746d08287068e08bc363803108c215e439a4519859a0c3c17f8415037a11c68d6875500ea00dc01c89f1233d10ae17f808100760b2c6b68d7501d211c216cd10d00ea00dc6bc42cd859a09bc187808505fe019c04082d90eaa212c27d83770402430414f82c105460e9c3ad87a320ca41d47f88365074a10ac3da905688570c3c02980a1030a076c20190e2874b45846f1437780da071c06542d984de44341878075006a00f416c837705c608b21bbc08505fe0804040806720d2397403681c701963b6427d81850ee6446c05042d985b243741718287014a17bc7a88c9321bd0b66042830f20d2397403681c701963b6427d81851d2e0cf405042cd861e0bfc20a81bd05b21d548d6826905990b660de8415010a0c3c88682cd00ea3a5c01c84fb019601b4834879321ba06645e542cd85fe0804040806704c643841a2834b1d7a0b04365829f1d723bac75f41b781d606dc05c82a1059a39141378d71006e01d43aa906513910b3672282cd04de06bc71782d90eaa443403a8e35007243740cc8dae85b30bfc100906521823fc41ec82a2859b39141668e2f04de0bfc100840706da3fc43d987b7207e428c3d1875d053e076c03a82c1030a00d405042cd9c8a0bfc100826f06da3fc43d9903f21461d7414f8075058200e48b741b781d60a8413780eb05420bfc100808100ce02e41bb81b7036614641668d91006e01d43aa8757218242b482482a3053e05640af82cb026e024c39d8ead1b82131c21081070ace111482f8f32859b06cc6388c6d0a320bfc100808100ce0c6404682cd20ee3704072803900ea1d543ab906521821cec8248ff1213e0a8c14f863b0e260ebc1d58159020e15243a387c904760b620eec19b0e6906de05c82a101d60ddc17f82010102019c0db836905461ca41d683af18da364401b80750eaa1d5c3ad9065109642b482487a31fe2427c27d8713074a370409b8e710312024c0ee84c70c2a146c79d853d0d963cfa1d2d15108550da617f808100ce1f0485190b721761db403a909f09f600f401b846b0ca6364c7d68d98836f02e415080eb06ee0bfc0408067074a0b341b48e710f6a370402980a1033a06dc3fa875520ca212c84f86531e82141c3318f368feb31bc03a803d21be3cca0dbc0b9054203ac1d2837705fe0b341b48e710f6a370402980a1030a02940db808100ce3ab488687550eb6212c3d181dd0fea0d34350869513711fd630a84fb00e60a4409d8f3d092e429c79d47b581ca00e40c380750eae412408244838d3a1a5a1b4c06d05fe0804040806720ee3704072803900ea1d54832884b0e76427c27d842108de3cdc2d18482836f100c1b481b722a636443df8e70836f100c17f83a51ce2453c6e082cd036d0e9617f82010102019c1d68dbf054606143e090a321ba42dc85d876d221a01d484f84fb007a11ac3298eb11f5a3ad21b4c40305fe08040408067074a454c6368c711b2200dc03a87550eae4544832884b215a41247f8909f0e260da409b8dc1085703940c5873b02ce024c083863b08de153c2228e22874b06ec201806d05fe0804033842b0f1a454c1d28ead20ee0b0488b478d83de43721d2c40322a6370475680e5007244343ab875b027e07d482487dd1e7a26cc08485b9074910ae0428081067a0cdc83b80cb09f61dcc3b790fb216e0a8c03a83ad007237021bbc2ff040210ac70583ad1b7e0a8c0c287c1216e443403a8df1006e0dda215c2ff22c10dde86e8d6c859b0b0417191171d5906de6378053014202940c2819d0ed61cd401e84ed1e6503ae15080b901d60b3466c87b5036e376418782ff040210ac05a87f50f1a0d141a582c10d760a7c3e387f706ed1fd605a81c700d60c3c17f84150f1a04e461080cb0a2a394c725865710e6427c16087bb1a720d1a3c6c28b1ca110ae0e3806b061e0bfc3c68e9709f6032c0428d71085638d4142813d027230823c6c1c700d60c3c17f820100ce105471787f5027236bc6108ed9030a06343c68d70984336bc71780851ae2067c0c688b28feb105471781c700d60c3c17f82010102019c1428e350fea032c76c84fb030a1db43c690a31ae20b2c14f47f5810a35c4215c2d7085506de0db87b584ce3edc71a41b785fe08040db80b5035a38bc20a8c21061e1ecc3dd90a30fee))) (q (ReplayFast.packedGroup 6 0x302c6d98ef71e4e397216cc04b1f520a2c16c43e1861e10541178185172a0f84131813d21c23b7a1f0c22f030a2e5420a81bd061e46b43bb813d074a0da46d6422f80d6021418781bd01961054025813d03ee425c05185e705ce14c40ac906b04c6074e366834a82b30a2c7d4411d81d60a8408e815903a60f843d2822f196a033c67543e183a6056408e82a1040203ac05783e11a3633ac1d682a30f6a1f0a1f0c053045e35fc8c381391c1508be10080af075a43f415187c30fe604e46f19155080e40e20e9c11d054203ac0578143026e08ba0acc11d02020a8410080eb015e02e428c87ef02b235d46c881d30ec9056605c82a101d602bc08e818521ba056467c826708e1056610080af020214641f082c1053e1f048408d0304020a7c3e090bb020214643f78185027205642074519830a30d46198cb5045e1464238411d8542080407580ab015e02e408e851b0a921eac3df8dc11ce2039406e8f3b1f6e3ab4133804b0402019c022839304760b043bb80a520ca1cec272909f08423ccc3298fa708463cda3dfc201075a208415180e50f8636cc3dac7f3080e0db481c47ab8f1a039441087a59b22033c738478d9b66033c6ae45498542080405c80eb015e04742a4851a8b0f080421545498b0e15248c38df88a93099c79f908d1d59146e68d87f1197d04760c2811d0a3645d486e8549030e3b9a2a4c2671b69146e08e8185186a056428c813d1969146686e813d04ce33e20acc201045e056410090dd212e0b0414f87c121021eac8778ede82b336440ac8d6c845f080468d8ccf02b30eb487790cd054504760c2847102b230d408e90dd23390566100842b045d04762388185186a047409e815888e3080468d842b875a0db458482a282b341a40ac919f008a425c1d4c2c1072508be6e081871ce1056668d8ccf06f645e208ecc33197d03ae15080b9063203ac6278c4b1c7e056408e826f045e36f421583a91b0a00dc03a87550eae41d4856910b012238042388219026e39b40d587bf081a3e3a238c0eb01720a840ac811d045e36f471f826f0752361401b80750eaa41d48858e0108561d5c8568091058201cc09b8e6d03561efc2018755101e0c3c2388349068a00ac05f86bb052219dc365847d1e223c2c78383070a02195c35943a9845e36f4137830f1c7e313404283a9033206747368471221a01d474f803d21be3c02238c1ab00fe019c3aa90b720ea442c700837709f61dbc1838f10885708bc6de826f1c7e06141d48d85006e062403a8e6d0eaa41d409b878c875308bc6de826f1c7e313470f90dd0142028c74f82e7221a1d5483a910b1c0203b47eb8118845f09bc71f80e5007201d43ab9049020a09bc01c80750eae1ea40c2818b1b0a387c86e80a11d3e0b040fd8220823b05640758e3f18960a8405c83191dfe0c140d9826f06da45841058e011d3e3c3c143822f060a09bc1b6820b1d3e06cc625831901ca00e403a87550eae454483290ad047a07e408e8d8503160ea208ec26f1c3e0472117cdbd045e361401b80750eaa1d5c8a89065215a08f4006842b075302440b2816707523e42215c189026e39b2117c30504de0db41058e9f05c6437483b81851cda101c3b581db000a1e8485d823c841707ec886904b0479056607582a101723434117842b061e34340358e3f0a323614238851b068a0d2c351854905e2013c10581430272051c7958e6d1d923804786910b20ea1e7479281588417013c71f8d850a920b046de820b007e25ac048819f0ec604f4840878da21638022a4c18b031236f40a18e6c8a3738fc6c2830f0806105473681ab0312076c3d0877b2102442c7008139211636f41b48e9e8a3314644558d0c8a333434238c28b1e1d08be05c80eb1a1a0a84117842b84ce11ba117c0eb1dfe02e46868e3f05420db41178d8508e2146474f828508560d1428d8521809e0a1409e838b0416270a215c0b901d60a8471f8eff08e2146474f82851b0a0db4201842b1cda0624874908b1c0114661b6830503f608f43db8fd521de38040db8407027a39b2238c0eb1b0a3bfc15080b906da38fc78884710a323a7c142815b0a3739b40c4840721d225a48c28e0082b7013c142813d0716270c105815b0d2914660d9830500fe019c0fd8041047a1ecc3db903f1faa1dcc87785010a0e38047858f070b462adc09c84211b7a039439f44719dfe0db40d9830508060cdc2158e6d03121e92215c1ef027a050c1c58dbd0316259a117cd0d1dfe38fc117842b08e2381474f4471810a0db40d9830500d601fc03381fb036e08f420387b7207e39b47ea877321de13ec8a48e0088573434215846f9f6e3a7a215cd0d00960db418281fb047a1ecc3db90491faa43bc7008fa9027a04e41988dbd07c20da6072823a845f3bfc20181b71d3e1e3420d41b786da0c140fd91a30479056e34d834c82b3471c78540eb854202e407581b702b2056c6b8826f006e2fdc5f983d305fe080403a875520ca43047f882a3053e0f240afc3510fc1056e137815917ea056c3aa910d00ea38d401e803921ba39248698dae82b7021418782ff20ca3fc484f83731bb20ddc28a8e530cae392a0acc26f02b606ac17f82010102019c0ac822f1d9235d401b80750eaa4194860909f0546194c0af873b08423a2432b8e851cf508be0ac815b03520c3c17f841508e1) (q (ReplayFast.packedGroup 6 0x7ec6de803901ca3bfc08e8e0106da08f43d987b720921f7408483a10b7604fc786411d86f643bc828823c8157041c07580ab015a02bc15080b9023a39b40ad80dd1e16033c6c28c4d0096103a0adce6d1c7e312c62780671b7a3edc07281871d3e07ec02283690eee1dfc8a890650e761ebc4e081670a9e099c0fd823d047e18ec110835107920db41ba86e7076104760a182a101d6041c08e8d85033638fc05680af017236f40c5815b061e10540de846f02cb03940fd83690eee45448328165231208f20cdc26722f5056e0838e3f01d602bc15080b9064e3bfc1bd90ef0f1240fc11e81f903f63a7c142804f0a4208aa08ec14301720a840758107023a38fc62680af1b7a056c77b8e9f008a066c0c283690eee41d48858326833707ec09e90971c020b04112910a823b012c626826304ce3a7c78790dd05c604747bc819b03de0d3405286c709dd056e77f836d1b7a06dc16b818502b63a7c0fd8369047a41943bb42d7827a437484b8e011d3e0b0487781fb008a089611087af0f1106de0f7840321ba06dc74f411d80960b6416b410781d602b405782a10172041c06a80d9019a04745fa8e2f1c9a35c41128daf059b014c207422584de0214112830f037a221c7258489091e39447248e4f0d9613943158540844b39145fa8201044a37641b68ff10f66428c14f82c1059a0e4c0cd83a50f1e0d221d2cbf5019247047284393814204fc02b8e4f092a3922166c403236108ee86e805503360eba112c37b01c63fc48289044823b03ac08380cd01b2035405782a1017204746ba8d9d044a364418784150476098c8878da0847708946c8919f082a0c3c09f8d9f1b42125424786cb1b2636641a48faf0582194c439422584de161a08ec0eb020e036406a82a101720474029826f044a302c2078e82844b014c0cc81370146463470e411d81d6041c15080b9023a09bc187808501b2035410080ab015e019c1128db31d06039401c8b4d038e221c7448e7b0cae427c43987b305821cfc2118e75045f015c89b4225861e021406c8201015e10540de91ad0eee1e9c1178039044a221c11d82cd030a2e541d2806d1e490b3686e8eb520d204fc2478eba84770c3c0de80af082a46b401c80e50eee01cc166818504750b360de8415061e021405781f70c5605441bb85310752029a112c0e5059a0da41c9818502120894160844d0142015c7a7422f837a0c3c0428dc9110e371c6e684890cae370c43980570ec10476075810701b203541508201015602b40578067017204747388db31d060eb4072803905461e443e0818521761d0486e84211cba09a484f84690ca605a473d411d820e0a8413780eb020e036405580af054202e408e822f01ca00e42c38c6f07c210ac02a8ead07260b0422281dd0d9207bc1a6442b98de02bc16c81dd21ba02841d48eac87c300e4100806707c2015402b8ead1e660e4c1608445030a10ac11d444598de029c273877887c300e4100806707c20a1c756839305820284052818509ca08ec799842b8eee1dfc39d87af088608921f0c2d918de01cc14882d783ba4372117c201085637020b4c50d08f90476100842b1e75041e07580ad054202e40838cd9023a3914187822f1ae2034c0678e4d1c5e105416b81690f090b5e131910f1ca105a60b483730a1108be5fa804b045e050c71780dd081e3932117c11d1c8a012c0578daf045e35fc08e8e4517ea3bdc71a8daf008a02bc1c982c10a3508be5fa8ef71c6a01140258085061e01ac20a81bd0196099c1c982c1014a0d141a4828b0d4214cc366411d845e04746b880cf028638ba117c0ad1b5e04746b880cf1c5e0db40b48267110905a67f887b71faa04f46ec80e32089047608e8e2f1f6e38d41b6840704ce46c208ecb9102d1041e07582a1017204741878107045e0f8465a80d3019e34dc675841505ae041c11783e1196a033c8b68cea87c30f840a1844487c3050c09c83e08a3317b40d144718aa615ea117c107061e08bc5c9851908e2099c69b8cf901ba1e4c67545199726014c8c38ccf026e33ac06e8d37081f46f41d7c2d90e6908be0298d7f027208bc0298b4d01ba38748de906b05b30b9c8d5422f833208ba083c30f040202b405782d9020e32fc8c98cb501ca034c06787911a6e33ac1d38415037a10041b2840f21763fc416bc263221e34ea083c30f040202ac05680af00ce041c8ba878d01ca1e4439483af075611141f0908b05ae033c5da8d79008a0da43bb915120ca1cec0b38ff1213e153c389863b1f2d0b5e6ba82d71cb9111622280cf04ce1e1a222c2671e2d0f868cf80cf1699041e09e8415061e080405580af00ce0f84131834505820a7c3e090fb0ef642043b3905701ca14640c5803f172a041c3a08097088a40a47094519a21635b21f0c0af233e3b4c5ca8dad05ae3edc6f842d9861e02c4057808505b232fc1f08ceb01ba34dc2389187199e071c4438d3d1e3634b2238c26304ce33e48818d3a881f02c405787c110da0a7c160878106910f865c9830f082a06f43c98cf904ce46b48c38777199e15a41b442d9809635fc05783e1010a0c3c10082d9038e103c06e8519110e146c160829f10e61f043e190bb20e23fc41b2854908020e9c4e084708a93012c19e8fa88a37012c8824519809602bc6e48c911dee3c9c75c44719b9a195c6e3440f8096) (ReplayFast.packedGroup 6 0x23c401380bb026a378c08188bb0e1e1ccc38080850112153c45a82ef067a0e6c459454f91760d4439480bd011602240148087079213a439688c70fd61a5c31e83b30c5e09847cb80ab0c0e172c46144e98e520f24274415f8e52057a081c10311e10f660ae895e8207009c05d8103026a181c1e587010e521cb43f583b302ba24321ebc08b01121a521bec72909d101ee05d8027026a165c03d410386a223a203dc0bb004e04d42ad890d0176009c09a807b0f36007c47880bd020610041be85fd017607dc3ec437d804e02ec09a837d073217f449f437d917a0224043815d06fa3904723813d06020f6445741038176009c09a85fd080602ec013813500f61e6c00f88f1010a021c2a7813d117205741eb892b126636c46b98cdd020603343f0839f00ea1f7c3ae47e1817a00a4043826304de096471d43d7917224441a8815d07961c0439487e1004e04f405d81350f360f5c1ec88af0b722412457c08b010a021c6d88e4f1ae633741cd803f00c6033403a8755075239622a7c0bb004e04d403d879b003e23c42a787d9917624cc0ae837d810a021c1be8db08a9f43442a788b88aa33edc20f454f86a238721bece31031a35ca03dc0bb004e04d42ad8701003e23c4394811b017a021403d80890052021c09b8139128237341e984010e3217f448688c50aa60d8c37e862f1b8223a41a8870f115e22e448883cb02ba0ecc7188cdd1ae639041cd87e503aa00dc03a87d910d61d541be854f0aa2080439d4dc18b7a2442462c1010e021ca420f8dc112660d447108e131189388638087290b72384c4604e1f8fd60eca6e0c7010e52387c45d892b0796370270fc7010e520d4470e88c10a8e15b4415881f07360f24459833d1169387638087291c270f2c0ae87e09c1722443914e058a7e13d26e6c1370836378a4a0c027002e1c1c08c48bd873222f22adc08b010e0eae2ad85da803f249c7028941124e009c05d8dcd026a401447880bf017a007c0428087080207bc1d08df1033e068c08085e311d21c04394808b01120d4438789051202244448685470b7215b4411882b0e8e0eac317869712390eae394808b0112021c2508f0d1c9e0eac40f4e059bc637e60f7841a928302140438733034604dc0d24933925616e4499493f927e16e44a04df1810a021c2f481f10345378e474839911f137663a8856c9b9b0214043813b027e067a6e3c5b91b83151c3c0c78111491fbe3f7856a9b7f1c0439188911b7b214480686e10c9936e6188820d04b536d613c91429b670c34102827904b5274602b80a4939b274422589cc9b5f04c42a9857b0b4e14547d644e9853213a26d6c213042a1bf26d1c6fd042a0f0a401c20504fa096a256c503085211cc40184ac9b431414214865708e5367e0748c6c9b3b0b740524d99837a032a6c9c1bf019536463658d8b8a1a14ea6c2c30b05b635e610382b69a3335e468c826f1d9d35e613582771a1135d6319864e9ae333640658087078535b638787229a7b132c2648d589a731a6434e84be9a371a1c2544d03861e100267cd0f101211ad634386b499b3022418980ca997f1a743494c7181c603a46a54c6f81f64092636c06520f9313e02e8032989b18fc38f86fc8fab45741ef429d85ee0ca43ea829c98970bdc0fe82c3053d30de064825b186b006c7d44c338d7a0cba610c59b181b070407a8134981716545fbc5150901222e288888a97e7070c1dd831308012f2e1dd8f80976f0b9c0524bb587c60d641de4b958bde027c0d34b919722107a442c1f50bca22125c8cf250c592d360268fa8961318c432649f18a8a16ac2b649c98c6242aa3a0c5ed0e81270e2f28734938317942bd496b81de05f24b4c5550af5259e34d8734911710d423e48858c5a107c792841a88cb016c22f445b88b600742324873864221b629588218ffe201e3a786c28feb015c3f8c4e1085e11723f7c82b103d1f262ef85550af91f0641288510c961b942b547bf8aaa16023dac721071d1eae1a186ce8f4f154c2bf47a58ffe21a4346479b8aa615f23ccc72102620e3a3c9c2ad07851e4637787348f1f07cc20d478d908618623c3c4410af51e1641c8781904e15b23bfc343083d1dee3cc872c8ef3045c2c047778b7215b42b581010882069c27c81cd0a2e18823b3c33501951d9637487348ec31bb439a41e783ce032a3a0c1130af91b9e1a0841e8c770ab43494587a02e1c8a2b4c2ad0779152640d883a8a430d04368451b840e0ae2284c89310cd134e19e841888df14a426944699f46111641b884321ae186a215c6330d19103e34f873487c3151c2e843af80ce201c402903f0ede002411f43a98106141442543a5810a032a1d0c5ef019602140d143938bc2176a1bac8610f35076e0ed8c0d01210c9e02b80a285b306fc89c42d7807e019406782d7111641d43af42d7831a0242166c63d0d210a862f481a68477012c051422b838203d40be42258d4a13da0dbc61303371c6439c4167850e44020acc05102b105960da837b2089056e09a859702a9047616181fd215d04263229190820f17ac80e40eb8bda1cd2072c30f069102e621c84370df902ae05c82a101d602bc0568107189a02ac68680d501b203347368f0b1b0a0b3471f8c4d01ca08ec74f40e59b7a313413480e5061e10540de8f0f0d960d2417381650c5206140fb40e584d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4680786209f1f188c7aec5c90c253d3e2ec817e9e8306b406d8c6c83b7033c0ed4f3f920e11b448b4f3d8f92117279dcf4d09263d8a79bc07119153cce2f084f49e570634795473f8102080439f4f2b819e024a676c7210729339e6738ced090a33a2793c48519a13c6e8d780749e2f0b4404a474b8e9614ba788c2991ef51d463a887229e1f3d3424a8f649e1b12242478f569e17321c2498c7a9e0f123c2468f6c9e0308044534eff85fe427a105c269041536be3908dae9def34cc2438d28801f003c2394ef38d461cd272cc2651cb1009601280151dd71c1c2304e7b9a6e133465b4e4f82ee393a73bc71b1cf539ce739848d1ced3b9e8d7910c9dcb3d8c24b8f649dbf1d1c4474ed98dee1bc42d34ed3893a203444c4ec990221eca339c305224519be33986f10cdd3afe2f5879a9d7b35340d68d489c5b06b47164eb9896e1a4275ac6a5013e13e2743c7171d0d367e0d88d9e9d271c647494eb18c62404c3258851105d3ab6318864a9d3f15148094e978a8a15aa749c07100da154c2d34e91848a41440924e898bc605dc0d04e8780e201bc3394e8587d21072741c5e30e6939ee037806d07ee0d641ca4e7584322c22738cd6d0f1920ce3888833202539b6037806d07de0e2a732c23105e1397600d82589cb30be44534e538dee1bec10b4e5181f603c40d04e4f86b20efa726c5e3034d392e0fd8e49860e08fa723c01d004a00ac0188f7f0afd39167e7847c900719944014e438c7a19aa720c41503ee18940a84e3f8e361ce271dc5d7204938e625486b31082205271ac1b101d20492718c193014138ae2ae843d887a1bf270fc2ff0489384e0da81249c1f068c15080ef204938063ff88690d111fa63f48dff907a173a6f6c8691075378e44888510c95377e393835102ba3ff26e9c55708bd371e2268db58c66192a6b9c44b0c9535be0de8cd89adb16dc6b4c44d0f81359e43b86c299bb068c0d080530149258e25b84f692bb18c432584d112b3207442b49518ffe206c26b4881910221ba4a6c6a90c721a224a4c6a5013e0bba4a2c5c50f91234e04580891c8523360558e210cf602ac71088d3017a00a412c80ab003e022c0448927128a23344a4869f0d29252646788d10d5238ac1b98ef2928b0e6c474494390a621e249dcfcb1611234e4b1893b0736234a499c8530c9924c6042808703de067a497cfa11f262c22494c36f1d212436416858e815702ac47848c79c1e0db46ff40ab8156249a461c7170e7123066f683731d2522fe10e8650916b114c7e647cb8c621c0c7cb47538a524052055c0ab11d1172e2f38de28b0f07d40a740ab91aa007c3e580ab11722fac380890d06a20f243948085002e021c0ae872d116a1fac2e583b305960f4c1b6836f083237546da8dd2876b0d0c81140ab91aa161c00f87cb117202ac1da894f05320d441e488bf11690ed614c835107921c04042808909d222d41da836f1ad206240fa8dde876b0f241a88299116a057438080850112256430389550b5e0ed2055c5871222235400f87cb015622e41e487010e520214043875312a20f644a1808f0e5a1fac2e588bf82ba17dc4a6475391aa1c3c1e487010e52403444885bb0e4517760fa841a8b970d446b3836f07650f6604580850056005c34e8e2281570d4400f88d50b0e1f2c380808b011224442ee85e701560a641ec88c3117e12844948e0087b30d44380829907921ca4274872d116a0f4c3e687531c2502ae46a8587003e1f2c48885e70bba1ccc1a8870f07921c0439480ab0116022446088c3118e151c49740ab86a20f243808729010a021c055894907b2023c6b3872d06de387a055c70f0e0202f40458085011200a404386970c5e18f413080ab1266023c4528f971262214c2e5894d12ba24de229864a9267250c7cb8547128924c66b383731add24be34b862f1f2d24a61b784e88f9737343e589288faf1f5c45dc82b0ad5161e46a85871ada22ea495c5ef09e924a6042808703de068c0cf85e30202371a45dc61507921c043948085010e22ec3e589331256207c41581ef0346067c2f1810119b91f2e04280870bda07bc0d1458791aa0f2438087290112021c2c38e311256227c5f58835126205747d1892f0b7a17043e58e41053224da3e5c707010a021c2e08d73011e24a42f587ca9c6323546b6c70107921ca480688910b7a35b249ac6310cb11d4e20c808f06320b522c3c8d50b7238c441585870dbe1c3c2b5844d12690ed61e487290ea60ed22c3c5b907921c0439485869c0718f434c43d78d360f5a6d5c3d30e710ed61a883c9053213a41da836f1ad2380c0c4818b1bbe05146d54e3187921c04717c729103d378e3508de29c47118427b4e21810a02241a0887a9b9b02140438dcc9c3b17942df879a9c2722fc0ae89449bc7022c042853709e90f661ec88c69b9b17a40f981a29b8f0f243948701122224146e3890c9b8312842e64db18a8e15b266ec56d0a8e24c25f5c08b010e177c49f495f8c660a644a0c4a10d1924fe2aa85da918b00dc03a401f803e249a45ec7ff0e9e1afa45ac7290112021c1da8beb0ea522ce0428017011200a417782f1115f0cf4118487b8d460bba3f3c8690fcd1f863ff88550c951f6643d87fe8a9f0874584407b90d21a2a00fc0bb004e04d403d801e820718cc326407b87a6066a00fc07b003e) (q (ReplayFast.packedGroup 6 0x4a6e29285bd0c314a6608990c6a513150c2bd45d182ae1742915c35925112ed61f18bb50e4248aa94bc157252b0d641fb83bea5270d641fb83bca49f1c9c927529186b24a3e1fb871b25114a362c6883110714a2e393901881d71c1c0755289a4560ef2943c71f0c821bf2942c053014149ce37b86f324e54a0e1ce89aea4ff17ac93f528194960f344f351bfa37e292a93fc09b08b213e293ec3c3077e0c4c15c527b8bda044c2c052798a4a186293bc5bd0c9a49d67c98722a4e7095433a52718e0e3f5e3508fd6a4df1be41de526d8b6a2d52442c5c5110949ae38e86fca4d310bc23252678d464072861c5df2039219e38f90c290bf16a42be465b86da219c42f865aa4cb177c2aa926380ba01642c045218d46148292cc5b324b149862268dc7117722ec42b525f8a8a2d4a92ed22112da0f344ba525b87f6032a92ccf77107220c4435836b0b1d495e9098a62a4ab19ac33a867704b1494e22987eea4a316dc226856aa49f151c3f7524d88a61f0290cc2512431492e4da839b143d49261e6881ea48f05fc01682b8a48b0ae41de52438dd21bac335442b852e10aa920c01b1f6948fe44b88610cb148f611c8e9aa4771c2c51052398686106291bc359246b1c7c1c847ef8e0a1fba919c3430da148c67fc841ea45f1bec1e2522d8672032a915cf95220948a61cc8a48a2a327541cc89d8815301540544d7588a61c1440f88a522a2207442984d5059635d221ec43b0879489e2d785b916a948961cc89d4a44718cc39287e0a4430f441e789d8a43f214c325521d90a635d290dc35907c60efa90cc71f2209485e02a80a2a42b0e6c4d45213947e0e6450a5211852a08ec179520f873a26aa906c50b0da1482e2a28780a413114c74b520786b23132902c4350a221302901c725201948064de8397144d47fe3c883c2a3fb0ef40e1817ea3f71c9431990a89c031c943198e00a3f32be44ce815d16c547de38c86fca3eb142c29f51f38e3a19d28f8c4c50a1613e27f5c61b1fd61c8a3bcc5eb08b21de23c3c5a90f0d47be3808703153947b68ab8a4ca3d71c0449151e986160afa8f3c8370f1947961ce89aca3c7007411851e1867a0bca8efc86310e9477653991db94820e6450b51d9a31629228ded1bd148d475e54591d5948a0e6450d51d383ca032a8e8c6dd0e451dde2f78891113220944248776a22b110475a4ded8ece1b4236cc82b10ad1b5e88a86d70db21a346f685d0a22b227c3d288352229473e38b8674a393260c1e78a4aa38f0e3c8e0c1c101ea05fa8dfc399144146f61cc8a1ca3770e6451251b793120f3c52851b582ae0efa8d9c6310fc146c62958f90a35f219443b86bea35b0fd41c751ab80660d84801c55f0df90f862a3900307c146a61cd8a1ca007400c2b551a780ba11828d2c39d12c940068008722a34714cc368519f8b7215c2888ca4d22222a9a86fd0df02a546764d3839b1421466e8d28412a26744cc47a519988da19628cbc86b10ce1a328c9c44d1fd146462db8a76a31f11ec33a518d930e0f3c527518b8732287a8c4c7010e0a29ca8c2c1b90195460602e82f28f4b1c943d2517d83ae3e428bdc987079628ea8bcc6db201924ce4998866a2ef449c8baca29079625d28b9ca49079e26028b8c979079e29028b7c70322a145b629586c2a2cf26141e78a4c831f075c0c75165868210628b0c20d06220afa8aec0ef023145664498722a2af0e645115155949e28941cc8aa8a2a706e40fb51518e4a18cc3d2514f946a0f2c4c051498e521c9451c51438b7216ac540513791ea248c899c39911c9449e1e783c712e544461ce89b8a18b28e41e589849e37035478d4e398a0a38e2707c5e91c1d056e0e4815a9ccb1cbc732504f84de413a4aec44b12b930ce06f8c329b5f17046d7506781b6419a82cc2f922213b9628b8ee491430f2c4504f178d3e4162787c0411e2d1cfe033873e9e1b3c3478749638bc2258a6ccc30f1b3122562818894911b0c0c4464f4f80ba4312795c1c51e9d00fe01f8f2a9d6b17bc75a43d98bce0f627e8c1bf1fa121f6066887c9c77071471d50578cc2415a3e8c3110fa1449602a8232a2430ae418586d2a237130c2608555085e160288bc45f0af5445637285d0a21f14548dd51078a5218627c6cf8d05a944161ac838ca2070fa439c510187de38fa87fc30d04bd43f60168019046143de2308ebf08bd43d6102825ca1d30dcc86b50e78df219c269ccd390d2543961b9826f01c600e48729045016602b481dd03b0485439601c826f0f123f5481f875b048602bc03a50e18df60e42816c2792059437e7538154a1af07ec133823c9c3f080470f4d7588a635d279dc3d113d53c1e2f2857c9dcb123479d48719dca35044388d449dcb3c1c77250d38e42168c1c84b3588962cd2868cd971a5233e601b8cf89c7703f471d50cd83f60c1411e50c5850e0b6c87a496b838a25aa861c6fd21aa42be3208032a15710b455b4f95841a3e52852c30506da228a67cc0cd19f201d284fc0d500e9422e34e8643096a1a4283ec96512da08744c05077868a1a8c1a5506b8bd23bca834c03901ae01d282fc20504c1416615682eca0af1bc437586f70502407c186825aa0ab015c050504980fe03a40d890609c93195c72450398bde069a80bc5eb0b01403e2a3856a9ffb210c3104e5983f639627d3c7b3047d) (ReplayFast.packedGroup 6 0x446a439c2c9200a1c0c7cb834f06b21c9431982c910e64ccc2f68a2715021c54545854b10d620e47d181570226436a88dc5ed0b020694270911a90e70b242f68f970df6249c4918873151605dc2ed860b2642044c88d525b8dee19b292cc71d0dfa42be31f90aea49319041258670a4571104944518b8b6a29da7cbd2e31f2e4a44961502788ae1602800ca7d200a29ba7cbd2e31f2d11a67f283e902ae11a27cbcf97200240149665001a5aa3e5e81387271f2e1c0c8c592c1149a207c41e82c9200a0e64511900114f9462e8c591fba00a0b228c5d291204e3e5c164915122af4b14393915725fa284a8abc707258a18cc39387030732290c2a592590942484c7379021149d409e971929105923e5c6d191d49f2f0b2480292e31f2d400694b8fa29f2f3e5c439c72705921c1c3818aa713d6294454092f10a963e745318e6f10e62aa27cbc2c91516368e0bb83bf0e0e155439b8da295871c343878ac2976b14543094b17962e0f3450144458e42406a164c2c9151a2ed41648f972556055c0bb90010b720fa42228a84a0030b245354f97976a0b24524929123152ed61648a9c894704044f842c989460b24356c3e903350dc68238b0885930dc44f1837105921ab42518607148e2a443818a830a8e2ed48de4dff879a1c0c45288531b8d2ed694a81571bfe4922356ca9506e3128c30382c90d5a0dc47cb902725562ed40ab85b913c22754970870f2001409e38c89d9073248ac4ea4f9787d20fdc8a8437186e2066c2514445888a4b826bac70f11c90dc616486ad0946181c1f483f723aa0dc42dc83cd162b113492743718592128c30386ad07d20fdc8ea854707d24c5c5264367a01a1fe4209836706e23e5a356c4a30c0e0b245458aa70a8e4c5a296c6cf1e4a1b32162c703058a403444f91fb10ee218c36082c326450b26251871914e6440c29642c5858a21dc428886502060b24991452d8a5a1c6491591da8a5b0fdc8ed44a587ee48aa251d2e325224b0c99b84a3094a4a4491292c50a5a4b1c2dc92fc8a5b05dc94a85b922ae05dc94a8725244a05dc94a92c525f912962519337094a2d8c38189eb15022a2c8a18aa7079a49246ba882b107a40449708a6313e207340ab85ef25dd1296251933702ee4a5438189eb144e2a0455383cd0e2a1514392863324b63e5a251d33b266e29442519339162a16e438188f5149a284c9628a43148a18cc2a29259093e128451f85ef0d4214b40ab84a48a5b479c81392f6894b39bc37786a10bde0f0c1df927d07f6006c0188cd90a66118427744a3a5222c542dc870313b223cc5268a4f14264b145218a450c66151492c8f930e46406425184a50592087c10d82cf1122225c447883710ca1d3c41685cf26461b0c2c786ad0a5a412299dd33726762942215c7030e4a10aa99dc5b926753b7e76f8722a67705dc94a8703149a4b1452187250c66151439188911106496e1a7925aa6730fdc71f533794e64a448ed525b82ee496a7c9c7231f26040a99ac82d111d15262a484d0a64317b40bb855524b6176c3bc93208eb31d64427533382ee4aaa6bac7251ae94cc604d90389ce316dc738532f901a215a996c85310894cae2d59208a65329241e689e49aeb12846ba53278a963e72499c5291f210b1631986c1058a0b3c4999322a64b1c0c91153238c661a2a6d1cda324f94c8625992aea63f1de422b92aea63b16dc226900ea637250c3614e718a5639c203dc7ff0c6601ea92dc60b25a649f41e183bf00460c4c92d53198a26184a2b2c0310ac94bde97b92e0927f17b40bb893ea43b1284268442ba43a22921f0c4a108a6403c1f0882902ae21a421583c2a62f16dc93052b188a64ac298ac7151f2d4c4e38191faa6231b64328530f8a4e1342986c7150b1d49263929248a04f1104813530b818e14e2984c53d01920d22983c0c9036d4c1697a8618a60715748fb53018a26130a97fc55d0df94bf61e690188fb30c843ec52fb9f324b8297cc8350b9d4bde41c8827201d4bd6424887ea5e7015c0d2487586421b0242dc85b10e94bc61e68a50a5570fa495544c18a261302977c10103413fa638687511fd14bb62248fe8a37746ec5274c238a2e1862082cc2302094bae10392a2a5d307bc3bf52e78a8e12842db84490a4a15ac26892e5903620a2971c3e91bf14b862a385ce99db04c467652df8a8e3e128a3c01b228d4b7636f87eea5b729441e689eaa42b4b6c1cc9214a5b726941ce8a12a5b30c7c41052d78b6e2b3a96ad2d5152a16dc53952d58b7a16ec5344abf8b762afa968c82d20254b3e19088209c0b021404580bf1c094ac62a287ee967b2cf48a185bd259d2d2695783bc967b2cf42dd92d0818303049584b3d967a16d45a452d3810e00a493e52d18b5a2d5a967c5b116814b362de85b11501479e8f38fa2a597276c1e68a3ea59318e4354868aa58f1c9c3928a88a58b1c3c3868a18a58746f454a5201a4022942960c9e9079a293295fc9a9079a267a060c0c105714af60de81a0a5770c2c1a352b9981a052a95bc3bf0782022495752b5810e02241e052b38aa647da958d2af006605cc93e52af86be0d8401952ad810e02140d252ab877e4aa637a9102a54f0fa420d52a58a563df25b1c7270e4a2d8a58ac7270e4a2c528f8d1f109ed4a8e18582b8a5430324309529f885e130294ed1e71eed))) (q (ReplayFast.packedGroup 6 0x382638d88e500e201b439b837306da3822768c73706de3b429c8c4891ea9433e2de90cf1f414e3e44b8722a71b01bc036938b8df21bc41c84dd99bb21c8a991d32304320a5c17653898d460d04367538781460bca9c2c63b055a49ba31dc69f0c75063e1e7818e98670bf4619505986e641628ddc69b0d25089604f82249e1f178c8dd4ee781a23c3a4b1c69d12c525a62ef89689c8306f472044f381aa3b9a278c4f30e6613c29c1c36d2199424e32b8da12126090a9c0c1ad023d1d6e3db875b00ea001411f4d9f80fe367a9bfc703201936f63818dbca6fb0ccc065537b80b61172783c5c51e0d4de61e6832108254dde39483cb20194dd639c937387e60fc40655371866e105a9b7c1d70c354db602b805b033d4dae34987d10ce94da6042808b09ed4d9e043808b0bb54d967868d44a6c704cc92f85a6a5af4b3496b53618b8e053a9afc12907214d7637986f501fd4d6e38f82510cd92c460a481a696172c4458553538bc64d4a95cd2b9033d4d661248216a6af07c40cf81550296170c606535583e60a829a9c5db0c0a07140654abf8e3e19c2087d2af021d03ce55f80f2a6a315542ac9024a69f17b408992ac821f17b47bf810f00654d360198173256d4d2e1ac8444a5ff1c8497f5145821645129a4c2f105e60cd415f4b118b5a2c42169c29905a54d1e1e389d688d316ec23453338b7a26ca4a2c1131289400e38e90029df3021c04483c29d53044402f4ea381164cca6c6c1cb077d361e6c38ef91b1a0b2c7544d879d460b0c1688d869d4735ec1638ea2a68b02f41a2534386161a4a9a0c30b056d4cfe14c83b0a67b03141a2533b840e0af299bc1c320494cce217803295cf16f42dd8ae6823f038c08f532186820bca98fc313057d4c5e97789ea853f1a1c14f5315887612fa55fc5bd157d4a2609884450f6a0c5412d525f8a2a11f20b6c16d034206ec07f4b438982176a5a0cb4124be2d0a087d289021e05cc07f813f03414bf638f92cd0df938e63438e38a5f310b472252f782b6052a978d283148547968f28a40a5df28f414c8aa6a5af1c8480152cd86b64b32969c1c902a54b361ae8032a563143c29c4f479e2a3d1c1d68e56a553064c0cb8154a52f14943105291873a269a0b8c17103ca0682947c7210abe0d7437e52898bda3dfc019810f0af9494e0d381a503ca4092495c09f12554896098838aa4031bec1c640f3a5ae2b02078c0f101e61bf2899c1a3028a0692112c5ef04493e6607b85a69dbf2a544d9839d148d38562928e149d8b48549004e15889216dc7a9432394a22aa419189bc87cf0f941f34b538d3e455a011cb53004538462da8a7e80474ce401183e10b520b242f48e110e0e1cd42f4811303e23b142c14e1185922c5e2fe88738b7616d453244698b6a2c120b7c4dd0e690306226922280470f8455382c90bfa0b242d480c125b6008c1a78b1680470b242d480c10e4a384429892db10e605bc0118a8b02ae2d0423485ce9c230b242d485e903cd11a63818f9880470efc93e80230785030616485e901821bec2bd8923124e11a2060cedf018137fe38e866c99973854665848d1c210f866ff82c907c24a4489951fb8c6635ca899c5e9200a044c0f8913323b730340d0468d852e1a328ddc1770bb5466616491578bd21cd2011c02319b144ce089814e9d8b138c316468d893e1a32252c6830cd5079e0f8862c81830b242f492d302de0ef40f382af0e721bcc2bd877908ae03020f3c4a503cd3aee7518ebb0d0e3b1276fc3fb07f20b24969892303cf17a46d1862d0c02079a6ffc2c90b8a0f82522c42d08fd27fe29a8d70894b008c15c43e18592455c4ff83e106b247b48cc83e106b227fc2528dff244912968cc83e106b20d3c4ff82c90bee29142a386330e4a1c0c509870f1dbd0f8625289ff252246648f6929102de21cc96991d507c20b249099133237546669489198a37739bc3748f97141946668ed89fea2370fdc46144a593fe129494891ba894b21cc4ff9199094a446c1cc92911445446e6ff911b13c137fe3928dfe894b29bc4ee8321059217f4532870d0e46225c3a786c10d5229b438b84a523b946664398a41149a291488dc54724c12d3e386901893ff27fc16485fd169e2d4e8ab82c8969f0d641a792db05922c5e2fb8b630e062a2c5538a81144e2d043199314962b1aa48cc49ff93fe17f41644745a5f2227a1abc3570e8905be1fd816f077d22fe22688be941b180406549ff8592455c58a8b17169e27fc50683e113f92d3e58b8b1516821c9c5a98b4f16422ce41e6925296a72c5c58a8a7307c2298a58bcb1510e62c5c5b18b4316a64ac45964b15a2361c9c8fd9103162947ee37487171cde2a9c4f58aa3058a2aa258ad11b14e627ac9788b14a2af07cc9534b418a8e152c5a0511b90e62a2a162c6a905893e5e1fc87389b4714c406548738bee0b22234c6fb263d0b264398a8d05924aa488d42c985924014164911b1b463e5c43984690b6629e2234ca8508d229e28a8c5b3167d446e88d88731f2e0d648ec511ba51e3e5c43991d89f2f2a74439cf9710e6446c1ac86f5220646f288dca9510e721cc7cb8aa706b2288c37a839922062932439d1fb10e5436e3a792a490e73e5c37a910310e63e5c1ac91510592436c4398f9706b247549669156a1b73e5c37d81770bc60b242ed860b0226) (q (ReplayFast.packedGroup 6 0x2a5464d852b0d9a2aa20e9cca10dde1cbc4d28ec50f320c3c0e949a58292170c09f86ef0e0e10543cc9441134a0e6c5ea89b5061a0964226801b0062118464149a5934a287464d8b9b0a5609d4512944718512f6e40194170dd21bbc5408bdb135e4a0c1cd8a431942286420a813f071d2f6e1318a8110062f6c09f814919362f9c5cd80e30072036403a875520ea048408f839918ea10545214bdba82e3282401cbdb1006105461686e90dde2a04521928307320a041c88a18985b200c20a8bdb282e04fc09e8c97173203645408a4325060e641438281184e30ec10583071949200e5ed9417185a04fc09e8803173131ce2468c88900731cc37486ef288a28641c68281061a26bc13a8c27100608141188c8900ba51262448c80a88b2a041cd836d135e0a0461d4c2d8dd21bbc1c78a8114320e6c5ea8281135d2f6ea2282810dde1114a09941497ab2f54616837317b5504e0de841528260c3c89b943ca88b040439886e90dde51147628799203606f4187806f27a2170c0fb92ad287b183c06553d18dd21bbc762901b00de17f49e8943ca88f0d041164bd586de0db45ea5445882a5052a21c6750cfd51063838a730e0e285e50b839b135950fe37780290112005c0428ef91cca02aaa1ec1bf03ed4f4639886e90dde1bb495681ef1d8a04c43cc901b0b4e0c5428a93d0a3231c1c8c88a64a87717647e1543981b2035c6305437a2120cbaa1ad12b0cd950ce0718120a86307ec1348240a85f135c4ac8650a0fb063483e542d809e08c4103822d0e5e22ac7db82eea8571b2c34154298e0e29a2a13d0470c955096641805d2811508e09e85a71679508633a8678a83f125424b8c7e98cf0c1c17c8c66847f07ec17c823ea83b1d5403a541b89ca116aa0cd0ad0125047e0da811ea82f50442fe8a810e0e16ec53254158dd21ce2a09c6ef017a3be42004b718e5e1bac3498c47185e31f463d8c850d0e195c5b854118e0e4b52a07cb4b0b6e2d92a06c5bb2819156e39886eb0e0e1cbc04480170056021404580bf0ab61a5c23091f10a7150362de8b44a817014488f54098e0e447aa03c72f280b143c36653d1a3a6032c0e293d0a80722ac0aa54018e621bb405f93670c250e5638f83949bff1a0c6ff53ff8d3e4ff631e86929e7f0c6479f53fb8b2a1ec221dc43b0baa13129fcc0f100654fde1f784d2a7eb0fa420c521987ee48629f9c96b07250b4e1e482d2a7e31f0470551b9803646e29f7c4931e3d4b5e96b8032a63709d413b931b0ca14fb628982cc9b1b07146c653eb8e2e19b2433d2cd10cd4fa6031806500d233329f3c1b1035633129ddd3b904e64eea9f2c55327c71c8409885a69fdb1c347f653e18b8a160a9efc73305dd4f7602580a485bf0b7c1a647598a8e18cc229864b09421d629edcdc70b7649d29ecce1d0bca16fc9ebc05b0af537062a58dc09e571a7c15683c1077a1be407d8f2b0d2d4f5631e91baa7a717b42c053d18e620682900c6f324014f3e18a8258a79b14342404ecfa79a099c1388ecea79b3aac1358e9a8daf1c9436b4f6b8bd6160a774c70520192e8e7748f5f0cae3daa5d0cba317d206345d04ba38316061c5d153cb87de106a9b8cab7005600740658fa907d64dc29e4cd59090e356a9e3c21d15394ee601d93b8a78b1c1c4e1475b84da1d6a235c06908d6212a9e1c02b08bd4f062e4817ea77f10cc22f53bd9b5a3e029ddd109065142e685c8074a77309cc03a53b7818e14ea9dac0f902694a7e285929ea75b00649d653b386a20eca9d8c1c502f90a760fe82c305391cfe17f873ea75f35546a790731aa54eb6017845ea75700c4017836321a944d60d6913520894ea632981fb047d37a61b68de8a74f0104049509d80ae427286ed0dd05ba085a106c20d062209629d2c511086a45a29d1c27f1f51002e0058011114d130621784c09f4f140430c473f8e7e3e9a9d0c6a305d94e7e25b8392a73b04c40a95397a72e4b34222539b80ba08ca9ccc24f01954e5e31f84770ce136fe3818dbf0dba1b6c85453958c0e4e4e28984bea6471afc4a1864aa5cb11342dd920da4ea19428d7c251071519660f4841686eb0dd432c5083a41a1a427ffc1e907da105a79fc63310aa21a4991864c8d1346bc3444f2380ba3a8a03dc70300f521be2d5886f25ca3a5a768c2b3054a0b22704c1b9010e420a48fc6651f5923f60358f22918f022418880ca842b0aec15b82150d211d4631192b08c3f14a48034567867e08ca251c907121e128c481861f11ca1c5449191370b621c8c44c884900da01ac2b3814b254e044c47688b70e520f2c80c45678b62073430d44a3920e187c4728715121e241c2d5856712461d44251461f920e243c491870d0b6639b41bc806f00da0e4437788c7123e1c8c4488899104a2124251890f11ea187c2928fd711f9187e036806b0c3d231e48389230e1a243c2d98e6d11ea01b403587230a56224444c88251092128c30fd36f0c3e22dc0e688c68947241c487806d00d6171c48184a302a137de31e863a98f3127c34848c78226052a32ac15d1f45162e7ff83b286f31c6c4728923121e1c64038806f00da0de42c58ed11bed162e38c87171e7d0de648385b30e021c247048723111e1c5c48b86550cae1c6c47287090e6e231c2c5837b06f231e43a348c78e6e1c5c48b86570e362394037806d118d) (ReplayFast.packedGroup 6 0x514e23084f0a89f02fc015847a9c031c0c700544b8116022470154338dea1be4335538184a20a4a43dc085011221ea944d28923794d4e8de81ef2512107a95bc085002e0224014823105d54a261f49283867a02aa93ac0bd017602ac20050e78dea439a8e2c3591df11ebe95a94448027004c3d78220a37b4ad426980aaa25b1c5c72150e5911605a427a50b9806200bc1b1507d8e1a3ff280dc02f0ac24ec41c94ffda4ea36d262cc6a51f3d30b60898b949807300c1548b48980700cc0bd92b697b30ab45bac0a305e12dce1e8900c92fb1ccc36647f58cea1ec434842cfa172078a08fcec5026222ac0a54045823e505c0808045124e2a041678b75152a300c201897d081a101c5b98bd90fe9300e0228a81282e047c1678a5108360fcc20d830f1246249ca1e4b758e6244b23fac70714e62a7422684030632248c39886ed03ae26240d38b7515520ce49278a8b26a605c474487f5080231a25bac6ff0a562dd44104bd98dd21bbc80d813104fe052a5b9c4030e623b14098814f0296170c4558a95034e075c4c4497d859e1c1c5398a9d18222dcc60785c3152a14ac2268aa9180a25f419f8ec5026230540ac814a92fb1bfc96d9010859f1cbc20f8a5112fa0b3c2e18a950a561b4455442cf98c610446084045823e505c0228bd9083e290c1cc8a19059e241c383890918b210446088c2d18053166383841f14860e6450c82cf120e24246318c59185b171c0e5860121212f6608f8045083e04043978bd914920e741cc897d136a287c09890e5029e1b542e18a9b0a562a325ecc11f008a505c20f81010e621cbc5ec8ec50262052ca1688ab286630a40d382f3178241f460a4bd9883e1cbc5ec86d518ca305464d8ca1082230b25ecc41f0e0e43948ee944d17b23ff44be50e58dd21bbc80d81310506052a7fec3991ffa28941cc945921c93ff637486ef28a525f6607841118c1011608f810112fa01140aa814b0b2e25f41cc8a19023e0404022814b02aa100c1ce8ffd0dd21bbc38385c7237a0e3412882811816074a8dec909061e18041bb404588060e741cc8ffd282e1ba4377807704fe0a14145804511c72e841c840458732100ca0b870723ba287c47388e3089a328461f8c151852320c0a081fb008a11845f3842101c647149c04ffd82021ba43778707135e3b148f289b5203604c4186814b11563ea41a28051089a0b045ee8c0505ae2ec2600c6eb0dd21a0c33c89a5850219d20e9cb9b03a6326a4bec11f282e04044d2897d02aa165c0a5497d8dde25f420d87991d8a284c13f828b17aa2e860a08ca092fb01ac18781cb12fa23e4a1e497d80d625f40988c0092fb072c187806b02021cc437486ef0e0e1cbc0a785c31ffa406c1f1827f11563ea40d3801b002e0064028817d2512032c27c8ba127da18144bb897912fe25f497389849ffb01ac600c3e90c1e512c9b949a5823e0404521841b180226940a74c01861e29e43838a651212040439886eb0dfe1cbc3768c01034225ec1bb85130d22176c53e8a7507d20fbc3198547145e28649628dde98030fbc60649a583960c3c48389090e0e032c30085c6859f101c2028c00823f513c4d282cf023e505c7fe50f1a1e221f27fecaa9039a3ff464b8c630d7a32927fec70714e62a742e18ffd152926961678a808e93113453942cf823e505c39782cf134a290c3a486d51942326c616ca4f0b8614ac5234749859e269447c8a43023e505c37486ef286630b480d8799049a1d22616ca490e0e29045ecca130e1e2f624d2c2cf023e0734a0b87070732515435d89a5185a477450c8a1f21ca170c50e8ffd8a5635b47fe50e5992e14ac2fe91bc985b1a0c33c90e5027e325c63180df18592696a2a839d023e515c4d29282a8af505c4d29456a8b3170c2958a1ca8af328464d852b0b8626ca4d2d417134951561ce811f282e1cbca2a86d5137626966508149134a086414a5455823e1cbca2a86d114fd51561cc86e90dde513c5129453a8a6406aa27c11f289b1cbc36854338e5e1b443415425891a307a872c6e90dde514c1c84bd9889a4fc23aec4b10d210b3e08f841907de0b3a3a4c6e90dde406c03781bd023e505c39780cb289e1b44a299456859f509408f84190dd21bb4a2882cf00d6052409e85a70a2a4dca167c11f0e5e513436894170806515c34182630cf20b3c09f8c9718c62e6406f9454859f194c1678c6117122f64872848d1856199462e42cf8ca6098ca0b82fd28b22dd45cb8be328723ca487287550eba30e483a874904fa50cc1948c250e1e0b3c80c545985fa140435e8c330f9e203c35b54579942319464d814901be2e6c13b94559e52442461954538d06094433c54518dde1cbc04480851df20bbc055544da84a047ca268418a89f505c652811f0e5e05245ce86d1194e327c33c8479091a323aa26c1bd07d20fc4a25943d0dd61ba4397806f00e21b44a108ca6a8971cbc45980aaa84b047ca0b872f17b6325c3689424a88f0fa41f794459c4202aaa12c1f5282729dc2958a7e985b194c13186e90dde0d941288c3b07220be4121813d20ca2e643aa8f2897b71c1c0fa85c6934b326c6148b9b1007123424994251915074e2468c8a823f200ca0b8ca11006326ca0b8bdb03a6098c09f814917ce2e6c07180d91e521d5483a8121023e0d94a098c7483a71cbc0e98ca10b86)))) (q (q (ReplayFast.packedGroup 6 0x14544dc8497091e321a4dccc73192d26b676287070442021403986e90dde05441c78391037a44ac720870703e2183c2e342218332410a08fc11f0e6221f404286e90dde0cfc1a08ec5004a1b2c316822102760e3c1c881cb0c0244aa110c341067e00943658ec5044201cc0a58bcd00da04b4246880f0a2a2f22110c11f10fa0b743af80730dd61c1c19f86a3020205542e18275136a26f44d689af0e1a1a4c9ed89b8823f21f403980b30e0e0cfc1a082212086055408f85c684430cfc1a08ec506ca1d7c13a887d05ba00ec03982c1232249540a5819717ae07f41108be917a6413406c8c56844309d401d909f0eae1ea41104bd797da2f5c5ff80d52099495638392058262171a8c8c341067e1d7c13a8ec510fa0b74042803b00e60cd40a9806d025a04c440788e318a6464489c8c96a3230d9437480d900ea14543aa90650e720e1461d8ca5111a3222471c8e323212f166538c8b0cae30fa43ec75f00761c1c19f82c1004a1b2c33f8653178a2ef464f80cd240a30e43328c87091231fc22d84c710fa1d8c85b941aa40b03349024bc5867e009433f875f01b212345e292550076506e13a8074a4ab123424b84930e0e0b043ab90ad10fa131c265845b18fa32049fd8c7a978b194c5e28bb30cca2e9c902c269218344348258e4aa087014c08c47f180ae1c1c3f84c758a26364a5f9c70728351d7e19f86a317e631d4012867f0ebe0b8c60e8c2528da50923afc7310e0e1d7c60e8c2508b6125c24684f5184e4fec60f475f8e621bac16082db28d61a4c63f84f9188e3214246830318f651a433292050ebe30bc63e90c104020a7a71cc05b023131d65f98c7505c6124c6124c7597e6110439886a309f231d42498bbc98eb0cfc35d80250926122433f8c25193e321c32982db18a24f541819205192210942668e38901f1a8c3b39131010a159c17840b3901e0cd4016833f0dd21bbc05980ed06823b141c8825b06ca03bc63a90fd005e006438386a317e6059463b803b04ea1184821849328f9410e5f7904d17b931dea128c24901f0cfc37486ef016603b41a08ec5071e042c63a802f0032008401386a301b20354066880f18af303c5f9c6cb0049203e39887071b3206f40fb8535177a118428984ef0145049e2c286150b8d02ce63a80730dde1bb4059812701fe06e40a541658cca1b32059c33f068251cc19f90fd18ea0cd4a3d802f003202cc612870708c2124c60e40b38dde1bb407f8341067e038487e8c7528520cd401080270ece51ec821802f003200b438386a328fe1184366867f290202cc3aa910d09261234617866518f502ce33f865309f641d4407816517e6145432986eb0dd21aec92a8365208a02cc35b4bf3990a310c2448665191d0596832907504d20594a188e4b1dfe0d9463b8bf318ad52062498bdca8ff31d419a8021004e1d9ca3d802f00321c1c2308c7f09121454643547d8912321a821c2c1015a036406a80cd179a303c5de813f05ba2f8c6288ec506ca411483a8c2504ea410aa3dc021004e44e2a14cc7500e60cfc1a09428a8ef1c1c29a8b3ca85351cc0a846178c2e3b7a63ac33f00323ea463a48e38b62238ca1454718dd21bbca3854758dde0e42a39c1291d8931d663a942d172d51bea3a8b78a85b1b2c5cd4c7586820cfc00c8ec5025200bc37486ef0e0e51bc230867f171a12145c786650721238e2d78a9487eb1a8c3664025a8de326c4718c8307ea0d0419f8ec50e0e009422d90290a6e31d279bcdb91b660bc263acbfb1736322c2478ca097f71bbc38385c70ab63c943cc43f5a8e6238ca3786eb0e0e0cfc19a83410d460b046418c9b17363b1422d940928da018c26384d90036005c01a805d1782329c6498691110e0bc40668505057e06a445483f5061231d2471c8e328de326c2448c8b06820cfc7628f37092a328437486ef066a50b41c78bfb010a3c92a16c50d0b3604b423d802b110d2fee4718bc1019a0d0419f8ec506ca51bc64d84891916143479b803d0dd21bbc19a86a317ce0e3c5fd82f128f6159c55b9477110d2fee16d91311852070c13a904d17f5238e37586e90dde0cfc1a086a317363b14a1688ab28e619ac1788c8b1b72121c471547b80620074732547986ca3b12a3bc1a90b0a2f9c0918bc100861104a39946f0e0e0b043c190ad28ea51dc224844b14d551de04a887d019e2e5c5c081eb238551d63c190ad017601c439883350d460b0426384f9012a21f406782d9170151cea37833f066a1a8c160942d11563ea402682f1002e007416b547187223b1216bc8ab0dd61ba464d8bc117a2221c0b48ab7025e19b42c28be7041a505c1b28ca105ae052460a546f8d46145c366546d80ae5022a35c7310e0e116c02e84f5085e1182a34c51709f22ec463d920510fa132c63e46b586061ad28bec3cf22f93a6e74d82751a11519e1e181c30779519698a84bf21721bf2a31c1c50ba606023c2c5470f0a1732a30c0fb02f9517e24684851a51517600d945b80621182935c55324d50df61e3835107aa0df27f9cff30ace21ea4aac7012021147604580890a39253e4a785af0b7225524a7c94b0b66253aa29c08b17d6021401580171f7a514aa2cc6f70de619aaa2bc5290c4151562a285af0ad9146604280870a3124f6393872912793fce04280891fe5159e00b80290ace08c28cdc3c72335) (q (ReplayFast.packedGroup 6 0x6d41d185b50245268601a8d57029240a47d48d611ab204f400e8d49036a35942488d5f1e6e2ada3e2d0d71a9d1abe3578122806b145401a432b91163572122c1b505f610140a48ca901ae09dc3e2908e84470b041954035806a003e6ad800f1ac900d60358d6f1aa642346a780350516355417f81fb04c608dc122823d0f66428c62586851aca1a1c6ae87b10b0a222c329813d1a9238d44d68d4a806b01ac6b78d5305fe42346a781fb029240a47d4813d1ac2356400b801d006a35246cc837304ce3554175823d05861ecc9e487a908f6088c3d3844d134109166a88373137100260da806506f600243b790b5217600341224009800e002474847c78d7a037c17a8315062635446a98bcf1716353c77f8fdf0f8d447617a830d061e35446ab820106f638d612290511c6934e66b280c90a02141c2828d5f1ab6357423b911d0c7a4f5469c85f30a7d44763038fe0a0b31aec35e853f1abd40ee1818d649e6f16141838f371ac642348748d4e9e6f1edc7ea8373024530de3328c3708f91df603580ca871312342478d5f0c4635821c0c3091ac90c0602e877c816f0204180876e816341641c08ca9016202dc27d81311c8e0d945cf9087279a11ec6ac86530e3e02e401e83831aa209bc81d4381828204c45cf813d1fba357c79b8d5707020e2472380b9156d41666af8fdd8a02359279bc1551a9a04c4096806d09f6358420384691c8f356c585c5071ac911a69b88ab72156391c2348b0a989f43546274f01835a05046a44e5d8cae3592720c2fd1ac9372620881e09b8b05046b04d3f827e3582639c6651ac52fee1418d62801f2fec09e8d4918e635540078d51050605246b090291a7b121c6ac4d27862a2fe2007c2fd0a0e2e2c32b837304861edc3dd8fd51012003c0904c7382b235640a484871ac12fee4dc858917f5315e246848b19522fee0a48d608f8f0b0c132832c8d6b1a1c62587c70fee1ad25fcce5d1f512fb613f92411f5110ee289843a91473f746a547ad81023c022ebc05d173e06a40d781ad0356355c6a48d4b0a1e188c2cb806d010e03d43098c0d0e6e175c1c082090f59000612188a320ca0004a0e4bd7a11a358a5c5c26504da358c5c58d4e979f358c2468b8ba11a32a25c0c4d9253d2bc635086ce937304f46a449ad8bb23f82471c1b30bb2352a407c5a30f611f3e82c8d488f6b448c6a4446b973e1cd20adc07f02ae071c036815b1952050409e8d611a9a122c24381ab1abe35646b1908d2052143c0ac8cd91a9e098c1418d551aa60b0c6a882f901b6419c77f846b0f9d056e0e38073091e12242468d611ab2357c09f85970a1e188c0ad8613003200bc07c845f09b20e4a3d6d0d500651d7e32b84230a0e11ca30bc0cb0a1e1b422d0c5a11a4e12347a945a1890a122469f42218e4a08822ccc3c9079a28a22c9c5990b261bf22cec59d0b42407a266c4cd04bd17d66128c1d099e2e92266d05f05290b5e96687b484431c9c3948af082cb17bc277411f9a7a3712059c0b31b9213346af40b3899e13246ae402586820cfc08f86171d8a03a45c086e90dde02cc1c8806d0376203c01286eb0dd21d7a059c617023e50b416b80e9023e185c5c08341067e02cc19a86a3044205943d6422197323b1437586ef0e0e3cdc6dc808504422e1c0a893d111c606ec4df838503e217d45c583bd0a2605fc5ce869317262dfc34383ad14711eb630b811f05ae2e645cb848b171d0b5e30b811f06820cfc0748b811d8a05145bd87ad05ae011243ec67f0d990b5e2c2870705ad1eb637486ef027e0e44037862b17f50b5e31285c683fb182c81240f38a2613ba074c33f068251e40e682d70c2e052c19f811f0c2e0b5c5be80f3172e07f405983350d461eb40b28f3704b603a401884fb08f91eb637486ef05ae0d0419f811f0c2e3b141c78b7d01e62e5c0fe80b30d462e3c27f80e91e6e09543d6805904611eb60fe833f023e185c3518f3716f203cc5cb80dd05ae2df4037833505822e0c17880410396203c28993ed1726458426583bb012a2dfc0c4911c81d306b406e870705ba410c0cb8b8716fe0204074874306062e7230bc33f06823b1419f81fd06d20b5c03786e90dde0cd4351838f1f52006c025825b05e2072c40793ed07ee45821b4c04f0ef90b5e0fe833f06823b141c2941481e703cc08f86cb05ae05045cd42d781e607f40e6836900de1434407833f05ae45ac3d6877c85af01bc286880f01761b2c28b811f067e0cd435182c10c2e00743d6804b028e0b5c17847ad803a2adc2c280350352047c5be814b0b86048c029805b28de470a30bd3a317350da636581fd023e1bac374833f066a19ac12d801b1f522e6a079c1cd067e185c43e87ad06d203cc3658ca090fb0734398862d03fa01bc43e89ad01e71c1c0798131167926b630b833f06823b1464b812d101e1454a038c8902b21214640487d8c2e0cfc0e687ad969a053a30bc1cd0c2e054a3bec205046107f637586e9067e0d040fe806d1d8a04b440794070ebf1454a21461780da0d0419f811f1d8a04b44078131039a2e641b494770c2e2e5a1b4c06d0e6218b429a81c9101d07f619f834128e1047e38380b310fa047c11082dd010a1d7c19f833506820b047628275135a04fc4df81bb026226e40c2819303e2238c6298bcf17f207f482083690efa1eb24dcc1f70a6a) (ReplayFast.packedGroup 6 0x357a008c0f51a9601fc05784fb061235440338773207e00446ab85151ab604a40ad40118042009c0b380110b2719cc203c0cb0367143c6af40119aca03d46a581b306123544033807f015e101c2c987730ede40fc402876d0b0a168c6ad865708e60044897476d8612354403380f51a9601fc05781b30b261dcc81f802f08fe356c32b836d214a435c5c5826f1a9e35547db8ca88b2703dc07a85070a0a356c6ae8fe32749101e38b8d6501ea352c0d983d306123544033807f01f203dc05780e1005e00b45cf86fd0c7a101c6a98201075a164c15186871aba1db43b8907102d617247e3476d81ee03d401785010a0e357c6ad8fe3156d164e03f80af01c21f0c85190710eda05ac28385050b92356c7f08d5c880f0efc15f430982520c221c3cbfb01b50c2607c80f7005a2e7c13083091ab60e1633386690df90c26016825905be2fec654850f0b250b7e013802102ce032a057cd651146222417a802d06120c0c17e8d571aa6355405789b905be0e068c8825a85bf0b34128869b0d3e0b7c1f182b6815f0bf46aa83811146222417a802d015e098412c8281225902be45183031aa61a3c17e8d550612355c1c08d5b111202bc17a802d173e0d941ae8385070e1bf46a4856301fa352c203866b18e632a421a89ad1abd31ce2448d591f4a164e2468d5e880f096c6d9826304fe353c654803b20990e0601382f50042059c1c08d5d0a22032a1c0c8a3111200b424f83811aae101c6b2830305fa354c6aa8f810d3e1a4482b8d62880f164c6548515004e101a638c021004e44ea2c9cc7111120e141ae802f0b26357c81d850d1aa60eec07f855f08f5164e6388889070e0d746b2888905fa164c6aa4c7191120bd40168c7304c1228e44482f5005a359417e8d55114626e68c88258914722246b283031aa6458418483f71aad22264dc8d508b3b22245cf859c911300c423f47df86b649cc9434593973e124c6ac90d5091a125c6ad8d631ac2415c332859308fd02de033867304de0db47f890bb016e06bc0da8d4d1a9204fc3eac4971ac111a66a88d5b03f639243db8fd52176141c1838067001e35340348d5f0ce611a46b081411e0235243b783730fa911a62458d5a886b0a2ca15429f851609fc33741e186060a7a06dc48d195101a617d8d5b001e353428784351ac23c04311853f1ac642343658d4f1aaa09c40078d4d0d96355406d8d6505fa141c8468d4f0d7601a4035816703c235444638d5301020b0c81a41e18d9635546b282fd211a07846a744359ac60bec6ad84351aaa056469e4435a11a353c28782fb1ab6390421a902904c60a0c6a88d6503c3003c6a6841103f6036c03581671c921edc85d87a30fa6419c1978d5320b2336430a8d57035e078221ad3c905f7003c6a6806b02ce145417d802f003a10b421a8d631112355445187df029e358420885a308d204d2451c01d1112355421a8d5d010610b46ac8d5f09fa228c2488d60914739040078d4d01b6302c78086651aca354435e80671096104413590b28fbf14542ca86230ea2184c7d586a10bc213da17dd25f05f6147e6398d50880f059c17a877c85f7145423d85a305f635921edd03f1c3d0bee0078d4d1a9206b479b416783520bec6a881671abe19cc1ed8ca9001e35340e481cb038a35246ab8d4b18e20c141bd807f0e86147c20343db82ce357c1ed8d5b092e124c6b0910f1ab11f169fd8d60880f101c89a467381b2037445143db8fbe059c6af84ff05f635440d481bf1a9a03740e581c51aae352c638830506f6448a0b3cd6302ce32a417d8d51173e19cc6aa82f907b519ce06380c505161b2c1a3853f1f164eda1edc7df038a352c0e58d5705f635441bd90ef20a20bec6a88167195242343e24167a4821f7c17d8d5106f60c140d4816707b6353406a904e82cf0bec6a88789207e09bc17d8d5106f6358c0d480c50ce643347f880d71a9e354c6aa82db02cd0e8e6d682be85f70e8c17d8d5504fe46827ecc0c70a7d30d606d80d7114735340078ca885f741b41d181cb1aae228c6548c351fb206a46a782fb06de1f7a61ac755186a41b4654506785ee0b0c833506d97f60e8a61ac3a31ac60a0413e8d551a9e2fe606b93b8914709f46b143db837606e44518d4885f7035c20282fb27760f6c16082c31aa60e9c3e843a3839241b46b18bf91aca35241d180c5186a4506332825a97f303145fc47df839235221d1cd5b06ca003c6a691411abe42346a787df0746355a8a0c0dd228249060e58d56a3430724836c1bf1a9241b46a651918502358a8a0c1a90612141c0e28d4b18e2448e03f8742a11f0b6c1a3506d839a046c0a54fdfa10e3562002c8a710960014a0e4e919f5232a271ac1c7026926e61838d648fbf0c5483688fc847b08f46ab826304ce09c48368d631aa2355418a89ad11fa357a11ec23d1abe1f7c1388d631aaa26b60ac89a1890a35623efc00f1a9a13fc06e836f080e46844d087890fbe0e7a4d0c00f1a9a06b40349045000e0e043b847dd8f6e42ec7ea876f0fab001c822423d86de003c6a68407035a0e8c6a881fb04ce0c143ea823c8747003c6a6840707a6358c1419141082e355413889a8806b0dbc6a4400f9ac6003c01a8d51048b0a0c61b801d1f5100d68468d4f1342098c01a8d5727061edc3ee8fd505163554202836d027a35241228d611aae))) (q (q (ReplayFast.packedGroup 6 0x4920d9c00f1a9a01a46af867302b635240d680651aca14047db8fa91a9e00740d98d5b186e35441b983070fba435a0d9c0691abe056c6a48467026608f42344175986a37220adc0691abe056c17d8d5a82b7122c6e2413397f640a44d041259ab635445e78d4f03f635942468e49195242ec00787d31a9a104461941219ac60a042ce914081c3302c3ea40af9a9206d43da407f8f9e32a2033c53b0bce14fa01ad0251a9500460338d5b161601fc1e28121006a352c0338d5b0022352405780e10042009c0b3914d1abe04946a681ad091a32a43be85131aba020c636412580fe008401a8d4b229a357c0338c571ab501fe090807f1aa2019c6ad80111a9202bc0ad81251aca195c0048d57061e0c4c6aa8d5317161f1c77f8d5f0f7620246d0875f1aba3e946ac41258192048403f8d5100ce356c0088d4901c202b43398c351abe3554099830b024a35946a987890cae0f6a0adcd6502b600d46a585d91aba1724090807f1aa2019c6ad80111a9202bc32b8009095a355c34383131aa5056e06481210022352407080ad0ce630d46af8d5502660c2c0928d651aa61e0c40881b2824301fc6a880671ab600446a481670b0a16246b081210ce630d41e28d5f1aaa032431181330616184c6b28d530cae387c76481b28243019c6ad80111a9216246b08585006a352c0108027024206b40da8d4d1aae05d416c815a82eb18940648fc307e205d48a941218022352403f8d5106e635940088d49015e03843a180671ab601fc6a88657006a352c0178081010624646a98d5d0a261764262868f239d01fe09083111aa6359404080af061a355461a80111a92019418a8d57036a1dd440b81b310961e7406480e102ce01fc6a6840918da06d42c2913d0c2506ce01a8d4b00ce356c2e485d9112a357203fc1210622354c04080af061a355461a80111a92019418a8d57036a1dd440b8d65019200d46a580671ab601fc2c285891ac2189412e8fc31aba172444a407f82420c346aa8c350022352418a8d57036a0c446a9808100fd04860908ca9006a352c07e802f00320084013802d173e2fec12c825b053a4bf2090c1b302410a763308d6284bb144ca1d41b380ce05ae2468d5a824300840138167080d01fe05780e118d9002e32b8b8b075e002c23940359aca00d46a880111a9206c403f80671ab602bc32b8507024205ac6aa8c3503660c24654837b04ba355a0b5c1210192019c6ad80351aa2195c0088d49036203840b3830b061e354c6ab911d075a0dec2c28589111a0c246b087b30ce6418c6af8f8f02d504861e280111a9200d46a88373061100d60168035024230d46aa830d0701048609080111a920b7c18a829d1aad0b7e03f80111a9206c40578157006a04840338d5b01c200b40b3826104b60d941ae8387216a03fc6af85850b12158c6b0850f0c46184a090c0671c8d00d60338d5b005a00d418a83c5024209641b28b0b05bd04861ee8d5502ae00d418a83c5002235240d8807f00ce356c03280af1aca04845fd850704fa32a44258d4f0eaa4ee21eec02d07ba46447da43dd80fe00446a481b1015e00d418a83c500ce356c1ee8d5f09fe03841b2874287bb00d401080271e490f16010802702ce164a01ac01102ae4d740168d63006a30d46aa82811f6a0d741c740359aae359401a830980ce356c28382df8022352403f81b101c202bc3a1429d836201fc03280af01c21dc47ea8035208904869ae94330cd61bdc07f40678242019c28f425d861e0c4c6aa8d53186a09b43d64067802235241b98066826700446a48021004e059c0994121805e048423e41339e4a355c895837b1aa1048603383650022352401680c904c203de1b98d5080cf14540088d49015e00bc00c816708f611f42c286530242357c0338ca9001e31c46a68fa9035a098c12786af1aa1019e0338d55186a00bc23e865308f602bc07b8fd50eb6147a090c2fb195200bc23d80f98b2a1f5207bc0111a9203842c2812080cf00446a480e1005e0b7c186830f061635446ab8d5308f611f42c286531c26414470f4035806a00466b2801100ce3554187830b061a355c6a98d5101ee1ecc07c865306da387a07cc0f70f6600440338d55061a35441878d570616354c07c8d5b06da223207cc0110192456a07bc0f51a9600440338d55061e355c1858d53075a0c346a882010eda032405780e1005e428c83182a302d61a1434385c9098a3572033c011019203e407b802f005a2e7c0338d51053a356c184838522d204cc12e4309853a356c0338d5100220324017824f08f90a7607a8d4b0022019c6a883151aae0c446a983ad0eda30d403f80af053a32a403185070ee21fcc20283dc853b03d46a5801100ce354418a8d570622354c1d680f7078a00646bf8d57001e35342048c3506320a746a7827b082e271a033c01900ce098c1368e90836730d432b8e5917ae353a033c02f00ce14042838d5f0366356a033c067186a1db400880f51a9601fc07c80f7015e00bc3b9903f0612355c3b680f51a9601fc00880c9005e472c6ad865721490c2606483131aa6080472483091ab51db600880c901ea352c07c80f7005e06ac6a6800f19520c246ad848f1a7d0c265cf85a31ac63f4c8b441b38b462ada008c0270042059c06580110ce606ca008c0f51a9600440d58d4d0a2a143c6ad815b98ae) (ReplayFast.packedGroup 6 0x35c84f8411286d162628584be8ac7068c02981a08a9302ec0fb452385324b2228fc8a50dc2192a27fc5b508da48fc7d044fd83ea1b9a26ec68b0fce0ec2261c6a3218503be077817e895b014c05144ab817211fa239ce9b04de099c67e446b8d3a3ae2234c6e91f7d10e6018908b0579102638b867e880f12dc82e43df8b7240621eec1cb11850f6e34f82ad05e10f1629486be875f1a847c443ad950a26c44f0854f150d0e261f1921b01ea0e3a1c3c3390d9d0e0e096835923590e0622c901686f7154c3cd93e50af60454086847710cd0cae2ae84770b4d0c2602c804f02a10c0635282f285f7179431642a38a16137c261429d811631d2007c00f1b1e35f41618d8884bb071498c423d838a40920bac5a1092634c20b5c1d7182645f20b4c6a30d4a14ea0b3c6312645058625085491b81056e34d93bf0d2104962208ffc824317043cd411d8d521afa07cc5af241103de19e841e81c343b40cf40dba3b6052a061c3cd26fd02de34f82ad0d2d02d625b8482816300cc7bf845727a502be34e86a5059102062f6809b08b213da03fc7270e0a4bea034c6a5125500d637c86f1071900461b683de801f003c77d82cb1d55003e16882c71d49002e2128d1a801312c4003c69d0599001627089d0800300046ad8515001200146af80011ab6001c65484931fbd00260028d5f0002356c00380f9195100160008d5b000e32a403480811aa209b461a80110ca63ebc6ac803d000a41ec40940058002356c28680110ca611f421093cd001235746b2816700e200140078cd91aa61a1c00584a9098e470c2d186271d7900460048d5d1aca00046ad850d02ce01c4002800f19b2354c34380811aa20804005806905f2001c654826d00223bfc3d987bb214620443fb82a30d660e9c35d853b098e12ac2e48161006900160048d5d0106001403480811aa20be461a80091aba020c0038ca900c6002c0008d5b04da194c7d78d59007a40ca002c00b00d202046a882f9000e32a41368c3500c60012007cd57036a35244618662801300046ad888b0ca602040008d5b00d201fc6ab800b1aa20be461a87b10b0a0024007407f8002356c2868071000e32a40b38cd9111603846ac84950f89002e0008d5b1fba357c0058d650a0a0caa005c1670002356c0388d650a0a357484284fb00d202046a882f9186a001c654826d001602bc6ab8cd91a721ec2005c0011ab600440b380b1181100060088167000202d403f800b0b0a02c409a4001800e32a40088167091e35840008365016e35242cb8134816f000404080f6800302046a880db1abe39740038ca900d209b417c82430f761fdc0008c351aca12246ac848f1ac2082c6a785d71a9a3ef435d86b6800302046a88e5d00d20be40038ca904da30d4008816700fe002c2c2813506ca0002005cb0b00d202046a882f9186a002c6b2407f80d202046a8800700fd02060038ca90102357c0b580811abe02dc06480071952358c48f81748103358c05b83111aa6020418a8d571aca0bd4034800719522e7c0618d5b0cca3f240b4888b087235742828687023a09f487a836525fe0e0c6a481b50e7904766a98c35000e32a46a78273080a41ca061c0b70622354c04083151aae359417a8069186a001c65480630a0e04740618d5d170210bc26c8fa50d0a117c471805d0ee6353c87d8c4a818702dc18a8d570622354c6b28069186a0c6434380c304c609f420293ae818702dc1888d531aca1a1c08e8507062a355c0648069186a0c6406183011a9e4ebc35a84090d76056a08ec007053a32a2070c25d27aa2e02061c00704ee32a205bc06f00d2001c6548167016e357c8428d5d01c2356c13b80c281c302dc6af806f02ce1434065802b1ac619940b440c3816e357c037806902ce127c28788c70196354c6b286870186143c11e40c39ac6354c61a86bb0d8a047434a8d4f04fa234205bcd63024a001c654866501c101a66aa8d63018601a46a8830d0cca0482034c007195209bc17d8d5f1aaa030c03880071952059c1848d4f0702354c1c380691aba022c065830f1aca355c28080b680d30c246a783811aa63554034838706f60bec6af80c300e2358c0038ca902ce127c27e80b71aae0c3c06588cf0cbe1a646b2868711a10e1e6aa851501850e0617d8d5f1aaa358c0038ca91e9e05d2184c2fb1abe3554034830886f70bec6af8d5500d2358c13182870502353c6a8830986121d548328e4b1ac90c260038ca90ce6443217dcd551ac61b2c061850d1aca059c03891311aa60c0c0338d91098e01a423584dd09c635746ac85050d0e1094254881510821ae216fc53b00ce3efa14ec4891ab1097626c853a82b735340038ca9091e14fc3158d608187056c6ad8d630d96030c11ec00719520e2429f41b38616423a0adc1251abd030e6ad80c9018602fc0038ca902ce1234203406980d235440ad8e5d1ab5056e6b1865302b6357c365867882eb124c6ac415b8ca6001c0708ca8826701c4065802b08f901a63298d63050201a433e8d5e80d3194c03481259ab6036e00380da80d30c340904007800e358a007c5a31a91001e0078d4d02b6352403281ad00d2357c339812504c60a2c14182891aaa35446a78e4108220dcc86b87b7217640fc7ea87a30fa641140ba832f000e148c3b941258366355417d8d5b00d2357c0998d511716)) (q (ReplayFast.packedGroup 6 0x354e33b852c9aa31b4433c4d4f8e02488a6a6c0172785352e295917c9a9302141754d3f805e007408c4d3da4be3b6269cc15d0a8e1fa63f493b29a633ec498a85a69a4b017488f4d21844e08a40194d1b9fce38e2462c0cd118927062a989c099eb483c51f4ce5951a26040eb8a4899531bd437786fb074531d62de8a1c98db31b44bf4c7384ce2ee2638d3b10bb531b61e58a3298af1c342a58723266a1632625c52502c130de2e0915e986b043408a803290cf04a44334c33a56a3fea3bac63d0ee927363ad89cc87130d741c44c2d8e0e49aa609c4b32035302634d90828a5b14b44614a6f818a29ba234c5e708d12fee16e92ba8b3b0c342ce4bd78bd6409a5e7c63d27d52e7e1a093a0972302eca004b818b824f92552c2672705231e03788c6953f1a8c9904a998d360b320e0c55327b1060e0e081828faf1c143eb4a918d464d22544c065209129f61839092858b1c94162452d9d0e14b2537c3f1260d05c62f1817094bf0d6c9434437885a10dc2c04a4d8f6242ac27a425d8bb2097251cc059201526162f3862c926b0164119492b80ae10bc270845e923b17647e345a18de643820bac1750b42123c24584871a4905d60ba891d092a1244697491d9e92125c690417582ea3d2a48dc31504bd238e394919a912b114c2dc93f08f8b1c04452901910a61b746b945cf8b7a49e4421884510a2224c8e88d7281d32a9c3e28a7d0e1a173c54885b301d23faa3e2caa7126a29343e283991446247448d83ff0c1e42423e2c5cf1522230c54f8aa7219e03a62e78a91125629bc54c88e3126a29340eb8985112a2a94553844d0f8a03a452f8a89081a27a23e2ca99125629bc2268aa711c624d452685cf1522075c4c282c922921f144f440e98d4211340e68b95013e3e7c08080e9233e0bcc414882b0432215444c91d10c9d27a696e83de92572a644718935149a173c54881d7130a22545528aa70e0e17b48028a7d0e1a24ac391889113a239bc52f49d190a21c046b986e1201926e630c85cd0a2e127c0b248e3926a29342e78a9103ae261455385b30b72400244ac5cf152214ac48f8aa70b9e2a444718a6f0b721c0449a8a4d13a2225420584111f2122564dc8a9f123e2a9c2e78a9111c629bc2dc8701126a293488883991446094444a87230e1a29f49a58a39078e21b244aca99154e173c54888e314de16e44488897249a1d3c52f86c30a2e2a6448f8aa70b9e2a444718a6f0b7224d444a87c1222a459a4e8c91f0b9e2a9c3808935149a27a43e292ce93732a9c2e78a9111c629bc2dc8fa1137222423bbc5450eed247e55385cf1522238c53785b90db61b8c96391491bb21c8c08088991092268449a8a4d0b9e2a440e681d71d122612471caa70e02173c5488935149a238c53e85c1200a26148b381d7123e297c2948607258e401a48fc553154e1c042e78a910ee216f4295891f0db63e42471c8e31702297a471c5cf15222a9c2d9870d0e4622644248b91130a2a9c39188991092225c3a785cf152224d452688e313a12e462e78a91154e16cc49a8a4d03ae26825c5c3190a2e1b0a5c0caa70e1a173c54885b30e462264424910696174cbc7b949378c624cac36c8936951311242e78a910dc615ac412884324f1278635180ea93a318847be81cd185a27a24e6cc59059124d649a8aa68f1b4034295878c926b24d42e78a91139a29f44e7c5b31fd924d62e78a91126a14ac55249cd8e32246c48e873907e20fcca1e49b99ada2a624d0c52b0c4124d649a891d1236268496391490c1a182c1f48ff90831268655389b914fa1c344d0901893732a9c4d089b90c0e4b1a4dcd0190e1e440451149ad8e1640624d0c5cf0f8a45944d083e9218926862e787c503de1b9a49ac5cf152216f455347cf8f9e3a5a495c5cf1de61f1248fc4411532246680c87230dc2378a471c5cf0a562a42468cdb90779233e12a82169147152c8094895a6fe2a622e7c5cf154d1e063828780911b1f3c8c94889a76a3a9c2be48178bd22e443c745cf9236247430186010b9e29341cc8a232122205a420c11302a9205e2e78a4d073238fc51148138b8a1d02402c71b252a0d641fb91c68b9f20142fb8a890bfa29f42a592c70e02204c4c28815103e28e441e83e92206173c37a91b4902b05743a248138c02246c48e93730f1d201630086031236247440281f110264a9c20f8a3926fa0f244f44813949a0f1c1cc8a392672288a404c3f70e71201648d891d130a459c86283d1254e4fd44f483331b251fde1fc83c08fcf121449a47d58e061f523eec47f1ec91f563188fcb1ae51f3e36c864a8f8f0ff471f417582ea3d823e2c9e907920f4451c82c913091f0e02e945b04651eee22d846100ae3f123dac07d00c641e23d6c06b061a4e8c00b82d88f13182c06547838c1618340654775859a1a6434f87d08ee718f432082be8ee317ac2bd476f851a1cfe18a82608403080439f476da7ba052a3afc18720211d6e34e8f9e8e871ca41a88882816b02d437b939e8e7b16cc7c946b9888241f235bc5ed034d1ad637784448d67033c0668ce48d5f06b43b5468f867e1b3a345c5b1202919f62aa84b727e61602005c505001518ae69284cb1a45175e2eb862b139d010e01b8041008633d2339c0b908f5198618a90e28cbf06b478d462b889227322ebc44d1399167613f825a8b27) (ReplayFast.packedGroup 6 0x1c9407448b78b821f22458d36f201227c2450c25d0d211d1632193928c571a6c36745718e721bc423544a387de37e2227c3cf0e89109e3938f9a8767115c3b8406f86160d2a036c62b196501ae2448eda80c318e458a4021925237a46f540158042005425140219246005421385a900c223b4080844f1206224441285711b621134010406180c239b445040218bee256a00ac8e51162240c4588923116e0184037806d00d6008400a83b30232052c0e68415071635d448785b91fd50ece48789230b720184036806b03de052c08083b30dbe1c8c448882511e90ece49185b9116e0c641d980610ada20a4415874f11321c8c38788cb068645b448548cb80c239b4465490b80c239b449c49078db61b8c6ec48c1889a230247ac6071aaa242a45bc8f5089e22dc47ac8f500c2008400a906f023123d6035806d0296073447681510b52243c49180611cda35d47f548ed80c201b403581f502950ece1d9892291cb170c21343b387360ecc47248b7894622c62e08e92914324b4391426584ca2e12446c3cb10291f8e1e58d3883c7259c16441df83c602b40ef47bf891239f23cac44d0c622232227c5c5084f0184036806b03ea054a1d9ce6d00c10ec62ef87be86f3172425f42038d5203a20b1c7271149041604f830080e31c14905406180e201bc03691370b42018408284a306f2169a082c06b00da248c0a981510bfa241c2da870d03e222dc0e681011cee23b42fb890b114245643ca4061a26e16a4038806f00da01ac9c6892300c2243c2518b810c0e240c48591cf122e3e848678891039a20947b9814a80c323d44918e7711da0f1c39488b100de01b438d8391069e0e2c1e985a923d601842fe85c5120e240c38685450e4622443f1882511060ecc1d88203020a17dc48541058a8a15aca2a8427089e05740b181049ee704046d84f5b86de0db46fe4e0d9c1a3b527a8c63d239d3cde2d78e969dcb0ad41e14ed980b64bca3c8c69f0f221e4a72cc703236539464f283d11301391e2aa87bc925b1c34387892c9b27112ca174d338f5a35049c88f62995309f4a104af1862632a2548c44b24191eb6772945f1a651db6606876c8cd308646df46679b724412297c5ed0b050fb60a490290b0505b69b9819a825f199c334824504f605b4097804d1f524e8c1258f371c8e1cbc367412f82da457c097852f0f5a09143138af1256104be122827b07da09fc79b816d22be11e41f6827f0a5e091472c812f029e170c578853887db457c2d1816d22be14bc23c8245029e170c29c86a107da2fb436743ed82da457c23c852f029e170c29c86a11f52005c455824504f601ac12b80cb0d9e19a41c1825708f2053c2e185390d42006c1f68345004a2a4439a84db153114be23c824500d61b4c13f830d17da3ea40988017009a16546c9814e870b1ccc863907682db457c035852f00ee092c76c80850066093c13f86670cd2083c23c812b0abe032c7a88f7302da46ac1c28e510a7e07ac2e1814e9ca302140358f5b23a63e043998e509f0309ec348816522c20bb49ee4f5b84f608ec84b86a5000e4584176416d8abe1cbc37787310bfe05b47ad4f73810a391c085872f0e6217fc7adc23b1f5613ba7a8ced900d614bc03b824b010a00cc12784790196182413f812b04a2083c24f859503960a742ff814f1eb6105c08092d523ae1e148ee4ed980d619a4333852f00ee09ec122827f0a2a11ec76c824b049e032c1078f7300d600cc0958f51028e391c61a85ff25aa328276cc0891db13dce035814302921e9c6c980890116512c175800f11ba236c46b844d1cb93d8604391849eb73dfc78d43ed87da106a693c707167a3282297d15f1a4e14bc0988b4d1ea316540a74d278a5e095c0358fa9002e457c23c8d928a5f2fb47628d2708310b4e3e682d288fb067c1649024841f0144a04842d0a5e3d44522847d0192098410782112566516a7a8c52f17da0144122827b00d6145421684610cd2502423d85530b8243dc086901f00663cde04480851db30bac00788d48a5f01447d4842d04a2497a1b4cf571eca12147b64095812a14ba13dc27b06d117562ea85132629002e408800a8ed31c842d38ed90df63cda04ac76901293d3e7bf85809e6f4bfc96b4f1b986a15fa07fc18101fd1cf6386873c9e0b09d484f4f01882a0d2277dc72723653b264ba91b724ba449c1568399252625c275eca3f079e25da716c44b261d37761e589889bab1e2c14641b19baa06ac0d88ddc9bab38b46ea4cc3a7ce335c0d68cc29c671a7c3228de785561a4a6edce331bce06ac6ed4e33836206b47194eb9855a444a748c1c307725182744c6430c8a30d2715cd31272604c43218e2b0d260edca324c2398463fba743c3e9077914267d08509259124a61b989289cbb3d6c78286871ea1396603593989c1b0dcc7064e4780d601349fc4e41a5621b4270fc1c70376106c99e477b8ef6067a709c19f034e178c99b477b9c9a060a0f3c73303cd063e3bd818e92d738ec4b594630af9372637a86f90cd9371627a905509dd36ce9f686129b1f362431890469b1318c46b94d7f855619149ac4d6587fa230a339c6730ce9358e2d8854b106535861558645042d357e22687d694631c9c3948a309abb1c0c9bb4d5b8a521b0a6accee7211242626abc553024217045c08c35085a15ea6aac5b91b61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7bc06d49d783de029495c41c7a1be071c0a949738552085a4b6c9d712da0f244b9526f83ea0552563c70d0e1e2b1a935ce470785497e0aa80ed02a52b46387870b15a149660cb814aa4ab493437d8d8ca49b05e42ed52278036089c9c3519f8d46467c5cf44cd899a0a4a5a2d227168948ee387923a95931c2c56452418396106a91fca11079227522ccc599268e27624ebc3d10796275a866c35121992b26386870f159148c68cf82eca45b1a94083476d8bda401408981ef034e1db40d0509f8e0e427a911c5c10aa617ac1d98c350241079e0f881e7045e0a822b5c6e30ad5486e2da85bb167d485e81f866ca41f106420d81e91fc5482e06292a0a4131f1c3018a0ca3d71c343858a7aa3bf4f740d3511987fe446212dcdb904b5476e02a8059034d474e308860f0f8e032a8d5c55f2355470e7bf91c2a3a307d4811841b1e4a18b28e5c1390b41471e062834684b7096c18682eca38730d478351b583d6052a8d6c53506ed46ae3909362a347075c94b51a1a61607da8cfd21705dd466e0288150a32f144c6e251918a66032a8c2c0c703ed3c5e2f28707022607c42e2852f0c5a3bcc11781a699db0cfc78b48d186b22344676515b8ece1b5257ac72915e9085610a8694969b053c5a6815285f717140fa82fa986f10dc61b51599efe1bf24d3c9a70792267a8a9c057034d45468938032a29b1c1c7bf901aa28304fc1c84b45a2a22d1289ec3c7145944ee096838aa2733c9436651378bd644c489ac57d0af6115c61a51318bd6155c7bf8c3508b2160a897c6410dee18fc61a857ca1cf0bb487382ee938307044e05127a7ae15f2891c1c10b7e270622f89c08cdf19b4337863f22bd1de60898778a2271554889511d8396032a420c1f1108143d639490f4a22b0d749af4e4f87ee393a889c70724ca372a81dc3cf14912bd63928af49dd30f3c774455d8aba40ea87dc5bf138143de1e8937e8a43145c29050f587924dfa877c6a3067e0bb2842c09f0bde068a831d063013e4212876c33d2045205e0f98dcd102d17462f785d09c8717a40f881a10306053a288ce430a220b32873c055046143866d682bc8fc31c0c3f04d398d3634e439c50cf8d36066c39c86f50de222841df495f92be03a258ac62b162a19fa6f4c69b0e2e18f46f48a98a19b0a648cb50c793c21c1c2f681e29b670f746d950c58cee1a842964ded8c0237b269ccd390e8942fe20b90b5866e032a859c71720f542be1d282eaa14b1c5c881509f8aa640ea849c3810065424619880caa11f422c23d912ca113183c06550858bda1f242be855924a539ee20a873880db01b473d84c9099e32d2827c113209d420e1f792752011413e2f687070e6a420c2f681ef209d420e2f693d309da431a831c5ed0f9215f42c185590aae418a83dc601125941e695680caa0ef16cc5a750738e1a3faa0b4c5ed0e0e07c439a85c50c5a18040b44b8b97163ad243ac2990d524b248ef8874a0e34eac22f47798ef202c2836c4b7000d419e21b90e6a0c7117c02b9252a0b30d2c17650578dee4d6a339c6f70df619ca828c1c32579413e71d81a0871317dc38d921b0712180c0bf416d8c1e05b2826c6011fc5412637a8e869e9f0fa42ee4015802a3d3a7b0c0151ec11da600a87689e37005478d4e89802a3a226abc0151aad28e600a8a389a4300546904c35802a30d2433c01510cd205e00a88168f0700543c15047802a48b21bdc01506f50a7600a829ca07f0054857503b802a496281ac015272d283600a8a0c82db00540b65027802a4212627c015189d3c8e00a8f228163005405842d7802a0b5a30bc0150c2d300e00a8c02a037005497e4b49802a2d22805c01526f9402600a93729c1300547045001802a4d327fdc01523a5043e00a810e9d47005475143e7802a0f9a6d1c0151b4527fe00a89fe9ff300549664ff1802a48c27f7c015255d35be00a8d6e9fdb00548984cd9802a33626b8c0151ae1366600a8d98910b00544424767802a1d9a1d2c01507490e8600a83a085b3005416c4f25802a3c927f3c01522993f8e00a8ff8819700540654033802a00ca7bfc0151efd3f8615687449fbf18ec15686f920ba09741e14fdd83ae0f3c8084fd58b5e1c347c04fd38c864c0a7e5c35907ee1e627e3c1090c7524ce0eb83cf12653f0e7df875b00453ebe10c93128f1300541eb84071f4a183415387889f4b1a8425b840708d608543788e7686e318c438883709177114c45d8f809f371044a2b4f8f88a6225445dc6dd0dbe22ec3254f81a49a382a6f6c0150b9614dc35086031bd93dce00a8e2106821a848b291a326e53cfe62c86e9004a04144a482071cda3a4e15f8e7786261ce2736c01518b2009443d89490dd61ba439c8c09054e42fa2e8c09f044a069424f85d09bd718f49b54de98f624daa169c2d30205378e352809f05e137663a78f3f0d8135d62a3842685a70b4c42c4d55802a180489c8dec9a730c4c10a85d527791d1682e8745237532ce1e4933e962b005446181cb0d364f549f68cd893d316e44f4495b802a1a6c366862b07ae1a4479286f10e7115960168564927344b45e78fb10ee924b600a937492530f1c72c492388a6396248bc70712cd243e156926f016d242e9a183489207240c1dd939e92071a7425b869491eb17847df48ed8dc2378c7d048e58dfa042600a81089197) (q (ReplayFast.packedGroup 6 0x1aa36ec8291056215444c87230dba192a593cb2716662d2a6eac23b1ba9400e14a92fb05213c7634e8690966711242268b32964f112c2268b269def18c45af4d1d9dee34725afc70321512d1e01785df097a31c2579c0c506912bbe804841892c31c9c3948af28f0b2d1c3c28b5e929f1c9c3948aee8b57253c4a989610b56255a776c4b50905345e29488209383112c22689f48b7f16fc87d842d1381019e0158461010a381404580bf00ce13c268ac2950cca0a325b5cf75167614945b54d078e3a40fc33a4cff99fe341a688cd171a22125424b8f1c9a2334542488d109a2f3bb468b4f438a1e14ea79ac0c9068d3bde7a184931e69370e745848d1cfd157677b9364823f18f4801855d006502ce059811f1b8530b631e8c2c9a8b3514975849509223502975cd29092e3d52914c4ef111634ca6a2cf571eda124c6a24f278d361fd269dc67f2711332e1b98ccb1a763c9c66651e1817a0d1a884c5eb09ed3b6e34f91e099ff33fc68284951db533fe24b849119fd414e7ba8b3b16a238545b5502f8d261a5404581089ee33ed49e7841c9e5b016c2304eeda7de3cb2683cd071dba124c7764ed7819e414a197c32f221201d2035c06b1dad3c2656490189cbb40b481784188d831aa43604e1f88ea032a0e3c1c71c3e105a687cd0f1cba12247844f6785b64baa770c1c70835387e0a98e1f21bd3b5e6828cff090a3402035c06b0926123476b406b80d63b8201cc039006e00026a3c2930e7e106269dc493091238623b7c76f0831343e69d8d0f0d0e351a7afc52b24513c364628f2900013bde7868ef69e133d9c7af86871e113cc67b88f310d7a3db2914d3050d8547b628a847b1826184a060c703018115460a18550a2eb11349889192a0371c143ff8855089a192c37287ee9b8f180c626c60116873594065468d8aaa1a3421785da944b0d646098ff893ab313481f901a874704146f1830b074517ce38d82510cee19ba28fc7291041004e8f691d90be6477400989d50bfa147a4eaca1910cb1c349ed46b98bfa28622f9d1d90026147c35c85f30e4a1c04992900d0882224487d8a190e1a16d439146b98b8a40140898a190d7214ba28fc51f23ba219496791d88a3f4b0c2de91d90a3e004c39289d5264a4064220870d266a28624eac51f0bd61c1c7df89728be74c0c509451f8e4a004c380851f13aa4c0c2f949d593aa4b0c90991d91f1e47724eac51f002640144ea89e11432287450a8a250a52273a4eac7250e0227542f9c7ff10aa484c8fd91d88a3f004c50943e18a523df21efc8911126214428f4013a3da0e6400941258112021417840ef88822d0a009c3e1002603bc09285fd2655049600985fd0026401407787250e1e25cc1ef40ef87c2004c09285fd0e1e48a46e3917511f24cbc2e085530bd615f491185f301dd4cd62e085530ee10496009870f200a0492995d25d24534cac38785c10aa617ac2bd844124514cbe9ed9170a6571c9438783de8be717ac2a9857b08821c3c2f99229a58648a42de8ffc87bf0f7c96143e187c217f400953238ece1b421f0c3e10b7a4b0a432d2c30b7247721f0c3e110c94bf68b88f811d79219638792c32452477444a921287c31c3c4328013200a1c3c391889110a20f82009c399002548ae2da8a54a26316ec53285b314d12c3682386d08e8f11041d84443817a0d22009c70f0026049691493db23b9004e91488f911e623dc521812512ea0e6c58685e50b8a1c9438787010b6a41f47c987230882112c22884431122223c2bd925710a244c43a381f906aa43dc00947478e4a18cc325922b0e8d371e81d8992961b04943878b0d258625d49148dc724cf40848aa4b738e4a2dca6e3c7231122214439291fb1b8e43dc92b91dd13b217ac93343e1a5fa45ca077c35f05520f0ca3380ee824b0f843878a43245216d49ed91dd02261714092852e9ba7374c2974b4384322e2a1efc3df23b90f86586870f07c2219639188910e4a1d32346c55516850f8638787231122219442892290c663e4c6da821908820f8434691fb24ad4c862209324a6330f3c4bf406f820a01bc6f153158a4a29828f4c2f123d20bca034ceb51d4601a2983c9a9043a27625c5cb8b02094c0e1e7897093ab0f344ea52ff8a56047297ed1fb1d792cbe2958b2ea113184484452fb861a09826ecc6a91bb10f861f092288fcf1aa43f3811c92e725cc92e50838b8a205a420c5c5108140d61f490829f1f16e47c74fc38bde3f0a62bc5b318ad3c061878f009e0b00ec782491f8e4a247a578c3b715e12f5e2ab8bd6902b1ca440a437b8e0e0dea28fc7030a3d1a2e393868aa0671c8481a467d80c640ca167c0d5059d164e13b859280f71c9403d43058bc219f2008c30500212f6634f8bd8a0fb16d483e52f381ae4eea96bd1bf1545300e95a8c0296934ad45a440618e2201821f0c3e10b311a366f1868d044918d622186350c954b3e9ed86df24c14b363798672a59316ec2da8abca57b0bcc1788331057d3c7e7a98f1f0d7a3d6295dc331051d4ae637e90d50aea4dea957c77f24720fc416c86d295bf11342258adea543026c02f46b98b6a1ae294fc3fb1ae30fe46b852878d7e3da43438f12a4f317dc1105273873628924ebc9dd079a29024b9c2c90b31092e125897281b7036c2f789d69477293c1e38a3a95631ca43928ab081b7) (ReplayFast.packedGroup 6 0xe249449023063249cc91d80e924962c5c3918ffd112e4efc3a786c080974a2402589c307120bec28785c503ea071c069404b875a4a240fa841b238e16a402588cd0c024022025c05317b20f6c025926ea38f4a24925923b03ea106c380872311220fa49cc8f8127750eb61c49289075a16a481181c7a3c2471c79a81f508360c3c3be85fd038d0eb61d693831ca222ec9bd43ada4761c8c44888510e02403439385f707594a2687692889db70cf434f8edb244e08ec3b747e78fce47ec52e5289a5120e249ebcf4305f54a2658b81f50bfa2b242fb92a712da2b96391901911221c9c394894f1ad22b92826c3372512032a1c4c1f50712511482683f30c023fc23c0c7170f01092e113824a968f15545a3468d8bbe1a328d5c02f23550e563208394a60718f465f52b38e0e4aca8cfc64326053bb63218eec8767155c1d94e2b8a2638aa6aac6a31aa932a66548682a0f317a483c444f8e4e113a77dc7031df53f9e381942686e31c0c1b84d8f8e06363a6b1c7271ac520561e5881486f717041bd4db38682467a673c69b1b6524a6394892892b733d453143ed82860fb227fc70d09fd0f9e04483e7046916261668e030e5e339a19dc95b0c561a6c1a0833b0d9a409c1f987390dea1ba47f3860d1fca16229e4d3c914c14eee4bb9377145547f64f189db1f1e2772826c6010c063f8c20c438987d24ad41c493f5209a031c9dd5059855a2f6482c805300320ec431d86f923fa1e4a9e8c3e322c9270e38389c2a7932a4c7c78a70a7874b7c07449c38d3e270a9dfca5d08a629b29decd6927054eee3d7841b03da3f8a9dcc02d02fd364e0478d92887b42e421e4fe98b763fa29dacb810cca11129b6c5bb089215aa0cfd3dd033d4c3e84492dd87fa093491252c7822614ba93cc0171ff64db2754c0991d51094e129825aa2a704448a9522b98f24c3a708d2c7203220148bb4a7ba4f245dc8f5870125ba1ffc3a780e91c2229ec91552dda4f24b72464c8f9073a2322601c3f7180620129d8cc3507613c6e2a985c11e354ebe88887250cce4b768bb90188ccf1c6c1fb8667252515ae380856b11221c8c36d92dc8ad720942b553ab8b7645c294cc8cb2031481692e90189f733ee46bd50e193ba3a5c4ef4cdd82320552467c5ed0032045c92947df8bda4a62339c1f30bd233722cfc155240a052a1cac35b119d0aee38f82351f2a0af415d90e1042603243ef83950b3e19ca588c14716214be6098815127c6014497c4aaf8e4e1ca455753a594de0aea9d1c9db079228aa9bec91f20324b142fe937ca743149c26b5273a4e626ea9ccc97926ee28b29cbc5f70e4e16ec53351a98b764e0a4d9d1a913654cce999839b18e94e461cd8a1496e71c044bb937716e628ac074938d87d2433a9c3c5bd13c528be2da8a2ea70727741e88978a6fb1c0480c900d0e1e28549ac8a1ca6f743c44bb53758b7a2a4a9b9c5bd14b14dc62de936b92fe0f444f153658b7a2a3a53dc5b50a4e047453d518b815642ca878c3d113b53e662de918a81a740d420b409581a60252462d0f11189157e2af8f98a0b32f6402b83da9f331c647cc91f69f8b07140654deb82aa05440dd813496471c9c533456b8ad64032129cdb904a641624abc69b1bd5252e929805516451e0631e8cbf1f8916ae2d589570f024064386894a9bff18f46ff53638bc2344a9afd35f0df93f1631e85d50df90e961d28fc4a6bf085c7bf45d58baa380a3d3c5c10f4d1fd631e87f4a6bb1ccc16642b38566032a9acc843220d2ae65698acd220e2ae29a6c6a909421a2296cc52b25b13a4e34d86d0958719fc3154aad9b5a3a4a273c3f111850cd63518335062648c417784e70da1263e38b869f059a1ce428983f30c2515b638088a52032209c36f870d0e1e15b455e488d8e021b7c386870f15862ab4446898e9567114c8d94aab956619545555349a6922b2c3888ad6a6931c4c38a8b5ca68f182c49653439402023c5954e778d36417434886f11ced4d067bf8f06a6234ffc46182a726214cf6295868a9f8b368c7e2532f8d420f5c8c88b0ca6571c6c88c495792ae254c2d580709cef39dc8714b2f8a4e2cba8cac7032329438e87187389ea7116c59e85c70a823d4a39fc73f0e7116264ad8d390b121bc48dd53118c06100257cc7290e4a2be2982c2350e7112fe34986950c8612fa981c4b90d21014e5ec805307b52cd6391889110a219447c98b0916694bee00b90caa5d70e4409c8290a19700ac23093689ce71c6c1fe90ca9af70d241464b598e1a1c2c5ac4aed8c5e3c72570c7170c7a230c57085fd0c0619d420087b10626380a570c7170cc21ce244ac7270e521b6c4a78ae515c222545764ce7a77a1ce22c4c69b0c561b349a080310b11001e34e8717000e1ec46f54b698e32181c69c47d18e2e1f42590c69d1f11267634e8106831f2c844ce8d7b031e2da23dfcce71ce6124c3df52d3818a0ae4a33525b88822e2a3ecc3cd0fb147d659083c715f1092e320824a9f1b023c7c647d18c7a32fc3e8866c9117222c34850fb819209826bdcb21079e2672021c0431af600ec65c50538afa1bcc92d4f53a0a62c9c7a950dfa79a1b32854d2d321bd3d368fa84f6964702949294afb96460f1c57d4b11a7ba2c42665c17505120da25a5d40d281d0da61b48b4b1eaa122c7a64b4b8922121c7b14b339996))) (q (ReplayFast.packedGroup 6 0x5ac47c801301522764047872b0e2e18044618ae11f2e0fec065472b843246fc3188b5f0cf22f0a029ca130e1e23e490a80130bfa1a6c2fb8a43153e47542da805285b70b6c1bd4453a2061c6456242db82d61cac1e58453045a46749fa910305b641223e2c3411a76459471086a309ce0fcc30b44538e560f2c229816b0432098c45c87c5067a4fd4636917b142223ac477870f078b16f41e248b986864fd4636896d14220f8c3878a3707a318c493b43c587a21c8c44b88990e9e21241e28d5b28ae3e9c17e898c8e57114c395845302d608644b2833d11712596229816b043225946df93750a4e364c9c3496588a605ac10c834311734fd4225888d1f9a22d63948a3288a7114c1e588b503ea4a9c8ce48b5a1da3d3c4b6445382d60864229822d20460b946df93c5272e22d450b4453917205ac10c931301d2114c0b548b982d608646df939708963f323d5d1b927350f8e33b938886f725c4387897502d608641f1837b01d218cc3d5927712fd1eae45c888486f725d44b883e30736259438788b902d60864229897f02da25ec2d987231122226442888491612441c1bd44538bfa07d417d85c50c02180c854904d051218ac29d43e382d608644bc83e308a625fc32885fd10ae25ec41580f886f725d44c187ab130d05ae1bd8a5b009705ac1bd804b12ee29e45468ce50e1a16cc7f5497780960dec8b9816b14f21c342da85bfa0321c9c2fb8a8482d705ac0258013144225dc1bd8701130203a41e79203108616fc94d8a8c82d70dec56d804b12ee264c510870113022a3467285c10a4a16f40b590072342326256dca2106f6012c2df91d8944325dc1bd898114d60f3c9b64993a0763b224c8c249088925de025837b132640ec4bb870123b216fc58c929b0b7a211442488930e461b6c40f497780960dec4c9903b26da2c1a1bdc04b06f63af41bd8977079e28844c8897a9443012c1bd8977079e3b248b385fd23f64c6442b85250b7a2124206862092ef012c4bb8a431323012c1bd917724ba112c83e8fe922ce41648b84977809617f42e78a4686f726441bd8d311f3228844bb8a5914aa075c8394a2180960dec51f499186f634c43808607132225dc52c937314ae075c393901093232884025837b1a62181c67a870113222bfc57e85bd0e4e406436f870b102a2c0490c8ada9a630dec2fe85f714aa295c38685b525152a0e52983ad14a9276e59e85ae86f7276c8bc89db144204c439090f11702170428a85af089622346a7860712222a0c0748d310e4e1f541bd9364a2f33e642d75161948e3e3c520437ba6ba0dea878d2d50b5d42be52390771485276e51090af0b7e276c4849208a15f17f49b689db14c941fe34f8dd48adf114c2b74edba3f644422dfc5bf1701375638d82510fe9355630183d70f8e35526c7c7070d36430c69c4a218096004c5108ebd24ba45dc82c9171275622ea5cfc5c91f612ae66fb93109443012c51092c3111a495a54fcd5314952886025925713c717f44d589db8b6a16ba4d5ca4307322862029cd89109e20b43938a43142611b42a5859106d6363a025d10100a6012c925488d8b7a16ba025d10100951cae99985ae8097014c069804b0b9e26ca349c9b707362882175c69b06261a4a029c05305d61c5c3959103229d1cae88089ab05d6014c0258b730e0222348bc8843111a1c3c55c42eb80a61cac728910105d51cae88080530096255439549ab80a6012c4aac5bd15191cae0298ad100961cac446c7232032225c394874f151a296c54d8a351ab60c649fa472b80a60d0c110d3f515a240643948a3480a7012c110872b2202255438b84e716e6440c636896d22f60cf4269841f07e6014c307860b111a40824c7ca11079625c24aac22100960bac3e2d3710f890bae19e84d305d63b6c9fa83f10d462e7c91382be8f8b25b488192a70e12073439188991092186c9b542218f8a139c110804b12aa0cf4269841f07e6014c3078f9892ab1f14025822116e61c042de89e3152629644bf89db011e207c40e89aa8f8b08842de822100962a3c52c87c51466440c476c7191f311f1639487d48d831ca45af42218d820cf402588ed0f8a139c269841f27ea0fcc0e680530c1e182c4c7822112a91f1636082eb0d824fdc19e8b9f1baa2a7a360c6c120fe1b6c386870f0f8a295450a813107de46ba360c8ed0d821c0483f86db0e16403452e9359154141fe3808723203224644488727089624049dd8a571c174fd4953833703d22f6630580ca8d83012c36086db0e161f1452e4b738e2e440c1a191010cee511495748ed809629644768b73151d23b64d6844b11d92dce52c87c513b71c5c394910314651b06391889107be112c5b989da87c725e47c7897685d719e419e86c1052a0a3c20c823b05d61e2c1f191609357296422593a0931b073c83f48cd94c229743d5c69b0cee1eaa360c33d0d3e48422d7c44b07be1c8c36d87c48097012c0fa93ca875b11347f443898a962052025c38927ae012a0e3d24b142e034c9628f810b5e26bc1cd8a188097012c9258a1701a616ec45d40d3a72226aa025c38927ae43b40258e51270646a406988bb0e1e43c44c640d3a3524ef4705404b8096071c2fe80d310e64df20e3c38914e24db453040d38e2e1804a25892c80a735bc857404ba51207d4025888508360fa4466404b8096) (q (ReplayFast.packedGroup 6 0x241c49740d380a603cc0698dcd2142205c19e88850b8609740e340d38ce6014c0f780f3083e25dc06987df05ce03aa339c0f300a609760f785ef013e068c0438df9254e0fcc20f890f0c16402a079c05304ba03cc40b85c30f1e42846e6876d038e19cc0e186df8c0242d212ec05301e61db496a805303de107c6fc83f301e6034c826830f254e49d412e860f112a1e0c36f4895883e18f433546df9592225439186df1121034e4d98a171f1e034a12ec0531bf20fcc0f7841f209a183c02981ef254e37e411a841f01e6171c12e828b1dc103ce079870700a63f0c827466b8e6e14544d2866a81e7233402981ef01e5260e34e80c90adb12c410a40f380a615b4079490782e6042c0d0456da54e02ac48340f381e6014c16480ab0ada1dfc0b685c720523b824b8cffd01d1243e2f790390346042c99b40f380a617bc079869d26d2241e34e841b083e3fd418783f31e3a12c406540f380a617bc16480ab0ada106c20f830f0d420fcc804919101e515b602982c9015617bc20d856d034225c4804456d80a6106c1f9841f0ada183c8269273136639c450b456d8216040496a82c9083608d41f9841f1d4e15b42e382631dc20a2c13f8e291de23c544839187204a395a483c41f08360fcc305904c8adb285c48789070ada269c1cd923e92ff19e491449798bde06849a8901692ef0cf483749718c1e30349b049658e5628e2497d08b197e0ad4019490382224cc2477c4b71e1d23b6a248c88919b014c3cdc601206a1e3a395c03123c51b7e8fe90f526fe2b9c8fe93a321ea22ec5164693919a4002229d3c91ab6294a07cca7714d203e452c42b387e60fc430b425d88b63d5c78a89c108962b7c22682991649014e12e8453258616f412e801300a60acc38787231122214434986df1bee23cc73a92d68dbf0974159870f0e4622441cc86df12e91a4e12e845325860acc3878723113221241cc89751122004c029925d13b243dc48c87270882308c8ea42b380a61a4c12e845300260acc39592c300261e6c4d5870d0e46224444c8837109223b43c4926691db23bc30d81d712e11e6e2f587070d3a17042008e050f350ace12e805308a64b0c92e88ed0d26004c6df821911d2240c4d592c520ee246439384410565240e2f587070aa6170409092230e32449c74482b506be407c9af48ed84ba4974349870708a64b0c02980130d3a259455789ad203241dc96b87091356234c9fe85531b5a488a36fcd5d14511a4e12e91dd0026014c34986df0e5737dc47992d7043224ba36fc25d0d73497428442b385664752349c25d22ee4774284c44d0ad5114e12e84530bfa16d44d5445384ba014c009899d00a6097400985f708a647548ee85fd13561c3428488f304324b92284c72704ba4812229c25d0bee17f44d5870d22ee4a2c8ea425d80a609742d484530d26440c1f488ed256a1422349d103162e1c64898445384ba014c22987070bd63efc4b680ab0d26014c47687070e063e642a993352446181c2208dad14624c948d980e926064d92349c70700a617ac7df80ab0b5214262fe85eb03ea180c300897688a7097458b92d484bb014c12e93f52206429495386f50dd21bc40df8e871fca3fb414b830b0eba03a44bc860b02fe00b415c833d24e61424349425d84ba1c3c02984530e0e17ac7df896d0e46224442888f90e56452480c445384ba1c3c38187231206224212ec6b90dbe114c36f805304ba1c1c2f593f522064a9c7df899d0dea06fc9558e871fda4a8c30593b884bb1b7c35c805327ea440c95386f50de21c2438c81bf1d0e3f941858fed0a1e1d7412e87231122182c0bf802d05720cf416e8a1709e211043e049798616344c1a085e1248d1d7634e875c8dbf1ae463a86de92cb014c34e8607096e1cac166885515924e3a36fc965155e263c38190190dbe25c450888151435259602989651562263c80c8607258925964c7869d0c0e12dc1668f090e52284235ccf4f12ca16d435c496580a6179c4b2870703ea171417d850f0bfa3efc30180ab12ed25964b28a230bee2abc4c785fd203203043868abc92cb014c4b2899d0bfa4b224b2c053133a25924bbc97711122d324bbc6032012413489449658bee2abc4c789652036285a4b2c98f0bee2abc02990ed0bfa001c784479b8d3a17ac3cd92231d12379a487ca170b7226ca481cd69273123e64b683c4856712dc2f0869d26d2183434a860b056523ce34e82ad07b6027477680851fde2d2494f84b10d2923be55a8aab131510060cd861112ce0cd420048eb8f1211ac37b86f112061ce2466c2b5169122e64ee844d21c11cae25b830508822bb432543d1a46621f21e2c703146240321bdc4b7016e243c37b890285b700bc0bf40a987a644a2029c0532426014c0548a150e1e05ac10c837b00a602a416d8653142a034c52c870f204223321bdc0e926e63e4a16dca5d0c62296450a870f02d6086493b40a980a62854387890102d6086444292e514a5014e0298403002602a41e880530806004c054840313c502a620183cf1d91014e16d921504c60dec0b5821911e623dc509870f00a64b0c0549155078a0f4644692c28153284c38788f900261a6c1e88a9e80a70b6c009837b00a6488434f93c522e23f542fe89aa80a70b6c009816b0432014c55c91bf0c622d7c39385f723ad014e1bd82db00a6) (ReplayFast.packedGroup 6 0x430c40241ff8cd205aa094cf9923d6004438d812906b609241138d6107220a440b5813902823dac2208970825307fc0b5805f02520a8e3058a251ce64cac065412983fe05ac02f8f7f08aa17ac3528011100a03fc01988ff17ae115c95e814712fe0a547d582a305ba343c074405f80ee017a07fc35d0252043499580fe83ff3e640ff43eb84322332008c3eb0022101481183410d05167e9ed8d552221101600888c924120fae00884050b3e0fac3bb87730d4618443e3860f23224c8a16bc1310e560c2416b8ff9205611123bbc1310b822e0433f93b508ee0d6c7fc8f1b186a466a1f5c011080a167c35187770ee622141a091651ffe0fac1c14885a5e21fce1d691e48ee70044202859f00860d049e891651ffe0fac83780cb02d636cc3b9867e8eef004420287071fae1dda3b9c207263e1dcc60447778f8a256c2e78ede8b3f3884464440580221a0a1d1d13125e23b7c8f2870d0eee1c8a1abc029002e08c2021c95b1dbe3e3c8f24011808617f40084043a7ee010c00883571fe60e3619f86a50c221f1c1c1d1910da10d5e008835700861a94033930e86af010c35280110bd64cd45c08daf08ae116433290d30cee38147fc40438022010c7f9833f0d461844194c7c70c2d07e62268a52808700440fc92d50086098c2a0832906620a1c145845b030a0b04844808701120214045890105e210143999132865319e400881f904a204c491283fd06522214844432984a248d49c5923725aa08641148357065224047fc8477239d0ca6225865110ae20341944357947636fa194c5270932119c8f941f9808640140084043802205ac10c8227050e09f4144934b008645dc0f2d2d51b7d010e09885c11702054c0a88fd10a9230d46ab84770e663542008c01106ae1a94021876110e606946f689e30cf1069602181a5013e131c13182c10b8e31645df88c51731069614582890209025e99c8f3e80874d3c0898b9503ca027c2f781a517ae1c1c38d89e10cf209442cf9219222a4d4469083a280230d5c4bb8357002237c44f18382802300441c685c708b60e0c33b85411f321c7c128911506ae061490c845306520a2c0ba87b11d52513c128845b19fe05d413182c1212211d422d865306ca00cc0fc8395048236743d98043215a101404b8cb91b4a124c6ca4405889601b467c8d948653171c22d85411f322a0c4ed844b1e3e28ea008c38d0b8e116c1c186770a823e641438289002102b62258a8280231c7c12891150ca6098c160836508a634446658cff05f2090c3db90bb0fe61f4c0088d1d07fa513c70f8d2080230be42028011015a0ca21c6c38304a20d5c08985ed269e0e3429ac673051a094446390910e3e044c88a921920c614d404c860b119d14d62f68113207e14d2339d34f0ce5231e2f68113025a41441c546738e3e094488a8077207e17b4089921920c614d661b91ce871b1c7c12891150cee089c1148d21207e00542168ca887070d5c33c86a3067e264c33985e90eca0e3413e824d04920bb450a82bf0706231c29a86d0942b1a8c8ab86eb142e17a43b28c092232231a1c6c6a3142e17a43b281f11fe60cfc6aa8a1504320a341768391071a050418991ad0c59285e3779156942b21cc8f58b348ce7264c339898e94273a4c9858616931f21cc8f58a83089625c2339c9930b8e21cc33c91eb15063e044c789db19da19ca4c7c9930cf20cfc8f5835704320a244c783591d724aa43c9498f90e62a0c4c78f810ce5270635187c708a6185a4c9c35713c219e22cfc69f0fe90d5e9fb83571326167c4e086a50bce284697d89e384a2114c62649c190e605ac10c8a831382263a2cfc9930cee0d5c4f186a50b3e019e00b80668b3f264c12884530e3e445490c835713c61a946ea88730cd228440fb859f0232410c00d91e8942301dc81f91ed239d278e439809d1506270645d917093270d5c33c833f134a264a4d3c12d2369269635189a50e361f1c47d91eb10e603a49ed91712531269604480170056021404593df1c45264e8f5835710e605ac10c8a83131e3e048b8498f90e636fa1abc3570cee263648b86a50749262e064918e874b17ac12884531baa262c2e285f70c0235941d984c5074a4da422080e920fa24224c5d2191baa45248bb87031f324064857870d14ee29fc6a5897a930f1c1c2aa8c1314be30d48494669a2ee19a248bc16b043248648bb931320fe03a204ec16b04323e646df405f813a045422c805e91ff422c01948fb9d261ce40e5919088ab17ac89a445387fe44ea1abc67924e219e438383570bca3bca223c5e5122d0d5e7cc816b03ff08648f587231122214446640f9952629fc3bb8a7081df29c45368b0901de3ab2073d1eb22621c8c44c8849112e1d3c448882510a21c0c1b280f908a63e043e08a3f14aa297447f88fb08aa111ca2a85450c622c2448388931122229444183c703fe039c1ab49078e4e1ca452b8e4f1455114e9e48a5314823e6c22948ef87ee4412466cb09239236fa44ac16b043247ac89892fd1b7d22160448d488f071a7493f87830d2503ce31e93d5153203cc76884b11ff503ce2f780f28f071a7422b84b502c91d862f78087005602f405f876126d11db60b983c28ec349e4230434b896a00ca153cde3020a0a9c1a54673a27a290212ec14702922e520e3c69d0bde1d8447740f39206)))) (q (q (ReplayFast.packedGroup 6 0x25c03785bd017247949679111008637fc107825708a9083e76f85bd017247949679111041e1654896420f817247942268edf0b7a04c46508f570c0e20148bb80c1222218f46ff912d251e083c71c815081733b7c46487070aa6297c2e7922312b501be03388c900de1a8c04b80110a5901be03392f11192025c008806f01721fcc12ec5e70e3e1714897866d04aa44da05cc5b50e1a256c7ea8a9123ca08640b4816a80df019c97887f300ce4bc43868edf0b6602b412e806f00ce4bc43868edf0b6602b42f58723112221444648097017209541988019005e043400a8441229a36d431e91108663025c05c825500ce4bc43868edf0b6602b435280110e0e4bc43868edf0b6602b4391889110a2232438f80f9222236d42208e110aaa261c90393b084bb1a940338edf25e2025c38f801104321cf488880f98a22423a05cc06725e21c3476f85b3015a232404b871f002244545e78e1111de261a056c72311322124448895b13a24a5c2069107149d019e04b801104a2019c19f828f045202b47f99032815b025c2f98067812e094400880671b921112033c0970e3e094488a801100ce02b40f88df102d202e4481903f157e1ec488f8224817302b4033816908b602e411480771d5102e604b8067015a37c438f8251222a004490b40ad80ce025c48b86a50bce26345084067812e1c7c12891150022019c05686a50bde027c70280b90b8e349c62c40b98bde1c7c82b927b0ef2293492440ad80ce3e6404b8011015a171c22d81f91ead02b638f8251222a415c9a781130bda49ec8dc80ad0ce60a42056c7071a42419c6274067812e1c7c12891150ca6004416083651f3202b435280f90b8e349c12e806701710976778826305223b0c03b81fb023209046e887b30f52410205cc2510e3e00441148d21207e2afc05c83590cd103e605686a5074a025a056c917012f025c2fe80f905ae4bc404b80ad0d4647ac00890df0b6a11b47b285c50b3e479207cc0ad0d46004434740ad812e03e405692f102d21fca056c09701f202b40f88b95021617a404f81a30e3617dc39c9339266d02b6008809701f205a422d80ad190637c40f8860322ae17dc99c8e0f05d20972153c24d06620a4a07cd1eb012e004407c92f10b6a1c8c4488825054e0b5c23683a323ca113479b43a38b8a0ecc3ee42d794960e744db42a782d6094e10c81fe81f347ac04b80110582098c07c84c70d4a179c129808501164bec9b484f50b8a110428b89090b6a36a439188c51da5094e04b80110c06094c12ec1291419094e04b80f90e36094c43991eb0022086412e8623054e110490642a78bce1a949148fc1028209eca3a90bc84bb025c07c825310e6179c352801119421cd202fc22900bd094e0088253012d096e3b891cb0b05094e2e283b30c0618040658e73025208a47fc40f9812e05ac113822904a6171407c802b017e35348b4853b1995094e0b5821923d621cc0fc920c81f3025c2e285e51efe4d048e1857b08661794383871b25720d642078a7a812f004404b83a3200a03e446480430ee60e8c04b900501f2010c04f85ef0d4a4794464818500220b04129872b05ae097487291a7089a1eb48688d29073a4c6c52742538d4a0a9c6f1825b04a62bc422240f9812e03e47f991d281f3098c04b83a3200a004416080f9098e027c96a8c5919422f0412e88c51735115635290050ec2422207cc0970746004407c91c51202401496a854108b607e42d78f550a4e28ea0fcc44b03f10e8e04b80110746232422a87730ba1096e3cc922506b6096a3b9c6a50c221f1c307919122b5174604b83a308aa1a942e8934b11a240ac12945d18746025c22a80e723ca113476f85b922ee15aa22ac8c9008605ac2e082d68747025c07c8029002e009c0158085011602fc8e28ff322ee391429f8b8108c243c427889008253093495d40f9a61e025a073c5eb1b5d025e8f580970052022400b8027010a04a49a78ff32262039c39186a500d2252444b80f90a2e0c64403412982523fcc04b4129812e47148f5801108aa025c8f58f990e46224442880ef0d4a17ac7024097812e04a435185d10ee6010c04f83a28ee717444f081288ba3025c76f92f10b6647ac391889110a203bc09480110d4612d638d87c70e721b341f5c3ff232104a604b8edf25e216cc8f581290d4a0fac2f7809f203a0e8a1f5d1eb012e3b7c97885b302521c8c44888510e064ebc466821907d64ddc479929114510fae8d2897481ff00cc7bf80fe82531c8c448885112b63b6c4ad872311222064428869f1ae6112c6c4862f24562a82077c3eb02d5025e3b980ef012e04a44c787e701df1dcc094913123d61c8c448889710a220dc3a780e70d4a027c07c80ef0f82110475a8b8b0a2e08643618dbf1612193420586e5096a3e4c58f44b5844a027c4b184b51a42042c2e88b1281df225c3a7889110a203ba3b9c1290ee6225419f89a4912b2254094898e912b1dcc3f3c33f002218aa3b9c129226247ac00887231122225c4288895119a086422a88f30d4a4a648e4918d1bb2459a22ad1310e4622443819177201a171c65141298252278422a87730eef1c1c62c4773a3d63e6439188970e9e2184448885112e2112c07487e714c1115609484058d3e03aa0ffc723112221445848a9114b904a609486a31f320d7493881fe86bb) (q (ReplayFast.packedGroup 6 0x242499a8b810b824e74220846700e6126a129c011000a471447c42178e0627220ffc251246904b60c38fa2800b4404002409d8226500c3ef4005800a17f40088005016202748f28edf0b7204b49838dbf03cb3f2c2cc412d80220014058809d23ca16e41ce92bf0a11027600285fd000a004405892d5013a29042268d690ad622442cc8fa12432292a04ec005002202c409692d50c0e02742268d690ad622442cc8fa124324a0204ec70313ae27745348a670e4e1ffc4d6874f14da4a9404e412d800a17f40968011000a02c48b08a3e825b00142fe812c83c70d6c4c8412d8022001405891fd079a04b40b5821903c904b6008800501624b548788a53120e406a058c0b101ce488c1ad8255088902c62a985c1200a1c1c098872102d60c246e5409da18a29c2002c09d000a221201ac28d1216039401a409d800a21cc04e80b123d61c8c4488d6923d61c8c447882d14da29942fb88a314cd02c66e3809d800a21cc04e801103fe47ac391889110a202c4350812d153e29042268eac825b004443991eb0e4622442e3870303c649740969299201a11344758b2283c7209445c80c316ee39ba058c87323d61c8c44880b1148e35b452040b18cf221cc8f58723112e1d3c2e380b104a611b40f18f6501d2422c23f41ff8be6004443992190b32001c8a481ff169e406c58241ff81d2078c5328a77089a27a20f1c70d0e464f6c44b8a7114d2436c4ee4005800a49c404e412da4ba0f7a002c12d25e21c34002809d00221a0c2da81e304ba0e8c23682d683c71c8c44b874f24ba3b7c05693071b7d04b6008809d03c6171489b8249025a19e42fb81ff013a171489b8219076611fc33c802d000a1c1c10b82570aea1c6c51c42578bd6096c2ae4217802249746df8703239a150c90083f70b6a28bc53a881512f507fe147821703fe473210bc28f052204e4072838a825b171489b824906b60ecc2f587070e3e09748979235131604b46d182170512095c0aa8601137d095e2e281371309085e124835b042e070490c82ba83c73e640f191eb0e4622444288263002200141b2839f1f3247ac39188970e9e218444888510cf2004492e870704a6095c10c83a511f21c6c1ac9019095602c42368c8c874b19e405886311d5a11b4220865d12d20ec411b81470521078e008800524ba027438f8251222a03cc1d281e3215d0e967cc801124ba1c0c0f187ff20321d3c386825283c7486451840f38e0e15544c380f3240e297c61a40f38e0e15544c3838106b22752002c09d0022044c5eb80051e2e3e640f1822d25e21c341d293071f26444407982d70cfe11fc2368eb681e71c7c0798a990f62255a1d2cf171f324bc41ce870d0e4622644248891106e3c5c76f86a102260e94220927b0762150c4dc89b0874b4afc48c41e3813a001400880f903c50e7e1d28f9923d61c8c44b88611496290c1cf863108da13fc3ed865d060e419486b41e39e2e3e648f5872311322124447882d1122078c78b8f990226110493d83b10a8620dc35083c5137229dc8098a8e878b29d48098a8683c71c8c44888511d5a4a0448c40f98e3e094433b905726b644543208778800b02740898011000a03e40f8884111560a8207cd2f10b6a1c3439188970e9e224442886831dbe02b498386511f261104888927b0d3a2c2437980f905ad02b61ce89bb254a267a002c09d002200147cc8011015a47ac391889110a2078c1d2cdbf16124a0212bcb090161078e008809d000a078c5238a430662293a0f1c0ad23d61c8c447882d112e1d3c4308011013a00140f184410c9249ec2a186f30df6095a056c011013a1c7c12880ad043236fc4778598866314ac4e74005822617140f88813128a44dc29786f71c860a840028023056a120a12bd1eb0022094c058846d0b22197408d82370721094e53f94131efa277a0f1c09d0022086405691eb0e46224444b88510e9e3ab452580b1951e279c9528aa0815b044c383871f015a094422c911501620e540e080230575070634e8dd4813b02740088873150616bc45d89d6813b482404e40ef8bca07c408991df1081027604e8f9901de47ac12980ef23d63e64008816b02261c8c0e08891250221446c492ca838317b438381e3038103be00880ef0be608b2077c707002205ac2f6825725e2256c077844b20fa259c96042578bda044c33b825105222c4482941c18e4622441ef8747078903be76f888d12b502b6128871f022649ec29786f70aae3e1c0a0898b1af5027600880ef1f3202740e0820f1dbe4bc438680ac841f17b438f8251222a095c146820f06620e948a9813f1e020e2a1d2c5ed02261c7c81f845f086e19d2198c1130e820554780920084af17b408993dd1622069c3a0813d1f0d083e93d81ff81ca48020e0c011013a17b4089871f045a444c12891152432252a04ed25d013903be00891eb0cf23e64391889110a203bc0ff821902a202b476f41518bda044c0a880771622374c3a0415185220a54126834881731a94172816a812f022404282ee80df22ac7d4805109f1019e13a88c480234404008405b8492089c147404390564942008c011012e019c464806f0262010c2e180b923ca16ec2268ca11eae0544796805b006211dc3b44151a052054205cc1c10bca40cc12a8d56808701bc03388c9012e004405c80430d4a12d40338edf0022) (ReplayFast.packedGroup 6 0x92c8ac405f851241fa02dc05b24e2004402d813b03820054351835d067e0014381805f01fe0ec4073c17d0896039a0becb2b132a2b8c1c48b2c81ff1104073caf904a5017e3e38a1280b7005400291b70022039c35285eb17ae048402f8ff9133a05c433c8c0315f205f412980ff0882092402d901723e21bdc86e417d80be0a8a0b8c05f0bd61c6c3818251222a3484019903f072a0a5c0748633264a1e94220849f239e2adc8bf40e7802a00148db870302e2039c0e080e9264a110422583b104ad039e0b88005002a46dc38d870304a24864229911502fa083c07387a704ae096e225820682e3001400a91b700221c0c34f825b038219e412e8171076202044b087d504ad09761ac83f70ad105c622080110d3e096c00a800502e225841294171a75a177c2aa87c918e205c425d860d0195096e38d870704a237541669225116e17047154253a36e095209dc33f0d4619dc36740e7800a00548db8441040d004600892710022005492e80050e06096c16a813b01ce0aea09dc10d022a1c6c92e870704a24864144903f000e4c14129813b0df6097209dc251022a1c6c3838dcb0ee204ec0a3838b051a0ff41a44253822a1c1c22b85751ff2094a16ac1150545096e00280110bd6005492e87030242096c15dca9515022a2c99e8aa884bb4d7c10c931301d1096e2aa83810545094e43381fe849b028488440f9a50a4422008c015000a497407c825b0e0e093412e8b630021093692e80f904b60934086811504a6497400842538e361554383872504a60d6447280e884a7363c57c40f9849a0a242f9825108a6497407c82528513078c5c084771869094e128870304ae112c1038bb51ea103e6086860701f10936126825284bb1c6c4048d3884a7497438d801104a620244b04253a4ba004437087c9076216a4220864b10ae2124129425b8a8219e40088b6b1939093612685f31aa61ccc090424d84a2486438d911508a605f4107925d0e06093412d87a704ad096e126925d2432094438d911508a605f410789610e06207c42487ff10aa35cc31782530b5215fc7c38fdb02a1095e5958b3b16622cb47ba868a84a72a545288a6323462622126d25d2432094438d911508a605f410789610e061ffc42a84410f56192c317824d04a601dc22f842d02a1094e7dc8154849b4974220932501d2443c7a8420f916e0ec4346860b210e3d42103d32501d1042638187ff10aa2c24551401184aa042400841c183c6154c2e087a723564be2084c7030ffe215412a8109161102060408b6681f3177c07c41098c9235cc53140f98e3e1c1c2aa90c30d4e18f437e8359006b31c43d88674802b00d44bb80350eee00d408985ed0e0e001438181090432089c11480151efe11049d6845f0e823c8c21984370e362784627854106b2054433c865110aa214443b817101f2258492987ff05d20b8457d86971eea4a1c8fa417187fa093410382a682a31c6c1288674821300d408990050bda1c1c38d89e10a8202bc33c810906b20fdc255838f02a214bc0a08d3282a3435422f807722a604fc4384109806a27840578679025204242a081130bda1c1c8318171275a054414a8149047a06820b8c71b022640142f6870724f61bec2ac932b095640946998149034105469d6889d24a5042608980f982e22f62057c2510a6900d6251803481032d8459b8b5d0a4a1a2a01ac0050e06054438d92db006a28140408a032226095a040d005140216c4393854b0d1622942958831141e404c07c8a0a806b1c6c089815117ae17b4002803502121bec73981c100460fdc94a80af0d261e0c8ed8e090101070608981510e36001401a81090df64cac88981c10a5e094c124914112f10706002911312c2086422092db1f99042638383811b9500d60898bd7041e00d401183f70d2500d60898bd7041e3fe4739932b0e3617b4084927b0a5e00541248e530b424c140a0869d13064cbc01a410984ae25840898bd7041e3fe499592db0e36401422081091efe0924729930503820952084c11317ae083c7fc90050e0e1d0437e862f0c96213c42c88350f9a096c3bc810904924e2c8a0814108fa0a34046831925de0b5212dd14502ae2a2c7d18a8084af044c5eb820f1ff239cc9958bd884a744944678f7e841f044c03b84592541081e0a0838a82a3001496d871b0e0e094c0a88219040e431c4b08d392626083c7e6420784324b6c38d81130bda1c1c12b857d0b061bec2ac8441189e3f34103929312c1095e38d8113200a1c1c3d5854124f61bec73982570cf212ac699814927ba1ada12bc219262648644b08d791f9a1754107c44b1671054638d870702a2431c69c92db200a1c0c5318a8115164c9c0744151841e19e40a842558e0646cc55142538c1a1f1c5ec401188962cda002d1010022001400b80290466094c12a89050b76241446a8017005208cc04280891be205ac2e583d90886361c2e189090e1a11344b842558bfa02142e288d5011237c40b585cb0886361c2da890884a700144888253120a16e40028253120a004435c80051222094c4828f8f1202004412a825712123f2c2cc893d2035095e2f7870d0e462244412945502024ab212ac5ef1222022c0448087075602d448489730592452483b4253800a24440088017005208cc05d8beb269e05ac0fb8253101622442de87230e1a))) (q (ReplayFast.packedGroup 6 0x540028a7914d62a7452d84491fd1005605780ad021217942e28603002a180401a8b430c06180433c82a7019502be0578109000a150459e8f530b8e054438687231122209453592ed14b5054622d8b55167e385459440af800a2a6c08480ad034a15042f68113000a2cbc0b8871f04a2445405782291a4240fc21b8150843b1c9c80341a5800a04248f7854122022a6c53c8a8d165e16c40b89219041e09220b8ca790cf22a5c2368bf71ec504269048005015a087435285ef013e04745468a790b62069412a85c702e21c7c1288671222a18fc0844171800a29e454685b10d4a05c42368a9684ab1ddc056421d815a1a94002910123de2a3453c85b1153614ac10e85c704aa16c433c8a971eda11b49e68f64843b00148808a8d14f216c48f780ad0d4a14ac10e8255a4323754124caf5139e266c8be8b1c843b0014546852b14f226744e78b6516b62db40308b6e815b08742fe80ac843b02b40988005220229e438685b5265216fa0f2c7270ea502c63938fdc815b02c405681e38262001488081e2815b474c00280ad02622a6c2f98b59267204c42de8723113221244488005015a440454d93290e0207948a4900c83cb1f1c38d80050e721a6c10a83ff0a264cbc94d8a5a83c726d41ce8a48815b001454681310b7a14ac056839d0e02098c88089d9063e1b0c43c88930e461b6c38692d903ca4bc2098c005153902b605680b1800a2a32056c0b122024afc09880ad25e23f2c0f187292522271a0f1c5bd0e0209244d440ad8b7a1aec3868723112e1d3c05689a8826302c400289d28163440412a85bd0e020014994821d1f964b7409881e301620adc144825103fe48949c5834f07a60a8c8a4824913de2c6c2748adc85473d4465f8e0308ee4e52144c0051f9616f454b870b0c0e2b9210ec005265216f4380821d2432083c8a4907704922c3a107c2511baa3d443978515041d087699485bd0e0214ac35d8679152e08748f58fa12032226464e8849279a1884646841108da2c3a12ad1010a560952124c52b0492208212ad2db000a47bc58e8a090642087490c851f15ed087635d867910423eec64e40119d4613d2002c005124e482400880050546440410e82d3147a1ca412a82bf13c20a2453942bf800a440400882a3043a0b4c51e825514a226f476f870313120afc0eb9111262609c447183d31c7d0a263a492d505110b4e88d8666857f1c6c39c83ff057e183c3b38b14857f1c6c39c83ff04ba0afc3c4860b0ece14e474942bf8e361ce41ff86a319ce184c287887c85770c64471421d8022440476f82a3000a4ce496d8a51137a27ac18e821d0e360b543e38703147a0b4c074869b057e0aec10a8a730c0e127c6ba8a8a85ab26246de81d70ff236ac20942bfa00a0aee3e38de9068a2b0a151c2bb22020afc0028a95155214ac0028aa9152a004419186c310fe212443b8a510546103430e42a3800a2aa438182a320190afe0088005147a0954394832315522a54381886c85770014008822d155226f44f5831f043a44041a686831d550a8e12e891e84b711346b6825a85131fbc37287e084b7202c98d849c84af3d342a04255878e2942129c15d1515045e2f681171db24f4a125c69d096214c46e24249882246c2107c2510e3637547a8869f0f624b342c4412988962c2c6c4405ba39a117c2bf401180220014493401180b617f400281291546004453987951501070652883c71479063e2a285ad24c104a66e3805ba202016a073cddd147902064f583c91479017e295861925ea1afa02dc00501ce020454a801125b6016c0c7838d1546294496a8a63081a3624996929680b7001400880e70e92017c2f9805b1051020607380050252078c040818f1f96183c308904703820e34551870314c628f43948ab283833f2c3e38721056e07042268206838323ec3038744831f04c439082510cee4e2c336413b8cee4e02094c129027505f631887ce82e317bc04f81a5023a3d9209dc0e7000a02042f98a95154618c412a80438086192a040c0110101018603092fe82530044002874882133484084411d8f62293427b4109852201dc90b40f38c8634f2073c011000a2aa45398e711529017e539805f1d2e2a02040c00514e5010e371804310ad018642d806080bf2a548a18a7280b721547568aa2802348240084035828614ec31640159e0e1bec3018e7314190046880808124e2004402d80350102039c2f586a5022a040400a80050e3646dc33c82a316c6042410c812901e600c41d98147100a2d8c33c870300be094c22082bf12fe3eac7ec90271a1d03ce08a8c351ff2092497540e7a11603ca040c7c72112004400a80810d46016c01a8005023a0d7438184c301cd047619f810d022a1c1c07985570e361ce4472837f1381020600280150022016c01a80810a821c0c8db867916d603a464e93250ffe112c3a78b37023a2cea07fcdad16e9020634f8e8901e602044458b8081031c0c12e91b7168e02040be89610fa903ce0868115186a34847fc8d7e806b001400a805b021a00d40798011022a40fc07f91b7051209440808703133a05c41d9814700be04ec7d7828c82770944229909108ea054202fc96123f2063a01ac015000a004402d8115021a40fc07f91b705120944381805f006a096c0be4035821a1c7c2ef8555006903fe38f870706b2) (q (ReplayFast.packedGroup 6 0x149a9838d00120a2c140828700060cf41c5800d1cfa3a046748e631cb6378406c830706e6082a006c009051607bc19e841b039600141c5814b02260d0c19b834f26a60e3460080030f7e0a041438185001a12346f28e8d1cbe399c1b9845b0076195c26385ef015a42746bb400d80120a2c0f7833d0836072c002838b0296044c9a990b509f60d0c19b834f071a300400187bf06fe0a04143818504c633c46758ce119c6331422d842903f639241838657098e17bc3d98c730e6a3cb440890ad19ae13b401884a9195e2f2c34386b3274d00261a1833703de0d3c0018389071a39fc7458dc3091633bc0358e8e80070cdc1a181ef069e000c1458009067a020c1b4800d27ba1f7c22d400d80060a2c1a1833703de0d3c004808306d2205c1bf827f053e00347db818504c6100c04980dd013601b42f781ef193603f47a2406d86860a2c004800d102e0cdc0f7834f06d201b424580e080db17bc0f78f3900da03f639a89cd09da182c48740e186860cdc0f7834f051609fc00480dd0bde0da440b8ca1000a1cd41ae84ed06e640e409c8e2881bb3b8c777848b1de1026e04d8f631ed23dbc7b6800506da195c53e85b515ad026e0d7835881273b0c760848b1d6d020e001806b866e0d0c0f7834f00ee0a2c004833d001a01ac04192a7018e07f2041c1ef066e0cf41bf80770516002414f800d018e0d0c1a7806b010617bc016802f01f63e0c04d872f0d3a024c20d409b866e0cf41bf80770516002414f800d018e0d0c0f7834f00d6026c04140db9eb6383204dc02f01d6026a041c14703de2c449ee87330e6217a42e9841b0262020c016802f02e603f410a80938c8e1cdc37e40839c2611f41dd869480d707bc0cf806b028e0382035c1ef029e0da4085811328ba3f3c22d8431102e17bc0d184ed0eca169c6938734801b0cdc1a181ef069e01dc145800906ca07bc043802b017602fc28c8931074211740a38368801309fc145833703de0cf428a8df9039604ca001c33d1bf2000c28a9034800737e40e58337067a00149a980032112036a001cdf9039600149a990b509f60d0c19b81ef069e0dfc0c2833d04c6100c0a5839f035a00243578003007600dc01e90eb06e600340358083072a40b47714083850e0a0474a406d9802322a035cd9b190e3d240ce909c801b1234006902d050e3bba006c48d04c60e741408e988013100c0f7837f06860cdc1a78df9000a4d4c0e590b509f6052c1cf81130222042c13180091a8634bc69b8083001a33ec0358d05050234cca2e9003207e19aa035c1ad03f60c1c32b88a71772033c1c78cda801b0a1c6a04009880607bc1bf8343066e0d3c6fc800526a6072c85a84fb02960e7c0d693e9030a098c06e903d0f421e7484090bb001201ac006806d04f20a0467e400d86e6048c822846d001a0902036ccf3050e3422035cd351a5a33dc1d48307205a3402004c403030a07bc1bf8343066e0d3c6fc800526a6072c85a84fb02960e7c0d6903d0f3a037408993e9067a01ac69a8d2d07520c1c1818d011a160a043c58f951a66002422d406b880606140f7837f06860cdc1a78df9000a4d4c0e590b509f6052c1cf81ad207a1e7c85687a121021e7406e81530b52044c088810127d20cf403583a300da024a1d1c0030082411465d8373074501ae1a183ab090a0cf4052819d074a020c425873509da1eb46958281060e01aa1d5cc0117350e965c990951a45024e0f781850686068c2f485e3074a024c293852509961e121d2ccad1976442c1d1c281196101b60c2903d0f3a03740cb806d196a32ec65e828107520c1c658406da07a1e7c85680dd0126076c26384cb00da0b2c8a38bcb1a190e7e0c28263073e33546678cd1199a020c06e8cd3050e0a046638cc903f60c1c7248657114e1ecc3db8cc3215a1e8c0cb81df195614949d3439f830a098c06a83a3091a0e7c01d8f050ed60b3c3ab81ab0a4a42b46eb8093032e35aa1d1c2631c4e38647128287050237cc6fd8f0503f6412c724439f891a37bc1438e1a873b1dac01d8ec0872b40f43d090b71e0a3ada1a7c50f069e1e3c29f434f83963c946e6834e826704cc85a8dc9010e4d4c0cf81fe871f065c65b438d83de14541b2438b8b2e036a1c4c00526a5036e09a8ea70032036a1bfc1ef0116144c1b2d24121690d7650e852b06b72b640698ad286b32a9482d903c833f04e43dc8139033d0d3e04380bf074214f21a6c22d18520ca64de93c713d50c8e79d8988863f072c66c431d800a4852184cdc319dd0ba6002813482cb0014762409b8bde13d40b2809b08c10b4e169800505af034c00942d5810a022c27a42d3800a1a6c31e851d0a5a034c33b9214857f001400942a7800a4b5a151c3e9270902de3c986f9016d0a863198f85243e20e2144c1771d06095637783c284a3029c5d542498c661c948ca41e38f624f3452284ee834b044c0f882a082e3044c9f0416fa00a3afc193415187720d8a098c3b918dd04262b2820881ff136c0b740afa5a605fc93e40ada8620334a0c87b2802b00b400c8232800b00540028914802b00540f14035841203fa00ad30f015a005401a86a3067e180c1944035800a2a3401a8a5b000a04c453c870d0b661c8c44c8849253500d60988005002a29e43868a8d0b661c8c447882d015a1a8c6a98a9724e23a7c53540158212) (ReplayFast.packedGroup 6 0x2074237408f94c6262404789ea866329cc8078a8a864f00144738925073223dc002892501a6244a18ecf770a961c4423685b125190b4e381872c833b39b47f0412b8f260d847e340f38c1e181c0cd861119b212fa078c395000a034c02980f10126401400680f30662042a079c00501a616f402980f101264014006870d0e46224442882d705a627841f58d8908da0c7462b83e5078d03c62de800501a611341d6800d0c0e0f1c36e900e81db1a848644035932a2c0c0eb8b30806701b454e401f803e1014099401f8e0e154c38c8133003e05bc01986071c660c9c002838f0b8200d4076838f06c604ac07991f6806b17041938707000a04cc0b7838f0aa6016a019c01f064e1c1c002813302de0e3c34f871928960b3431e8e33006603c42e09223033a157a00fc00502de04cc383838f003e512c7198f1a803f0014099816f0e0e0e3c00f92b3064e1a7c38c85530b824cd43d3803501da0d8a00fc63d0c8a170478d801f1a790c9e00d8017244604cc002816f0e0e12c420091ef0c0e45dc2fe8327063212d44b08b6b09890c9e00d83270036005c1e044b18e0e04cc34f873502da0e2600b84b082df04cc4ce860702660ab434f860f097d04ce0b78005200a004c356813282df4014493816f0e320e221e0c5c10aa600748938f1b0e6646021c4cf9721110c9e042801d00ae3c6a0b7c5c10bfa1c642a9870715f2039c0998389078205bc00d8209006a458c2f58d13152a0c648f7886d060d05be2e083c102de021489b8327095a1e9a193c0850b8244dc19343c18e32154c3838aac82df17041c48719000a1c1c17882ef02de1e9c75f84da87131a941e0416f821a04542e085fd0e3200142a9870704123edc1c48231067e0a1c2a090711a8904ce2e08719000a154c383922d155a0f0439a816f05e24f7c19e84dd021a04ca26ec7070e321e9c26dc05d20e105be2e0922d095a05bc3d343c18e3200142a987070e66449c838857a85b72d2416d83c084a7094c51e44d7a1f20bca265d1b700a645ca262c821060d12ee19f8164896300a425844b580a601b2095c12b238200cc75180b7003d041675a8225020a142c85343898aa617ac352838923d238142b3809689630214044873327be22bc092434b81160d2a257c7b1156e13c2180c45b08c2015c18040a38142458c05144ab90e229146a240ed81da34f407844a389b21a4223ec47f090200c487d44779b321ce223ac5b5000a0b5c53c44598b7a49b222bc33d140d11561e48e2e88a701746e544379546001406982a68867001450c44138062422c951440d8a5635b46b3412d825a186a203d38d05910ffe1eb816c82a303ec0a840f38c7a03ca125c5e704950ff600289aa87d700148df43e581c23e9218ec00524250446088831c82e317b40b843df8d361b321eccac926910d1e1a38aa8879b0014a2043c7800a475a03ec07d1dad0f1639290cc8757499422f43a99a3e09bc76a43a5873e2a5400283a381a62a321cfc00525850e7600289b2860b15541d88963060a065c9cf4395800a034c96143939c0222f426487e0871f42e47e9438d853a1dd489f438b9b564cfa1bfd343132d0d965cd83179916122464142af8a4e3624225895909ad091e54582471501080e1018aa8848f091c531404b898e012a152d1930db2362212ac52509ae25646c442479b8203a20bcc01323ae495c2508aa68247001405540f99fc60592070c5e10d420abc20380e1096624748ff40e1855e048c2f080f901c20314004817882471a842f0824681c303e48c882af080e03842f086a104aa0f940b240f9855e101c350812301f217846e242558e6a1bbc1de40e1855e048c35085e106ca03e407083870c1a0a948c88247802e2fac865417982f248bc92640e18d420abc2f080e10e6a1bbc74340e1a672004c07040f982ee09548cc40e18bc21a84070860d05aa182c58640e186ca0abc2f086a1024614dc36580e10c0e18340fb837f17d6155414f919107260fe40bd8c0d062e0a0c1238389029615dc07c4389876645421bfc5370a2e4b6c8f788cb167a207c80a882b14d22d5c8c98b64855f0dfc25b85e10d421764257808902461cd4377927d1b1a0abc8c892ab0da20e0e823816486ff1a842f087350dda178492686e901120dfc7cb919086ff1bb478781230bc20a963508dc482471a842f0836524aa1cd47f9802502460bb4152838282470d9435085e10e6a3fcc92a837f054a0b84091437f804a1bbc35083bd0da214cc94f43658d4217842ec84af0e6a1bbc6c683bf19b20f0a1aec005144d07b60f684e714190d661e4829906a21c4c31c86a90a46196c26e4357843224ea1a7c0051f6a4f3c20c43479536042e0858307800a455214fc7c70d421b441f58e3e84831c0c21342158d3e1a4207ec5e301f9082e20f841b03fb0c3c1a341c79dde3dbc32b8f62835f0eec98f41a38c4e4ac20cfc5c9098906762178f3d1f610556278917f212d053e16888c482670d5c4b2413197a21cd2091d1911e65044600280d32495042e00280d281fb05dc3c840e1838e0b2206ec5ad001902b666c8738813700146814093800a4772041c00524ad01b600291d880d70e6c540400d800a26ac54040098a1e4472001c34303de00149a9838d00120a2c14080032152497c0aa81111a0e19e2001c1ef0836072c1a18337069e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc0698946816b094c30382150bee1784135808701122fac5c89367016a232c47a854312da16aa135c5f701e2181c1338475000a096e563825b0e45099e30590090ae1096e10a8af51122094c8a7874c8007000c83742538c1a182c0028111209a41ba11cc4d30041085e23a9018842b0fa495a8e0b0639082617f83031cd507f616d86cc83b71b3c89c8738837703fc36841b38d960a7a0cad40501961b3c187873883271c1c1048453126a15fa0c4c1931fa1060e375942083030c9c33e4139864e418207ac3271e81036e193874a81ab0c9c39d40bd864e226a056c327206d017e31e8f26809b1804056400984c60014026802112364f3c014816500be002204ed3fd0e5e1e02026c263009a0274341407d9c6a052a031c52b2629013604e83eb009a09ac133836d00c601f405e83a91f6e3c6205ec04d07d602f404e826706da018c03e8d1904c645aa05ec09d00c6098c0fe407d84c63b3c0fe8eae80c70fac026837306da099c04e839b04c60b040318ecf08e63abc6fa830f027a04e4730807d115636dc6be82f1031a0e144c4407d9b6e39845fd8d7d019e063487989891c6e0eec3bd406384c605941f5804d06e609bc13580631c0e3edc669406380c6426c68c406380c6001420a82e305ca0fac026823904de0e6c5518fb7173632ec677807d1d06002203ec927131206240c68cdf19823a4460680f500b2427c08c406387d601341b680db075204f420d404d813a0fac1318005009a01cc74d8d19187e02f403180db00fa39a40dd8137036636ec06a82c106660b9417187351b0203348798e3d181a06547b0860503010356026807304c608b474d407d80c6073420d80bc80c701340398d19017a10547348e9b04ee02741f5839b072e098c00283e90306249c51e822d07d23614765834707e6105473480d5187e30f4620806305820b8c80582151b0213ec0748037053601f205ec3eb07360e5c528404d84c605941318d09115636041f58009073645ac7d48217009a39a47268dbb031a262203ec1db115201f41e58d16813b0fac1cd839714a2098c002802107d2511405e82630cfe0fac1cd8263013a059449380bd80121c5c9a3409d84c6001405e809c842f11cc76783eb082a04f406d409d87d60e6c1cb826314a24e241168329247a2a8a02fc02107e61002004c38907d60024131825b00d6152c1c4839b1312098c01083e907a6094c51e400987d6098c004825b073607bc40b805f013a29ca02fc26300d60e942d88271153a39c410b83468013098c08882630012170c03581f50b8a017c53982718d062a74373832922e9002602f8263074a096c2e381110d060024292927114c50026341867f124e008420483e907e21f14673822d06524c5c98280091d41096e1318111124e05b202fc5a904c6044402f938906522a744f5825b042e1704539844d117e1b64198421784c6044454e835d27120ca411683890e4e01ac2a58715042e10dc01083e919ce4e9498b8ea484b717142e1839d14e5017e1c48263022216a41a383eb153a09d454a852b04b629cc2e08a810a961c548f3929d0c323d7c02f8843108a09c418d83250a0a214441886350c9a19442c7863708a22a2213ac26302222a742d485c50b8629cc540844d1ad2063c3ca9175101603a421b82750936119c89643eb84c604441ae439da2ea01aa129c0e704a61fa21c4c38907362a2a12dc52b0b6e096a1c4c0051435010e22686e100850dae0df8e84836f1bd41f48d8d036d0c761f48020858f0b1c16582d118890b1e60c82c718350b7e2cd87b0835706ac1498d19137906ae1498d192712408c002841f039a4ccc1ce870b13761c8c44c88491341060e0d681ab1bfa38f4606860703050856207869f071240242898694817b246c01040618c1618347f1402182ca02f420d841905be066c39c871702222a8c19986f100d600841a38a95053a085403080e8817b0b7c0108165017a106c20c81e91e6a06da16fc5dd02c9008608889bd017a059400287af0832008439c86f1241e1ccc289869116c6177454a88c3154605b41ec806b22ca2a2c2a582df020e01ac194836a85bf03a453184a1063900864618aa302ca00142ee80bd21fe008473d81e90dd206dc3b289671a26145436380e914c6144c5d184a1151500864de8165254e02f44b082df000a1ebc2ee88c3154605b41ec806b22ca2a2c2a5800500d60ca4116836b144e001401081c911110dae0028a27167a085a16fc00502ca1ebc4618aa302da0f640359165017a096454583290a961c9c2d48005042e2b544f6854f25a2213a10bc9eb153a153c10b884f06d6243212cc111137901ae219806b135d02f60b283eb03d2181c05e8401080a1a040b28607017a182c90740bd800a009c01580bb017e04d423d8165002e3ea405e80050052096495a80bf00560fb41f5943f01561ebc16f945308ba2ccc474440587da17dc30385c7167a10140438089256a3d1c478440587da17dc0b286070b8e0fac0f48401080a182c2408fe30a7e12ac81483688803139c5ec43ed8e72177c0b286070e2e0fac20081e907da2fac2fb860b241e14fc255813f080a402c8958005022208b406d84731389101620c81648803102439c43eb883605921e0c0330733113404943958cee0d0c15342db8a1e3f120c0c18102fe006416d438f88aa) (q (ReplayFast.packedGroup 6 0x59410a828f1aa50856114821501ca230a14ec707054908560b28307053a0a1c14082150e0e024c019816504521bac374913f1ce242442ff839e853b1c1c049830700660594398872f089a39c4641839f08b617fc2fd92fb212108a6114867904520c6438385fd053a0a960198307012610341cf429d853a05b214fc70703390a76375872f0112022c34b8c551926329c34380e8845300941148343045a19fc614829b82220ca2147c6eb0a3a004c49342778926320a114c2290dde183c0cd8611253e340a13acc39193e195c643425f970a2e3c32b8b9c84531ad41148281000a0c34374872f04c200a40ed4229861a001412f42158e5e049422141bf8c660e4a031c063074906ee346927a82e71ce434d90e3061e0bac1898e930dd641740dd8ecc8257132c92e825d22ed02de044808b090502661af8ee4810f0ab434f809905e208a404380b7011604aa043c2ad0d3e02641788229010e05ca04cc085013204ac0b9c1731f8d067610a81be81fb03f40ce42718d3a15b2137c76704b71a8c30b42158bfa08540368027075a0ff2036c02700d9094e12d80270e2e0a9c12d802704a6089c38d871923b2484c15283fc84b72a741298a630e322a0438b8aa3054a089a129c25300861ba459042538e321c6c11382531502096c54e4253804e004a113ca73042b009c0494043808606fe01380f100d905f60108e84825b0084953407f8c6218e45b740438e2e2a8c0df91890e321bc437483a5150229cc0218347153a24dc531812d13d60b14074875b0646262403f846b151501fe393807f0ebe01c2096c71715461c645408a9d02fa110449b8a630e36289c38486e9044e1a9412985171d6a0854414812d13e108566ec821501d104b64c4883b108e04b413742538e2e2a8c38c8a81126e298c35286f104a6211c30c426f91ea2a2a129cdd90c7603a2021ca9d04a629cc38c83a5037e09bc1388a3d271a4b6c021901a84e31c2438c87170e3606fc551863114e62a042a28a270e520d443a487d684df2a0412d8a7284a729cc38c8a81037e2a74129825b831e03a2129c71715461bc454e86310e322a042a2871b144e1c2431d8a3d0e520d446af423981020b241914227947a0d4439485450c6224dc1b887cb0e861f5c531821901ce21dc92d4221863a059210ac6f10c7506fe38c8b3c80430fa495a81bf1c1600820dfc3e903de07d40df809722061bd47438fe514de05fc01682390571025e04b87170e720fa4a25863d09ce0e344964097842a025a10bc2b1205d08560fa86790d364ac41e840978676085410b93f7067a1a7c04b84d307e240248cf8e3304c20a3c114851521da150422f8270842f085c0f481f5000a0cec0138aa3042a0cdc8268e7b0a1e1454378829d0d321e2c5b581c6842f08540f780a703ea001419d8685004e4fd4055816d042e22b43d5854108fe09c210bc00504c60a5414781430f1615045b58f13001e373c7978ec105ee1fb210ac027001226f20dbd25f19b9009e0138003022102e619e802081674aac1f493f522064a9c01083370dea06fc9238e86804f009c05982150172440c37a87191fca085c9168469036e171c063850f0a2a05fc8a58368842f02e4013821507d23cac88186f51fca3a1c0b58f6706d605fc26990fc8173085412d82211f7a44040698215042e48b405c921b0bfa2d2a05cd10101a6088410a80b90166044454d84d3067a0fc479881490999085e013910101a6253c8a7821501722b441108253042e09bc113811084df486c4e18458844f05ac10a822704de440406980b9044202cc54d8d4702923cc210bc94f229e085a129c5fd04a509c6699814906d109be19e84150041099e8d3830084b7107c19e8110844308540599388842b088400280b901a62b442fe81f514f24a9c2da8723042a2242110c00501a602e45688221063225541d187230222225c1a1874f22da2a6a110c00501a6255405c800501a6394411040b9800a034c05c825b0e2e02cc01387390bfa0fa41338475129e2b1c72890188173096c30084e704de180c9fb80cb256e02e4459426f81a6245412d860103da107c135c6032015096e059800501a6230c1f4914f04b6034c9c48027129e094a12dc027000a034c46183e9129e096c5b9811084cf1f4449c425b9ca2094a10ac70113024ddc51a40b38166085433b8110842b001406980b3004e42944a7914f042a094e4aa870120321c3c54d878d159908560598683214a0014876918a816b139c3018da2816719e433f83b5000a009c1a193f501a62b4420c83d3229e287c5428981074a28d42de835102ba162c39140278c0e17dc88080d308b2440406985f7151a181c88080d3158e1c8c44c8849042a094c01380b3098625b45f580610c32145c7498af5203102ce01386070bee02cc88080d3158e2d1454687231132212429086188167009c2fb860d0c16181c10a910101a62b1c0558b45151a3fac0e68ff0804f044410a802702464fdc0698914804f182c059860d0802182c80490b50c0e105c0e6802704ce11d400280d304b5009e10a825312da009c08086070bee05ac456826b000a034c05a426b87560ec205acac70169009e306860b004e42d457740b5968a3c247f588b481674024269402784a602d40b5860b0bee00a400b8027005602140458beb0466046429e846327ee) (ReplayFast.packedGroup 6 0xa6c2fa403b801607a438389f513fa27e44fd886513ed004600581e90e0e00fc0088067190e3c2c24b845b1916322426386830b8e1aec0128615045a323c60f824b0a0200ec04a4067802200fc0058707091a122464d8c7f0d06116c01284c7045a092c0338c24802300fca158009002100fe13180110246098c0088287007e307c1408c3103f6001401d800b03d21c1c3978c871e16125c06c845b2296322403a84c70b8e1d543ab88c520ea41943d48bb3154a41043f88c6b17921eec71a8d3f032e2f7c8858bf0807f098c0088281050e002c0f487070e5e12342478489007e309463f8c39192e00ec22d914b000a171c26388c50c2a02fc3f887bb01ba04d45f18373014a2f6c0f8803300a6289a052cbe300e61c1c607814b014a197a06ec615000a01cc38381a903d6303c279829f014b061469f403f84c6048c008c07300161c1c18b845b098e074c27288c51781002e0f486eb0dd21c1c160800b115a08b47db91a7050e09e4336847f06c9002e16081e9002200fc13180dd02b2066455b87b121564f3400e865301ca2de45c18b8d172602942638b9b05022e145ce84131c962e1c00587b281cb07a40cc90ab0e0e08bc07282330387125464140e583d24f343298ab7003a1434398872f05021b2c6c88fab0826047405081850c2a098c045828f01ca0cdc3c781f3216a0ddc0e1820881cb1ba4072428f8dd20b3c20180e581ca1ce2117c03d00763072104cbff17fa08245e98bb917d106660ac8123178208bc1b24159851605640f487071782322c117829c82b309fc14581e90dd61ba433693cc81bb00fc0ac80dd0516326a06ec159002200fc05f82c101ba2e5c643848f1936325c140828e82b3004401f80bf0582056406e81d3007e0b0400880bf02b203741408199051f1c1c0f485c70b5200fc1608011017e001414792850142006414fc62525ed0a3e01f82c1002202fc06e81e90dd61ba43838003012600cc00686750a8a11347588436833307a43838175229641540028deb033242a20acc1e90e621cbc84b93dd02b21ec413ad46d09dd056613f828b0dd61ba43388c8b05161cc4397848b1942051c0988003008a11b415340bf83d21cc4383872f177a02fc5d8845b023a13d45d9842f091a11840288b78817f124c5e0828b16f100fe00882c10e621c1c01f80bf04ea0564455806f17622ef4593849102d62c445df42758582004401f824b04af0a6c5c1424b83d21cc4383872f041a2ef4246849317662ec408e845a841b0a3c24680dd0536307a06ec1e90e621cbc3d8946d09de029400e915e817f326c5e088ab03a62e6c02fd46d04ed00fe160942b007d004600880bf058207a438380dd0d0619fc02f82c10022022c0f487310e0e04441948c2702ca474459e405f8b8e07a437586e9000a059410685dd00be44fc1f340dd8582004401fc1110699004605f82c10022023401f825719160374220824a84af0c2c04581e90e621cbc08e8ab70f62221c9e68031276e2a6415c424b8616022c398872f0d960d2433c90b304ad00fe008808d03d21cc4383872f007e326c645811d08b6320c2498b2709222e6c0b58b11194100fe008808d0e621c1c3978281051600fc27c824b172e2e342678b270106000c0b5424b83d21bac3978f0b0f621a44951803122bd00fe185808d011607a439887070e5e116c263811d09ea2e3c6438c1f186210bc0668497000a4434796846119121d543ab8bc90036171c83290ad007e0ae49ab8aa5180e092c6cc8c6a8023098c233801100e60334244848d01ba074c6128281187244343aa906504e9037609180dd19050046233808d03d21c1c008812301ba0a7664184870467328431185c682471b2c600401188ce1cc4383872f00220a2c5cb8485171a116c27a842f1e5a2dec022846d072a3002008c7310e0e1cbc64d8b9b090a320c22d914b28ba014400840dd86161bac383872f08b6517426c8691057102fe39881e90e5e0234383812308b6047405f80dd205208cc246829d059630a4a158c24853b3154a158c5084672e1c1658b8281bb1cc40f4872f011a1c1c091845b023a02fc04582330b522cf48e880dd012508ce14f82c1000a110404581e906321c1c39782330126003496d846d1546354c14e85f7249e0f1a119c7072296116c04581e90e621ba4377872f125a39ec74387390c1638d4487850f1c7213d40a5842f00ee1182091c08d03d21cc43978123054a047411980be854b1c1c142423382460234398872f091208cc27c82a50596315421a8b86854b30a421a8b828467121c24482c10e621c1c593816b04660b2c6138b11170508ce3988c5316222e1a05fcc1f05963122045c7070052022400b802b010a118405f823301160a940918bb0854b1c1c397873125f60a160ce8b26824730741658c46811702fc383872f01121bac045869703d2236c46e88d9031e235a05fc1e9017e00ac23d81230e0e1cbc39892fb004a049429d8287050a074a091c017011200a40428e650dde3be4091934484eb30e413a8e4b193d08a61b7930c842b002412c41e983d20c3c8448005042a1bbc77c9283287d07a6002821503d246f4a1f41e9842a106c0f482290dd61ba41528479216a3f8c3419434854b1ba400482290dd6490c33a828104b10a3e0888329184901be398872f00dd0856114872f000a))) (q (ReplayFast.packedGroup 6 0x6cc39c929f1d8a198433b8c3b0cae2a8a06ec8ed092a123c63d40d984e603943328c28817f01bc640407581ae0cba034c7070781017e63d8c7f091a2e3202ec025008b002ca26402580be0364005828d0e0e01d405f8b8d2296116c0128b970e621cbc8d3805d006210b421788ad171e13d4034848b20862e645bd8005008a161414f85c6817f009403a8b97017e002c3838b9d0d7a00141838a9b20de11340298b5080eb02fc02f826301b2009408c8c3905f2037463f941f0912325c6438c9b0cf2194c63f803d001650e439886eb0e5e1bb400280750eaa4194121837317c60b7c610813f192213bc34885db083e05e206ec02501b2046461c800b2872017c13187310e0e1cbc22d914b193619e432980dd234e0174018842f115a13d403482e11c7231445e68eff20963ca208cc0bf00be098c06c87070926123408c8c2f1862116ca368d25098e2e9c60b8c4305fa1af46ac4119891a124c05f805f04c6009400580dd100619e43298119000a321435e8307153641bc0298aa882331cc4383872f08b6452c8d3805d1a4a00c421788ad09ea01a41708d3f18922f2477f904b2305037602f80d901b902fe02f826301b20094005870718c22e246159439017e1d548328493091a316c62e8c651a4a19e460d8c67275102fe005849318b61c1c2468c5d085a51b47968f0c80bf009402f80bf02321a0c64d41198d06200a02fc05f017f1a0c5cd405f804a04643418c9b00be02fa072c0e5025e2e0c1368c16825f09cc13240e580162e2460d826918550366005872f01b2039433d8db9007e30a4176829a807f002c3978205007d039600580e501b219e414a412394a20c84183411d801641bc05040e5800a081406c86e90e7d036601280d9024604bc16080e501b2009400587070e5e0474332827d05e631dc0ac8c9f190e0bf42838489091e4bcc63f8bf90806102c22d82670fe21d5404984c7084232443fe924f094d05662468c8f05fa1af49798403060d0476012811d01b104be06c8025025e199408ecc9b023a329a097c025025e039406c81d304fa31dc0ac8c8f091a327a0acc6eb0e0e1cbc08e8c870a0e122463f8bf908b61d543ab84c70ffa42b47738bbd0fe21a446488f95085212a43438c50825f03640128123972e2e7408ec6bd068d042e0858aa88233009434181d281cb046406c80250cca326c0728ca682331bac37484a481cb1af400489ba81b300940058c6518c22e24332848d18b9033600582c7175a2e941618ba8817f30a4005872f05e60a6a012d415004a002c07281190cf21a0c3298263017e2e640668b8d090e34545c740cd97062e640058b890e621c1c397845b09ca131c97d8b7928223b9c2988763039642ec065823f062a2e1205fc02501ca0464341800b0cf23454131800b0e0e02fc0668c6301b2322208ccb9b1852328404a80cc81cb3ef40058707083e0c1c01980931ce2188c1cf40dd80160a3206cc4891902116c27284c7029e2efa066c00b0e0e12542478c7b18ba116c2728273098e053c5d940bf9706307c2478c26814b002c5c4849518b5025628681c3210e1614a0b408b8016035c0668bac80cf08bc5c68049170500fe873822c804b086428b8025007e2e3403384670a1a004438380330126194442b880d093201be2d6941680cf1bac3748ca9062d00fe01f805d28121bac3748ca9173500fe383845b007e22b4160805d2812002437586e9098e13944628ca9178100fe02e8eea8077017400587070e5e08b4395823108c6139426b4025804a08b400586eb0dd200140048165022239744e98683035619b421b40258e0e0f04005841f083206f40029451004a09f4102831504c2221c921402580161bac37482930022143465440118016408c29f400b802207a4012800b0cfe2e6c6538fa9003600742ce847f187e322c32b81111545002e008800b0502019a005c02503d22fdc01d828b004a002c6458ca7187e195c153843708ad00ee012801103d21bac397803f00761a443d8825f17360e5433c403f804a00440f487310e5e2a8c01f81e304bd0096008800b03d21cc4374872f0ca6022c0128263050e0a04145867703061fd45ce8b83170a1ec40fd8e4b17261ecc85181e1170e00ec01f811d28da0b742778413156d00ee002800b00260b5c19e89e4804b022c00881e90dd21cbca158683004a08b404a87f504ae08b481488ab00de00ea04ac08b0d06009404a800517d90256116801104ad022e00886eb0dd219b4921808b012a2e6a01fc0110e0e00fa04acfa9003a04ba045c01100cf09fc5cd403f88b62c9c5c6401180221cc40f4872f00ce0474a3687b1012a089401f808b09de14348488ab7005e1c1c00e8119004a3eac03981eb134e0a7c0db4095802207a439787b10e62019c08e946d09de2adc046803f115a0392033c03f04c607a4008870708b6019c14382811b22029404a865317ed0296383801100ce07a43d8872f0dd61a4401f8287164e05ac00280030025025663f8c1d185e321406c90c080cf1c1c22d8011012a362c0334095807e07a4008808b0e5e354c86f403f802207a437586e9007e50ac55b93cd006219b40028fb4807f07a400887b10e621cbc01f8275023900fe01f870708b6019e13b8c9a807f07a400887b10e621c1c39786830cfe009454c822d041a047422d803b8076) (q (ReplayFast.packedGroup 6 0x204c0d281f102e237c40b481e70dee24ac02b81a10d2e4d0415a8e3a808b002c9318dca807f002c62c403d95c217f4107403b95160f1c00280d3150900e60058e6e8067002c1d7402f82de3f7a015c00b1f15009612991028023171489b8645005a006c34e86030eba085c065400b8022009400587070e5e00ac3688033005e014488f803f1916122c64d4033805600442d4873100d24364a08402f80161cbc01586d118fe321462d802f0d7a408c183402b80221c1c015806f012500ae015850d000a002c3749451125900ae00885a9004a002c37487070dda00ac0198069083e408ca11402b804a1bac3748707005609ec7bc866d178a0674551402b8e0e116c008800b00565044076803f18c900ce012800b18f6320c01f802f204605941418677185e0a9c32b8c84805f5044008402b800a0044012800b0e0e1cbc028845b08c22fcc84582f32822408c0768013024627aa008c02500220504005872f0056009436880110e0e1bac6318005027a304420f841100d200cc5288c8105ae128c22d402b80220094005802b007e00e409e8141083e01a4640402b80222e84012401180563284017802b17ca002c6318ca5004a1bbc341803f0cf20a0c0ff80390a2a30ec640837300d200441ad86bd192d00be0158ca50016318c17e8be5004a1cbc35d86cf0da24234613804704c60a0c61d90e900ee42ec3e99099177e2fcc64080690806088c08e402b80161cbc015802f0d9e00ec005872f004a1cc43838ca717ce319464d8c8b05fa140403286bd01be1214641845b0292131c0a38c15026206b407180db024e03d201dc6231f7500be015802500161cc437787070e5e00fc35d86d1211a188c0a38751008e171c0a48263050601dc3bf8677088a00bc230803d09be069c01d8069183900f63838461007e19dc01282830e5e1cc497d908d0dd61ba43488013007a0414164930500d22dc201ec72f0e6213dc00580a303360c4c844402f804a002c39786d10a2e01cc37586ed2116004c551802f087e110424e880b10a23ab4019402fa11600bc018800b0e621bbc37f872f09be12cc17981a716c602bc21c80cd140a25bc7ee89f28057009400587310dd61ba437787070e5e00f48878c0b27f6165428a86230d2213bc8af86d1006200ac811804b008a09141c88013164e31fc64286bd060d011601286e90cde09ec02a88ab0089015600590230e5e1cc427786eb0d221bbc38381ff057e093c59380cb18fa17e40bc403b809600ec0348bb08097002c0348c5a8077002c01d82fd18ce310a01dcd59098e012c01d4047804a22ac7d4902900360116397800b05e60014004811102ca0f344e289d306520d3c460403f804a1ba43418283030500ee0128707012601a422d803b180a052405f403b8016316c2088a5080730094383940a804b009401c803f092a00ec0228055012a168c70b8663101e3f240528677153230bc23a826d137900ee0238039007e123c24a8497004a00ec29b8c8680ab011c01c85a9004a01143138152808f504401c403f80720094383805d007e14dc96a403f807e2df401c80250e0e116c5c68487164e2e3c331880f0b462a6423a403f80ba046c01c85a902a61c1c31392d48073002c3838039173201545c7803f171a12142118b970a1e188c2e385970ab62df40048069083e10640a282d91ade2dec18a8b87008e038c5c2825f040100fe01c8b990e0e452c01f8b7d0392165c174403f8e0e116c00580250e5e017c03a8039007e019c131811b0e0e116c2638b9900aa2e3c0058b89004a1aec375872f16f203443688b9d01da136417e85070b8e2e4c3488d590b0a2e0c6cf91a7115a09f45bf803105de2e140d78bd514f901d601c8b9a80cf19fc5cd403f80ce002401f40678e0e116c00580250e5e017e27286d0807f1c1c397873108b64bec2638039004a00fc8d38d530e5500fe5bc800b1712009435d8b831ab20bf45ce403980161c1c01c8515007e01546318c8108b651b42168fad098e2efc8d380d9029e309a02ac02500161cbc01e86230da100fe01c85150e621c1c39782a525f61ba44968068807b1c1c2ca85c68073009435d800b007200ec249803d0912321c62e81a3180e323c17e859280771c1c22d80dd0ea2017a01cc0390076002c2448c5d004a323c17e86bb0012002c2448c5d007a01d4201806880770374383872f0e624bec005805f18b631ec31180d70b8e32142c2859705fa141c5ee8d9f17de0b6c01d826304e609b460e8c2f062200fa01dcbdd0016316c0128c8505fa131c35d803b00ce307403a80bd1ab2100c6028189176100ee5ee800b18b6009464282fd01ae143c35d870700762ec402a808b0582027c196915d0fa62f1c85b9068811701540508e3124b100ee0058c5b190a0bf426387310dde1cbc04688c50f6a13dc16081b50bb20054634929f047900e6263800b0e0e00e462e805d09ca2ecc01d88c505820b443e18c1e8077002c62e826304e600ec60f4039804a002c076805d0e5e009400586cf09ca022c26c850f0e0e1cbc39892fb2296123407285c70b2e161437586e90dde24b40cd8607253e422418a823d05ea19d489981190cfe3f4471c850304c600e478681810eaa376c0d888011b4104660058c5f192a2f845fa82fd0a0e367a072cc9719420094652850f0dd21bbc383819d125a) (ReplayFast.packedGroup 6 0xba067c0150f1646ec37886450e7d01e6027805d04fa0a0414180150f1600cc34d86a30d421b1407491ef0026053c1d281ab00ea1494225876f23723c0a02ec015035e013c00991ef00f21a6c35186a101d2053c093812f01e201d41a8923907a632cc02e87e480f3013c8f780150f160e1c130905f042246ec07490ef0d9e0d0c03ac127025e03c41be813080d706ac0fc808f1b050186303803a809f01640278075053501660d680f70101013e0098015035e18c4360812e802b230c027805907d201840098015053601ac1ff860701d200ec3198103109e218c0a781ab128101ae01988c300b2511c1ee801500c20fa46f480e9009e100401d8079074a053c625806a802b01844618059288e0052030c0f700b3013c02c80610d461b4405fc033256101860c18165002b016433b86d3009e230c01981a300c204ec14a8293002a081449a92f68137033c14c80fe80c33b3447e405987ba060c02c80610c160e0a02cc18307ba016482380f880b3013c02c869b0d8e1c5c019860f0a2a19bca2c8069017e00ec074809b010502fe38b88c307de39ec1a18f708137004c22583a51896056203ec4a11ae63da44278525106a051202cc03b009e00cc00980590c1e4fb407480791b6a213c42b8835103a051403e8525243901f6027814e80f3004c027806f8896053a02cc1831aa60f7407c404f8d42013c0c18d52809f01d4461804f061e1a84019810702ca0fa481a8271046a183c28980e90b8e2cf4116829b1d75013e02786a111860f7401986d10d9e14cc33b8cd900264f5407487250c660bbc0db829b16bd013e35088c307ba02146a9804f0da246441f88164809f1c5c350808503b601e446183dd00663c9418790890196145408380bf0b8e13ac0ba40338066053c0278059002617dc01d80e90c6612842fe81a50b9a20e44298d7280bb214c6c440598026112c9e286a300b206642fb803b0d3603a425085fd098e1c9c8f78f17103e3e7440e854b0366135202cd3c50d46016430090350e7101669e2869b0e2e06bc2fb803b01d21284009895d0a2e0bea027c4c70bee111c129804d0e8900be43587e50715006602e80f70d46026c027802f01d20fdc4f08133245a020c02c82f116ea08ec256801900f9016607b89e1032e004c10c844b049100be037802f009f026c07b86a3009e12ec176404f8382026c037805d01ee08641fd83f907ee010c07980e903ba070c7f986a303a60a2412d813501ae0cfc1188059009e052a0eecff30c1e09ba079c6a301e63f7a0e9c3610ed9070e0098083032e10ac04941c1807e004c070803b013601bc07b81c101d24f540d786310732070c47982190c9e215c415931d0749070e07b8092837b065c8c48727114a1f84413844d037a29a20e0c06f0d0a070204dc09b067e01d20e0c0e1007603dc0748725245a065c8f788a5104e0e7c0dec013263a024a04dc31301121a8c1fd861680eb03dc0b2406f80ea1a8c039802b246201d41fd86a300e601bc19a83b713fe1b4203ac3fb0c023fcc3b3405d80ba01d419f822080eb01740de80f7013501760de80f700ba07dc43d86a300ea0bbc189861680bb1a8c02e86d081ef0d04811834120de0d0435186d127123dcc98581c10d4603dc02a85f11c42100433f40f786821a8c368800507c606bc26980f7037a4ba40e08e210d46015419a80cb232214346d9828508b61e2c0b68b3d0b8e3d2c76e86571eb1070627e83410d461b4491692b082d33704006414582d237040a241bb8aaa05dc0dd401380262a72025c013009501fe009807e836f004c11c408f8026023a01ac013006906d600982468367004c1bf41b18026080a0d7c013154506b600981c08357004c98b4081802602020d4c0131ea5069e009832281cf004c07341a580262d020cec0131bb9066600992da832f004c8db418980263cea0c1c013124d0606009892082f3004c46f41718026254a0b7c013159505ae0098aea82d3004c5ab415980262a020a9c0131575053e0098a62828b004c59841418026265209fc013133104f6009896e8263004c528412f802628f2093c013144d048e0098ac0823f004c507411d8026281208dc01313e5046600988e08223004c567410980262b8a082c01315d103fe00989ca81eb004c50040f1802627aa067c0131345025600989888047004c0118a9c8123112c12a40658aaa00ea009c005002501061d8803a806f420c4bb803f006e00242eb4037a10600fc22d897703e617a430a82c1030a100c04a86831cf2077c02a87a10f3e42dc856806526aa365c0678091008200dc75985511a510196455806505ce34a47598bf91e4102e6129907a8043008405c8e8481db170423840e58d460292071c5751e590136301804c80bf017c23240df8bee00ea005c00b08790376005936281b7002c47a40d9801603fa06bc00b0211034e005840e81a3002c5a940cd8016239205fc00b1a2502f60058d38815f002c5b440a580163a0a051c00b023d027e0058f88812b002c835408b8016273203bc00b1f7d01d600581dc80e7002c8ab406f80163bca036c00b1f3d01a6005901e80cf002c6d64065801642f202fc00b21a90176005862880ab002c39a405380161bf2025c989147a1954540404792e64032013c5e10075004e0ce806d00a6044c03680f100a6009c00985e90b8a)))) (q (q (ReplayFast.packedGroup 6 0x440c010803b094201d40998159253a152c2d48161084e1104963819680eb053c074803b25ce089a010c6070086005403a8021035101d60ac8043074a004c0a78015068e01d411381f910dd01d602e87172206005402183a523de053c1a38029123e177c2aa81bb026202540cb89330f0e2202010c14f005203a4250803b093e010c1d291ef002a0d1c48f893f012a0084098819700d3075c30f405d802a0d1c0a78043074a14a401480e9002618cc8f7891f035e1aa40b3934d0d1206fc0fc803b093e24fc0108196808700a40748015068e004c0a785f7007612842fe81b51076206c7164029802a0d1c014803b0e4e37dc0d78043002647bc02e835711e5017601d87270faa053a02cd1ef068e04bc1e48729074a403443b92a50262013c96a878c809f013c1d28347025e0f243948059007614ac1e4818323de1a2c0b6815880b341b418281af08823964009404f868e04bc1e4872901d2013c35481af0e2e01748808739024e0f4c1a880591965017609882c1035604bc1e4872900b23dec01c40598fd60b4c009404f858206ac074812f079201ec009404380860a8c0cb4043854604c412e8087024e0e5c12c402986f600a201cc005024d00d600a8af3012a023c09881d7014e07dc9848d768067023c5dd402980660f6c31d8029011a004c31e82af035d00ce31d82ad0df2190c77c83c302f63484110402f835e0e940fc8d5b12863ab2014c12d010500861f48020803304f40eb811a802b00d400c80330072431c00a80e501fa004c01d80e9044e1d640a74015803200cc8638039002a06bc014840303320b2434d8013014a053c049803b005b1c9c49140298262006401980f7080e00d200cc005005e00a4070814f002600cc1d28005005e00a4070802d0032023c048402d802a06ba014c013002a06bc01d87270032010c92e87d5010600a400a867f035e004c3188183005a001401783f907f600ec0218019006606f435085eb23221b448cb9046805b00140178033219e00ec0218033005a1c64058402d805a0064002802f1f2e30ca016c015038a013c02e804f000a00bc0e2817f06c200b400c80330e32482c922404f80661a6c39c819b0de22282021c019000a00bc019938d0166037409640198d4600cc00c871b008600bc08382210d4600cc19f8e408033001401780190e7100a60148035800a00ba014c02900ea0fd2014c075006600a43798043009e00d402c814712fa160201ac0290e3201d400a8035090234cc02cc033088200540d7801300ea0f7c0748725036e396201ac07507be00a401987190dea0b2400a80c70d9a1a843059301006a4aac743817f005a448201ac03b035e004c03f80e9230a145403e80350611013e014871900ea00542558059009e01d400a81af00661a84369812d00f20d1413f81c7073e1494041405980ea1b32027c03300521c6403a8015148a25f4057402980ea0f7c7cb8069280a00a40c180bf0ef900a6019807507be0b2403494050daa0164014854908ed00a61108069002a4ce401486fb009e0d7c1488935029607240c1819480d301d41ef8029017e088400a93390df6013c0c186d300ea0f7c07486a1002a06bc88190470c16144c28a803b00d22e8a02ccf9707d24aac95a81fc805300a403a83df00b24484743816480b301d41ef8029002a00cc1648ef924fa4b4c02e860b208e1b4a014c0750da608840148f97006600541a19089017606bc009839f00b2003205dc0750d421b3203ac0bb0d4601d401980bd020e4c2a05ec07507f6094c39c40bb80ea02ec05e86c903b61bd46c640bd806618ac164807506d6184405e80e1007602c68f783a502b2025409885b1016102fe1fd80c5038a30ca05ec07500664c2a057c6f30af6010a03ac03300ea03247cb87190c26038476640798672088202ec17f0f7a03ec02e40758306464405f40698942020a02ecff700a5013e034873e805f00cc027802f01d21a6c1eb805d00ea0f94305860d208e390203ac05d005e03a434d8075015e02f437891bb0d2201e4018939280f300cc90582b680eb00bc07483d70d36013c0198075068648cc5378533265e0acc32c4075805e03a4027869b006601d4368833921c6041c0214075805e03a406c8e7680bb00bc074804f006603dc19f8e93017e05cc916804280b304a4041402f802a06bc01987250c7201641d28127025e03c41a8802f2312089c02e803b0c0e450c0ac85451065017600a81af0e2618e42a383c51bbe128404a8039029d00be02c8075015605b402c91ef002604bc09383510d0a06ac01983a500ea02ac0278343002a06bc31c802f02b2358c094846d0076053c2aa85df0c162fdc350803900f24cec15e9233005a31c426c805c80f33b1c1b690091df901d68f7807500b3004c07b805900f2007c060809280f300541ec8013035e1a8c39280590066015403c80d506a2033c3e540d5946605ac09480c1021217ac08240cf8d4603dc0068013031e152c01d90c3012501e6088816f0252063c0a985eb024501762bd8581028e0a32017c04f002a1e2c02e828104fa01e417680cf229203a4027805d04fa0a041418015035e004c31891ef0f1608dc02c8181024e04bc07881ab0e260d44017871902b211f4236865d1d3a3bd4685885d043e086c5fc885111061d5431a854d01a900be39f80690a86) (q (ReplayFast.packedGroup 6 0x4c0c05f8efb035d012600a805880870134802804301da1ccc03d8727003e069c0098703103e20740a7844b09a24c9402a849f059a03a2021c043003e00f2021c05105f601342208013264a03a49d691b9000a010c3938e59035e30b48528362808746e46a685c1200a001403d80910126048403a92690092010c11585a5026e41647f8805f00fe054485f40518882401400f805100c1015600a867880a31c9c0cb80130e06053c0478950808717042a9807b224e01d4021815b0cf10136030804d173e17047b18f6d06d2123c217845f00a23502026cf69029e0134009844b1eaa10b400f90050b823db47b1848f1a8208ec0478da6809b170403a8013009a01bc7aa404da00a3db48918579275a117c6e7805100ae35046d3848f1ec601340a0813f00d212840e6805501d101a62d1814c80ab327400987031d16401c04b812a809b06340c58e8b1caa06e49e0403d8102005c0d340118006053c00881af089624a2008c003029e1ca41d38081068e03c406188770e06227c431840302ca0c840088d5b074900461d380df007a257a001c0f1074e060c02c8003005e0044098402f800202d417d4011874e000c00880e901e2016406f85fd02b2152c1a38875005e1c5c0d7401181e201640c180108007089c07883a70306016412980df019200bc09880030002180405a84e703da17f4301898502b216a46d88823106a3e8c0ab815d07420252017c0f1074e016406f870301021ca439687eb084e127c30086030306013406587c7024e3c44074869d0d2900b611392d508921fba012c131032e01a404a4023889202ca00ec1ad002f00940118733005e005c00e80870ac601b40528ffa803b00849718199003a008c01780130e061c9c006881f107a212401681cd073e16c430d402d8e66158c0ab8fa2803b01840108023059200bc00e808b25c6004c0cc90050c1e089c1bc802d035e380c18f88c2805b00b40a7402f80aa3be401080230592009434d802f0c7a022c04e8717056a014c0518f7f03510156971802100460b240128733033200bc00987030dea512c39c8fef076e0ee41fd8e030092127c25c84271eba4014064402f802a008497181990046022c164805500261c0c01780990e4e1ffc09883a50e9e0c1c1f0814e805f4b8c18392e30046022c00980550262053c190802e8117008c04540758aa6449c88b4023804201cc0118f4f0332037c393801301a603241298f97029e089c0fc8e5900ea06bc41388c30c0215bc0e5810120f1034e01080ee8047008434e8022815f0474295811e80ff1a0c2a0829b045a3b0203ec5b123cd015601080f0804b009402a406d9da21fda024c07f015e00ea012c0d3004a0124036817c8093008403980d501d6032403e8005074a04c4093804901e1034e069849f004201cc34a82c8804b008403980151da200941a440d580420664012c0eb0049034e01080730592034c0cc806d012e4a9a069c0eb01924624213407d80e603ac8c48021059242941668199093e01f421380c98a8e089a03ec02100e60b2400a82cd01d602c403081a880ab01f402a4099a69e17b404380650076026408b80af021d012639381af0e2600541a383210302004c8f786310f96396477b824106ce1f641aa8353084a012428281d903a21ac409c40b38b6e493a000c001035e004c318870303ea02f40c180df0bfa4a9c8808159025e049c1ec854b08da0d447f38375089a06c400882268003085487680b3011e000c10a90ed0166029c0008013029e19e422593d71a36365a059d0ed0f3501c62d68070806f00dc005809501664622054c15502e9000e0fa821500064a9c0648183012a04bc88081270c06037c30087e3216a02a2064c215204603240b886030dbd033e1a38527029d000e0018101002a4d540f985e9083e0154173820a8193180c08080051c3a17942e288890b0d02ce06f85e500ee02ca062c06500f615f2060c50f1eb902fe0588f1c817b1c9c06f40bb806a029c5d74079802a0d1a005c015068e009c0a78095004204bc394800b026201e441a80e700d20e9406f85fd02ba3e8c0ac400b804e053c00a8347004204bc04a800b01be0e949bb8843017601ec069807b00ca441c2d4896b0af6130401d40bb829e012e06f83a5002a0d1c0308b3d220d002e013814f004204bc073809502ba012c05987330bca089c1298547017603a4880800b035e18040c19101024e1c4c010812f06a2025c394826b083a0f4c9d987e510d618c4009400b8c020b340058378817700541a38021025e060c25092df107620fc43487eb129a06bc30081ed04d610741e983ef2766049a059c021025e05740a780d301d2004c059801f02b2152c22582a08167053c11381f90a8e0a82025c021025e02540ae8027029e1ca4073889f106a012c00f80b3044e034c9e14027804204bc39480e7012a1a9444f883500ee041c013822702ba4b82059c5c90be100ee2ed803a816312dc01d40af897a00ea052c60b0075024e302803a8123182401d408d82f600ea043c177007501fe2b0803a80fb178c01d407b8bbe00ea03cc3cf113d01d6381816280bb10c407140438e3a0caa015c0151f6500a605b892e8043008406d80210056010c96a803b0086089c2a3802901d249840094043a45a008601480e9002a0d1c0a791ef00860e94294805d0e2e) (ReplayFast.packedGroup 5 0x5642a280f10ff220bc9bc8005004a049a016c705003a002c1e78011025e010c0ac802d074a2cf4458402d817a01c2012c5ad0451008e0eb83a5030e113c06f401d800a0144098812707aa00748c48729113e057c85881571ef60a5c0088021210a25240e682ba804300843948025006a4624016819d004500b601a80250c2a008439483a70066020401b814f044e15140164033806625dc10a403782b200cc0c1816c806b007c0ac8033006a1f7c01b8113008217b40f780eb22a62edc8374037806a00cc01280150bda044c0f781a102ae185402b40358042067401286150e5200541a3814f012a00dc03d806523de002c40f803501e2023c3cb8191071e055c24f803a806f0054012814f068e00840ce8036806700cc0128021074e06b402c8083003e05642d8872923de1d4a01bc5b123de0792019c021074e06b439480252312008e40f8849029e089c011804a804b00541a38037004a00cc1cf80e923de008404180df074e06b4394889f106a17f40b44037806600dc1cf80df00420e9c04080e9029e06ac25086d702ba025406f8021074e0204077918901923e7201bc03301d2008400a8005006e06bc000811106b2047201bc033074a00841d38717260a0054353801300e64f5c053845b00d500ce1d28033000a00841d38015002202ac9eb80b88023004c00a8011026100ce8f783a501a2002a012c03707490086097803301be04b41cf805f025e04b400b8021004900d640f884900a900860978017004200d404a405582020152019c033012a014600b812e804b00541a38025029d00d630a8185002a03c41a38131011e018c190803504a100ce030802103120614097805100be00540788131029e05642a58067019e029c00a8f430065019e00a834706421ffc7c6874f052e109c7ce849f01d2380c00981af1df613247be4061825a04ba02fc12f025a1c9c06f80170042005407883470262023c1d28063064202ea02ac0550202019403d80c50b0216a4220806312a206343a9813e80ab14a4a2b821d00a9016600a830680430084097405780c601f202ac06500f6217a028c01700850136046803a80871ab400f8227012a462409885fd00c20e9439385b71fb9007e00f80430aa61c642e081928087010c28b80150bfa0134031404380aa4014021933509ca13642719271013e4cd422085eb0242004c702922300ae0bc402882a901d2039c99240578bd63814911933508820484009803d264a03a4744869704264aca02ac0430bfa4ac2028c6a5024a0aac74482f109c21a5a021c043009b17ac09093350882154c009801f0e3200f499280e90d3a0b549118e8900ce))) (q (q (ReplayFast.packedGroup 4 0x2404480850886234c08c8679001d00267f780cc800f00540008021002e065c00185eb00261714002869d1c0a001c5eb901707023fbc2208053019a18f40d78e590e4e02c402640078d3a15dc0868115019a09341af834a800b000400185c50b52005400b80130e0603a43928047108621dc1cf83470a56188400c8f7d0261000600090a5000e098c00991ef0042000c00a810b030600bc024904f0006007c01085eb00ee03d408e85b1002a02bc0bc800501d21c9401e8403027a3e4400e882103aa073c35582fd0159001e0008717000a008400185eb00ee4c140748015045a0a6c3418ea50012026a002c021000617ac03b8001003e42940034001802a000410a8005000600849fa92a707d2440c2f58077066e1bcc37a802b077a3e5428d82b90522006c01881490286016a000c0050042000c2f58077010200040748725035e47bc1a380230d520072011c02100060004027401d815e22f2000c215076a0002002c0050d3a0082002c003020e0082001c0790d760074002802104a6000c881812e8007000c009401d804201dc8c485ef004d001600a8307044e007404a81310e0a007400580f1005a0044097804302b2151401180051dd21b6c05e83a5167a4dbc422884d10621fec2c7937906de00e2002c01d0e0a002c008812f0086) (ReplayFast.packedGroup 3 0xc003800f0b8a15cc00c80e90012127c00d916e8013004c00a80190006155c03286fb0dee008400b85eb003e00247ca915f1b1a473c060867902aa34ca00dc2970011006637b8021002e1a7463c800300ca1c0c00081970a86109a007c003000e156437b8021001e02dc89b801b0051003e00180010042005c0cb801301d2003c9908f6a801f000c003855700ca1bec0108017022a01740078e47077e35c42ab85eb003e0284257843b0a1e02a2007c015018e180c7ec9031033e13c2004c6fb28ce49aa003c0010042005c0cb80030bd6004c003857d076615ec893810d0882081c00180210bd6011400a80010d3a)) (q (ReplayFast.packedGroup 2 0x4409740038042000c2f580770002008400b81970006004c381801f000e1c2438b81af000a00242d4800f0e4e003444f846d0a9620b42c6400f8d3a1bc405886908013008400186f10de617ac2be9127021a00a2002c013000e000c01086f30002005c0cb85eb01d20014990857a800f000400b81970026) (ReplayFast.packedGroup 0 0x28001007e0082000c00300010016001800100261c0c00540018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41664 : (runProg 6 (evenMask 217) (s41664,get4 s41664 0) p41664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h46 h52 h54 h64 h72 h76 h90 h94 h100 h111 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5283 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1600,Z6306,Z1600,Z1600⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7232,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1003,(R (R (R Z5388 u26 26) u90 90) u124 124),Z1003,Z1003⟩,⟨(R Z1816 u100 100),Z6614,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z7473 u119 119),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z440,(R (R Z4272 u26 26) u90 90),Z440,Z440⟩,⟨(R u7 Z1143 7),Z5603,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6811,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7661,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,(R (R (R Z4946 u26 26) u90 90) u114 114),Z649,Z649⟩,⟨Z1379,Z5970,Z1379,Z1379⟩,⟨Z2187,(R Z6969 u52 52),Z2187,Z2187⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R (R Z5322 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1659,Z6377,Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7281 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3874,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1047,(R (R Z5409 u26 26) u90 90),Z1047,Z1047⟩,⟨Z1879,(R Z6694 u52 52),Z1879,Z1879⟩,⟨(R u126 Z2812 126),Z7507,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4305 u26 26) u90 90) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1197,(R Z5648 u124 124),Z1197,Z1197⟩,⟨(R u36 Z2036 36),Z6856,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z3060 121),(R Z7710 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z701 u94 94),Z5063,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 (R (R Z1418 u12 12) u26 26) 28),Z6038,(R u28 (R (R Z1418 u12 12) u26 26) 28),(R u28 (R (R Z1418 u12 12) u26 26) 28)⟩,⟨(R u111 Z2232 111),(R Z7025 u52 52),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5342 u26 26) u90 90),Z941,Z941⟩,⟨Z1712,(R Z6443 u52 52),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7339,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R Z5471 u124 124),Z1076,Z1076⟩,⟨Z1920,(R Z6746 u52 52),Z1920,Z1920⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7559 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4444,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1223,(R Z5759 u124 124),Z1223,Z1223⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6876 u52 52),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3321,(R Z7786 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z5089,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6094 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u76 Z2272 76),Z7139,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z969,(R (R Z5370 u26 26) u90 90),Z969,Z969⟩,⟨(R (R Z1762 u100 100) u114 114),Z6514,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2643,(R Z7409 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z387,(R Z4248 u124 124),Z387,Z387⟩,⟨Z1108,Z5534,Z1108,Z1108⟩,⟨Z1957,Z6779,Z1957,Z1957⟩,⟨(R u57 Z2942 57),Z7613,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z615,(R Z4668 u124 124),Z615,Z615⟩,⟨(R u121 Z1280 121),(R Z5830 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6897,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7823,Z3373,Z3373⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5200 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1579 u63 63),Z6210,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2382 126),Z7195,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z5301 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,Z6325,Z1614,Z1614⟩,⟨(R u111 Z2440 111),Z7258,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1012,(R (R Z5393 u26 26) u90 90),Z1012,Z1012⟩,⟨(R u36 Z1822 36),Z6638,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2740 u54 54),(R Z7478 u119 119),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4280 u26 26) u90 90),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u7 Z1149 7),Z5613,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1998 u47 47),(R Z6816 u52 52),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3018,(R Z7671 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z654,(R (R (R Z4950 u26 26) u90 90) u124 124),Z654,Z654⟩,⟨Z1386,Z5986,Z1386,Z1386⟩,⟨Z2198,(R Z6980 u52 52),Z2198,Z2198⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z902,(R (R Z5327 u26 26) u90 90),Z902,Z902⟩,⟨(R u1 Z1672 1),(R Z6394 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R Z7288 u52 52),Z2495,Z2495⟩⟩,⟨⟨Z298,Z3878,Z298,Z298⟩,⟨Z1054,(R (R (R Z5415 u26 26) u90 90) u124 124),Z1054,Z1054⟩,⟨Z1894,Z6713,Z1894,Z1894⟩,⟨Z2826,Z7518,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z522 76),Z4328,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1203,(R Z5719 u114 114),Z1203,Z1203⟩,⟨Z2044,(R Z6861 u52 52),Z2044,Z2044⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7721 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,(R (R Z5075 u26 26) u90 90),Z705,Z705⟩,⟨Z1450,Z6054,Z1450,Z1450⟩,⟨Z2242,(R Z7032 u52 52),Z2242,Z2242⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R (R (R Z5346 u26 26) u90 90) u114 114),Z945,Z945⟩,⟨(R u36 Z1723 36),Z6466,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2570,Z7371,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4128 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1081,Z5476,Z1081,Z1081⟩,⟨Z1925,Z6751,Z1925,Z1925⟩,⟨Z2920,Z7572,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z590 76),Z4540,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1232 u72 72),(R Z5772 u124 124),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u57 Z2091 57),Z6884,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5111,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u62 Z1509 62),Z6142,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,Z7158,Z2295,Z2295⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z5375 u26 26) u90 90),Z973,Z973⟩,⟨(R u36 Z1768 36),Z6570,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2659,(R Z7421 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4256 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1121,(R Z5549 u124 124),Z1121,Z1121⟩,⟨Z1966,Z6786,Z1966,Z1966⟩,⟨(R u121 Z2949 121),(R Z7621 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z623,Z4908,Z623,Z623⟩,⟨(R u28 Z1343 28),(R Z5848 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,⟨Z3380,(R Z7835 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5204 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1583 127),Z6234,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2390 126),Z7202,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z5313 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1623 28),Z6334,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7265,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R Z1020 u92 92),(R (R Z5399 u26 26) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z1829 36),Z6654,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7492,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4288 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1167 71),(R Z5623 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z7677 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4980,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1391 u92 92),Z6005,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2213,Z7003,Z2213,Z2213⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z5332 u26 26) u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u65 Z1694 65),Z6422,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7303,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3911 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1062,Z5427,Z1062,Z1062⟩,⟨Z1900,Z6718,Z1900,Z1900⟩,⟨Z2832,Z7540,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z529 76),Z4340,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1209,(R Z5736 u124 124),Z1209,Z1209⟩,⟨Z2058,Z6865,Z2058,Z2058⟩,⟨(R u126 Z3205 126),(R Z7728 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5080 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1469,Z6070,Z1469,Z1469⟩,⟨(R u36 Z2247 36),Z7064,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,(R (R (R Z5350 u26 26) u90 90) u124 124),Z952,Z952⟩,⟨(R u36 Z1728 36),Z6474,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7386 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4176,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R Z5494 u114 114),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),Z6759,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2928 u119 119) u128 128),Z7598,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4576,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u57 Z1248 57),(R Z5786 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),Z6888,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,(R Z7806 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z768,(R Z5151 u114 114),Z768,Z768⟩,⟨(R u62 Z1520 62),(R Z6162 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u46 46),(R Z7168 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z5379 u26 26) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1782,Z6579,Z1782,Z1782⟩,⟨Z2663,Z7455,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4260 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1127 u94 94),Z5562,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,(R Z6792 u119 119),Z1972,Z1972⟩,⟨(R u121 Z2955 121),(R Z7628 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R (R Z4937 u26 26) u90 90),Z629,Z629⟩,⟨(R u28 Z1348 28),(R Z5864 u124 124),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R Z2162 u46 46),Z6926,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3386,(R (R Z7851 u52 52) u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z797 76),Z5243,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1588 127),Z6266,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2396,Z7209,Z2396,Z2396⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5318 u26 26) u90 90),Z864,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6354,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7273,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1032,(R (R (R Z5404 u26 26) u90 90) u114 114),Z1032,Z1032⟩,⟨(R (R u36 Z1839 36) u52 52),Z6675,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7496,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4295 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1182,(R Z5632 u114 114),Z1182,Z1182⟩,⟨(R u36 Z2031 36),(R Z6837 u52 52),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7703 u52 52),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z689,(R Z5040 u124 124),Z689,Z689⟩,⟨(R u28 Z1401 28),Z6014,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2223,Z7016,Z2223,Z2223⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5336 u26 26) u90 90),Z926,Z926⟩,⟨(R u65 Z1701 65),Z6430,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z7326,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4060 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R Z5458 u114 114),Z1072,Z1072⟩,⟨Z1909,Z6727,Z1909,Z1909⟩,⟨(R Z2851 u63 63),Z7552,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z574 76),Z4358,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1215,(R Z5748 u124 124),Z1215,Z1215⟩,⟨(R (R Z2078 u72 72) u100 100),Z6870,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z7780 u52 52),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5084 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1485,Z6079,Z1485,Z1485⟩,⟨Z2254,Z7101,Z2254,Z2254⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z964,(R (R Z5366 u26 26) u90 90),Z964,Z964⟩,⟨Z1756,Z6498,Z1756,Z1756⟩,⟨(R Z2634 u52 52),(R Z7394 u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4220,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1102 u54 54),(R Z5506 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1951,Z6773,Z1951,Z1951⟩,⟨(R u57 Z2936 57),Z7606,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z602,Z4624,Z602,Z602⟩,⟨(R u121 Z1274 121),(R Z5802 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6893,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7814 u119 119),Z3353,Z3353⟩⟩,⟨⟨Z778,(R (R Z5195 u26 26) u90 90),Z778,Z778⟩,⟨Z1565,Z6190,Z1565,Z1565⟩,⟨(R u111 Z2336 111),Z7182,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3828,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z997,(R (R (R Z5384 u26 26) u90 90) u114 114),Z997,Z997⟩,⟨Z1808,(R Z6599 u119 119),Z1808,Z1808⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z7466 u52 52),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4264 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),(R Z5582 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,Z6800,Z1976,Z1976⟩,⟨(R u121 Z2962 121),Z7639,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z641,(R (R Z4942 u26 26) u90 90),Z641,Z641⟩,⟨Z1355,Z5954,Z1355,Z1355⟩,⟨Z2180,Z6953,Z2180,Z2180⟩,Z3413⟩,⟨⟨Z811,(R Z5262 u114 114),Z811,Z811⟩,⟨(R u127 Z1594 127),Z6278,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2431 111),Z7221,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R Z5290 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1606,Z6314,Z1606,Z1606⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7234,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1006,(R (R Z5390 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1817,(R Z6622 u52 52),Z1817,Z1817⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z7474,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z458,(R (R Z4274 u26 26) u90 90),Z458,Z458⟩,⟨(R u7 Z1145 7),(R Z5606 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7662,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4947 u26 26) u90 90),Z651,Z651⟩,⟨Z1381,Z5974,Z1381,Z1381⟩,⟨Z2188,Z6974,Z2188,Z2188⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R (R Z5323 u26 26) u90 90),Z887,Z887⟩,⟨(R u1 Z1663 1),Z6379,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2485 111),(R Z7282 u119 119),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R Z295 u72 72),Z3875,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1049,(R (R (R Z5410 u26 26) u90 90) u124 124),Z1049,Z1049⟩,⟨Z1885,(R Z6695 u52 52),Z1885,Z1885⟩,⟨(R u126 Z2813 126),Z7508,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4306 u26 26) u90 90) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1200,(R Z5650 u124 124),Z1200,Z1200⟩,⟨Z2038,Z6857,Z2038,Z2038⟩,⟨(R (R Z3092 u52 52) u64 64),Z7712,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z5071 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6042,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u111 Z2233 111),(R Z7026 u119 119),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R (R Z5343 u26 26) u90 90),Z942,Z942⟩,⟨(R u36 Z1715 36),(R Z6446 u119 119),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2550 121),Z7347,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4092,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,Z5473,Z1077,Z1077⟩,⟨Z1921,Z6748,Z1921,Z1921⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7562 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4516,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1226,(R Z5766 u124 124),Z1226,Z1226⟩,⟨Z2083,(R Z6877 u119 119),Z2083,Z2083⟩,⟨Z3322,Z7787,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z5098,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6095 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),Z7146,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,(R (R (R Z5371 u26 26) u90 90) u124 124),Z970,Z970⟩,⟨(R Z1763 u114 114),Z6518,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2647,Z7416,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4253 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R Z5540 u124 124),Z1114,Z1114⟩,⟨Z1962,Z6780,Z1962,Z1962⟩,⟨(R u57 Z2943 57),(R Z7616 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z618,(R Z4724 u124 124),Z618,Z618⟩,⟨(R Z1282 u90 90),(R Z5833 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2128 121),(R Z6899 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z7825 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5201 u26 26) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1580,Z6214,Z1580,Z1580⟩,⟨(R u126 Z2384 126),Z7196,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3653,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5305 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1617 28),Z6326,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7259,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1015,(R (R (R Z5395 u26 26) u90 90) u124 124),Z1015,Z1015⟩,⟨(R u36 Z1823 36),(R Z6646 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2741 u54 54),(R Z7481 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4282 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1158 71),(R Z5615 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7673,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,Z4953,Z657,Z657⟩,⟨(R Z1388 u92 92),Z5994,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2204,Z6986,Z2204,Z2204⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z911 u90 90),(R (R Z5329 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1680,Z6406,Z1680,Z1680⟩,⟨Z2498,(R (R Z7292 u52 52) u119 119),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z302 7),Z3879,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,Z5418,Z1056,Z1056⟩,⟨Z1895,Z6714,Z1895,Z1895⟩,⟨Z2828,(R Z7520 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z523 76),Z4332,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1204,(R Z5723 u124 124),Z1204,Z1204⟩,⟨(R u36 Z2047 36),(R Z6862 u119 119),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 Z3183 62),(R Z7722 u119 119),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5077 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1455,Z6057,Z1455,Z1455⟩,⟨Z2243,Z7041,Z2243,Z2243⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z947,(R (R Z5347 u26 26) u90 90),Z947,Z947⟩,⟨(R u36 Z1724 36),Z6469,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7377,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4130,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1082,(R Z5479 u124 124),Z1082,Z1082⟩,⟨Z1928,Z6756,Z1928,Z1928⟩,⟨Z2923,(R Z7576 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4556,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1233 u72 72),(R (R Z5777 u114 114) u124 124),(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨(R u57 Z2095 57),Z6885,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,Z7799,Z3328,Z3328⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5113 u124 124),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u62 Z1510 62),Z6146,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,Z7159,Z2313,Z2313⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z975 28),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1771 36),Z6574,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2660 u119 119),(R Z7422 u119 119),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4257 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1123 u94 94),(R Z5557 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1968,Z6787,Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z7622 u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,Z4917,Z625,Z625⟩,⟨(R u28 Z1344 28),(R Z5850 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2157 u46 46),Z6910,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3382,(R (R Z7842 u52 52) u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5206 u26 26) u90 90) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1584,Z6245,Z1584,Z1584⟩,⟨(R u126 Z2391 126),Z7206,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5314 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1630 u64 64),Z6335,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u111 Z2449 111),Z7266,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z269,Z3860,Z269,Z269⟩,⟨(R Z1021 u92 92),(R (R Z5400 u26 26) u90 90),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z1831 36),(R Z6666 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2767 u119 119) u125 125),Z7493,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1169 71),Z5627,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6833,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3033 57),(R Z7680 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,(R Z4985 u114 114),Z680,Z680⟩,⟨(R Z1392 u92 92),Z6006,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2217,Z7010,Z2217,Z2217⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5333 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u65 Z1695 65),Z6425,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z7306 u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4052,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1064,Z5434,Z1064,Z1064⟩,⟨Z1902,Z6723,Z1902,Z1902⟩,⟨Z2848,(R Z7544 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z535,Z4344,Z535,Z535⟩,⟨Z1210,(R (R Z5741 u114 114) u124 124),Z1210,Z1210⟩,⟨Z2059,(R Z6867 u52 52),Z2059,Z2059⟩,⟨(R u126 Z3207 126),Z7770,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5081 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1470,Z6074,Z1470,Z1470⟩,⟨Z2248,Z7076,Z2248,Z2248⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,(R (R Z5363 u26 26) u90 90),Z954,Z954⟩,⟨Z1729,Z6478,Z1729,Z1729⟩,⟨Z2613,(R Z7387 u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z4180,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1098 u54 54),(R Z5496 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6762 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2929 u119 119) u128 128),Z7599,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4584 u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u57 Z1250 57),(R Z5794 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2112 121),Z6889,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3341,Z7808,Z3341,Z3341⟩⟩,⟨⟨Z772,(R (R Z5181 u114 114) u124 124),Z772,Z772⟩,⟨Z1553,Z6174,Z1553,Z1553⟩,⟨(R u111 Z2325 111),Z7174,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z982,(R (R (R Z5380 u26 26) u90 90) u124 124),Z982,Z982⟩,⟨Z1791,Z6586,Z1791,Z1791⟩,⟨(R Z2664 u119 119),Z7461,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4261 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1128 u94 94),(R Z5564 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,Z6793,Z1973,Z1973⟩,⟨(R u121 Z2956 121),(R (R Z7632 u52 52) u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R (R Z4938 u26 26) u90 90),Z631,Z631⟩,⟨(R u28 Z1349 28),Z5895,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2164,Z6928,Z2164,Z2164⟩,Z3388⟩,⟨⟨Z800,(R Z5245 u124 124),Z800,Z800⟩,⟨(R u127 Z1589 127),Z6269,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u111 Z2428 111),Z7210,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,(R (R Z5319 u26 26) u90 90),Z871,Z871⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6358,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7276 u52 52),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨Z1038,(R (R (R Z5405 u26 26) u90 90) u114 114),Z1038,Z1038⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z6682 u52 52),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 Z2800 126),(R Z7499 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,(R (R Z4298 u26 26) u90 90),Z493,Z493⟩,⟨Z1189,(R Z5639 u114 114),Z1189,Z1189⟩,⟨Z2032,Z6850,Z2032,Z2032⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7706,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z693,(R (R Z5045 u114 114) u124 124),Z693,Z693⟩,⟨(R u28 Z1403 28),(R Z6022 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2224,Z7017,Z2224,Z2224⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z5337 u26 26) u90 90),Z932,Z932⟩,⟨(R u65 Z1703 65),Z6434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z7328,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,(R Z5462 u124 124),Z1073,Z1073⟩,⟨Z1911,(R Z6729 u52 52),Z1911,Z1911⟩,⟨Z2878,Z7553,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z576 76),Z4360,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1217,(R Z5750 u124 124),Z1217,Z1217⟩,⟨(R (R Z2079 u72 72) u100 100),(R Z6872 u52 52),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z3317,Z7782,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5085 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1487,Z6081,Z1487,Z1487⟩,⟨(R u36 Z2256 36),(R Z7105 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,(R (R (R Z5367 u26 26) u90 90) u114 114),Z966,Z966⟩,⟨(R (R Z1759 u100 100) u114 114),Z6502,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2635 u52 52),Z7404,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4232 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5510,Z1103,Z1103⟩,⟨Z1952,Z6774,Z1952,Z1952⟩,⟨(R u57 Z2938 57),Z7607,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z605,(R Z4626 u114 114),Z605,Z605⟩,⟨(R u121 Z1276 121),(R (R Z5805 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z6894,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3355,(R (R Z7817 u52 52) u119 119),Z3355,Z3355⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5197 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1574,Z6198,Z1574,Z1574⟩,⟨(R Z2346 u125 125),(R Z7187 u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3581⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z999,(R (R Z5385 u26 26) u90 90),Z999,Z999⟩,⟨(R Z1813 u100 100),Z6602,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7468,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4269 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R Z5584 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z6801,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7641 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,(R (R Z4943 u26 26) u90 90),Z644,Z644⟩,⟨Z1358,Z5958,Z1358,Z1358⟩,⟨Z2183,Z6955,Z2183,Z2183⟩,Z3415⟩,⟨⟨(R u1 Z814 1),Z5264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1595 127),(R Z6286 u52 52),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2432 111),Z7222,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5296 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1611 28),Z6318,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u111 Z2438 111),Z7242,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1008,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1008,Z1008⟩,⟨(R u36 Z1819 36),(R Z6626 u119 119),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2719,Z7475,Z2719,Z2719⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4276 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u7 Z1146 7),Z5608,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7665 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4948 u26 26) u90 90),Z652,Z652⟩,⟨Z1384,Z5978,Z1384,Z1384⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R (R Z5324 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2487 111),(R Z7285 u52 52),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R Z296 u72 72),Z3876,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1051,(R (R Z5412 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1888,(R Z6698 u119 119),Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z7510 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,(R (R (R Z4307 u26 26) u90 90) u124 124),Z519,Z519⟩,⟨Z1201,Z5713,Z1201,Z1201⟩,⟨(R u36 Z2041 36),Z6858,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7718,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5073 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z6046,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨(R u111 Z2234 111),Z7027,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5344 u26 26) u90 90),Z943,Z943⟩,⟨Z1717,Z6450,Z1717,Z1717⟩,⟨(R u121 Z2551 121),Z7364,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4096,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1078,Z5474,Z1078,Z1078⟩,⟨Z1923,Z6749,Z1923,Z1923⟩,⟨Z2916,(R Z7563 u119 119),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z585 76),Z4524,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1229 u72 72),(R Z5768 u114 114),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨(R u57 Z2086 57),(R Z6879 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z7789 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5100 u124 124),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1499 u125 125),(R Z6098 u119 119),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2281 76),Z7147,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R Z5373 u26 26) u90 90),Z971,Z971⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6526 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2649,Z7417,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4254 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1115,Z5543,Z1115,Z1115⟩,⟨Z1963,Z6781,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7618,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,(R (R Z4905 u26 26) u90 90),Z620,Z620⟩,⟨Z1341,(R (R Z5841 u114 114) u124 124),Z1341,Z1341⟩,⟨Z2131,(R Z6900 u119 119),Z2131,Z2131⟩,⟨Z3376,(R Z7828 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1581,Z6218,Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z7197,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5308 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1618 28),Z6327,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z7263 u52 52),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R Z1017 u92 92),(R (R (R Z5397 u26 26) u90 90) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z1825 36),(R Z6647 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2744 u54 54),(R Z7482 u119 119),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4284 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1161 71),Z5618,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7674,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨(R Z1389 u92 92),Z5998,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2210 u47 47),Z6988,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z5330 u26 26) u90 90),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u65 Z1689 65),Z6414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),Z7294,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5422,Z1058,Z1058⟩,⟨Z1897,Z6715,Z1897,Z1897⟩,⟨Z2829,Z7533,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z525 76),Z4334,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1205,(R Z5730 u124 124),Z1205,Z1205⟩,⟨Z2050,Z6863,Z2050,Z2050⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7723,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5078 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,Z6058,Z1461,Z1461⟩,⟨(R u36 Z2244 36),Z7047,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R (R Z5348 u26 26) u90 90),Z948,Z948⟩,⟨(R u36 Z1726 36),Z6470,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7383,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4132,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1084,(R Z5488 u114 114),Z1084,Z1084⟩,⟨Z1931,Z6757,Z1931,Z1931⟩,⟨(R (R Z2925 u119 119) u128 128),Z7582,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4560,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1234 u72 72),Z5783,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u57 Z2099 57),Z6886,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3331,(R Z7801 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z758,Z5138,Z758,Z758⟩,⟨(R u62 Z1515 62),Z6150,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7162 u119 119),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5377 u26 26) u90 90),Z976,Z976⟩,⟨(R u36 Z1773 36),Z6577,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2661 u119 119),Z7428,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4258 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u94 94),Z5559,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,Z6788,Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7623,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z626,(R (R Z4921 u26 26) u90 90),Z626,Z626⟩,⟨(R u28 Z1346 28),(R (R Z5855 u114 114) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2159 u46 46),Z6911,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3384,(R Z7844 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z794,(R Z5220 u124 124),Z794,Z794⟩,⟨Z1585,Z6246,Z1585,Z1585⟩,⟨(R u126 Z2393 126),Z7207,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z5316 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,(R Z6342 u52 52),Z1640,Z1640⟩,⟨Z2454,Z7267,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨(R Z1022 u92 92),(R (R (R Z5401 u26 26) u90 90) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z1833 36),(R Z6670 u119 119),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2769 u119 119) u125 125),Z7494,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1172 71),Z5628,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6834,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3034 57),(R Z7683 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,(R Z5010 u124 124),Z682,Z682⟩,⟨Z1393,Z6007,Z1393,Z1393⟩,⟨(R u111 Z2220 111),Z7012,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R (R Z916 u90 90) u114 114),(R (R (R Z5334 u26 26) u90 90) u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u65 Z1698 65),Z6426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z7314,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4056,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,Z5435,Z1067,Z1067⟩,⟨Z1903,Z6725,Z1903,Z1903⟩,⟨(R Z2849 u63 63),Z7546,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z545,(R Z4348 u114 114),Z545,Z545⟩,⟨Z1212,Z5743,Z1212,Z1212⟩,⟨Z2064,(R Z6868 u119 119),Z2064,Z2064⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7772,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1472,Z6077,Z1472,Z1472⟩,⟨(R u36 Z2250 36),Z7089,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5364 u26 26) u90 90),Z958,Z958⟩,⟨Z1732,(R Z6486 u52 52),Z1732,Z1732⟩,⟨Z2629,(R Z7390 u52 52),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4192 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1100 u54 54),(R (R Z5497 u114 114) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6763 u119 119),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2930 u128 128),(R Z7603 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4596,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u57 Z1251 57),(R Z5796 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2115 121),Z6890,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z7810 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z773,(R (R Z5193 u26 26) u90 90),Z773,Z773⟩,⟨Z1554,Z6182,Z1554,Z1554⟩,⟨(R u111 Z2332 111),Z7175,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3550⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3826,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z984 28),(R (R Z5382 u26 26) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1803,(R Z6594 u52 52),Z1803,Z1803⟩,⟨(R Z2665 u119 119),Z7462,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4262 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R Z5573 u114 114),Z1129,Z1129⟩,⟨Z1974,Z6798,Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z7636,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R (R Z4939 u26 26) u90 90),Z632,Z632⟩,⟨(R u28 Z1350 28),Z5935,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2171,Z6940,Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u76 Z803 76),Z5258,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1591,Z6270,Z1591,Z1591⟩,⟨(R u111 Z2429 111),(R Z7213 u52 52),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R Z5320 u26 26) u90 90),Z877,Z877⟩,⟨(R (R Z1656 u94 94) u128 128),Z6370,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7278,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨Z1044,(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),Z1044,Z1044⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6683 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2806 126),Z7505,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4300 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1193,(R (R Z5641 u114 114) u124 124),Z1193,Z1193⟩,⟨Z2033,Z6852,Z2033,Z2033⟩,⟨(R u121 Z3058 121),Z7707,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,(R Z5052 u124 124),Z696,Z696⟩,⟨(R u28 Z1412 28),(R Z6026 u119 119),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u111 Z2226 111),Z7022,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R (R Z5338 u26 26) u90 90) u124 124),Z938,Z938⟩,⟨(R u65 Z1704 65),(R Z6441 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z7330 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4072,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,Z5464,Z1074,Z1074⟩,⟨Z1914,(R Z6730 u119 119),Z1914,Z1914⟩,⟨Z2888,(R Z7555 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z577 76),Z4392,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1219,Z5754,Z1219,Z1219⟩,⟨(R Z2080 u72 72),(R Z6873 u119 119),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z3318,Z7783,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5086 u26 26) u90 90) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6082,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u36 Z2259 36),Z7112,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,(R (R Z5368 u26 26) u90 90),Z967,Z967⟩,⟨(R Z1760 u100 100),Z6506,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2637 u52 52),Z7405,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4240,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,(R Z5515 u114 114),Z1105,Z1105⟩,⟨Z1953,Z6775,Z1953,Z1953⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,(R Z4628 u114 114),Z609,Z609⟩,⟨(R u121 Z1277 121),(R Z5809 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z6895,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,Z7818,Z3357,Z3357⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5198 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1577 u63 63),Z6202,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2377 126),Z7189,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1000,(R (R Z5386 u26 26) u90 90),Z1000,Z1000⟩,⟨(R Z1814 u100 100),Z6606,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7469,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4270 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5600,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z6804 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7653,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z646,(R (R Z4944 u26 26) u90 90),Z646,Z646⟩,⟨Z1367,Z5962,Z1367,Z1367⟩,⟨Z2185,(R Z6957 u52 52),Z2185,Z2185⟩,Z3417⟩,⟨⟨(R u1 Z817 1),(R Z5266 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1597 127),Z6298,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z7225 u52 52),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5298 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1612 28),Z6322,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z7246 u52 52),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1009,(R (R Z5392 u26 26) u90 90),Z1009,Z1009⟩,⟨(R u36 Z1820 36),Z6634,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2735,(R Z7477 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4278 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5611 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7667,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,(R (R Z4949 u26 26) u90 90),Z653,Z653⟩,⟨Z1385,Z5982,Z1385,Z1385⟩,⟨Z2193,Z6978,Z2193,Z2193⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z891,(R (R (R Z5325 u26 26) u90 90) u124 124),Z891,Z891⟩,⟨(R u1 Z1669 1),Z6386,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u111 Z2489 111),(R Z7286 u119 119),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R Z297 u72 72),Z3877,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1053,(R (R (R Z5413 u26 26) u90 90) u124 124),Z1053,Z1053⟩,⟨Z1893,(R (R Z6710 u52 52) u119 119),Z1893,Z1893⟩,⟨(R Z2821 u114 114),Z7516,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4308 u26 26) u90 90) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1202,(R Z5715 u124 124),Z1202,Z1202⟩,⟨(R u36 Z2042 36),Z6859,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7719,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5074 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1447,Z6050,Z1447,Z1447⟩,⟨Z2239,(R Z7029 u52 52),Z2239,Z2239⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,(R (R Z5345 u26 26) u90 90),Z944,Z944⟩,⟨Z1720,Z6462,Z1720,Z1720⟩,⟨(R Z2556 u114 114),Z7366,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R Z5475 u114 114),Z1079,Z1079⟩,⟨Z1924,Z6750,Z1924,Z1924⟩,⟨Z2917,Z7571,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z587 76),(R Z4532 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1231 u72 72),Z5771,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u57 Z2089 57),(R (R Z6883 u52 52) u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R Z7792 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),Z5102,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1504 62),Z6138,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7152,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5374 u26 26) u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1765,(R Z6530 u119 119),Z1765,Z1765⟩,⟨Z2655,Z7418,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4255 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1118,Z5544,Z1118,Z1118⟩,⟨Z1965,Z6785,Z1965,Z1965⟩,⟨(R u57 Z2948 57),Z7619,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,Z4906,Z621,Z621⟩,⟨(R u28 Z1342 28),(R Z5845 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2136,Z6901,Z2136,Z2136⟩,⟨Z3378,(R (R Z7832 u52 52) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z788,(R (R Z5203 u26 26) u90 90),Z788,Z788⟩,⟨Z1582,(R Z6226 u52 52),Z1582,Z1582⟩,⟨(R u126 Z2388 126),(R Z7201 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5310 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1620,Z6330,Z1620,Z1620⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z7264 u119 119),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R Z1018 u92 92),(R (R Z5398 u26 26) u90 90),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z1827 36),(R Z6650 u119 119),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2764,(R Z7484 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z473,(R (R Z4286 u26 26) u90 90),Z473,Z473⟩,⟨(R u71 Z1163 71),(R Z5619 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6827 u52 52),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3022 57),(R Z7676 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4957,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1390 u92 92),Z6002,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2212 u47 47),(R Z6990 u52 52),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u114 114),(R (R Z5331 u26 26) u90 90),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1692 65),Z6418,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7301,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3910 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,Z5423,Z1060,Z1060⟩,⟨Z1899,Z6716,Z1899,Z1899⟩,⟨Z2831,(R Z7537 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z526 76),Z4336,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1207,(R Z5732 u114 114),Z1207,Z1207⟩,⟨Z2054,Z6864,Z2054,Z2054⟩,⟨(R u126 Z3204 126),(R Z7725 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5079 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1464,Z6059,Z1464,Z1464⟩,⟨Z2245,Z7062,Z2245,Z2245⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,(R (R Z5349 u26 26) u90 90),Z950,Z950⟩,⟨(R u36 Z1727 36),Z6471,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2585 u54 54),Z7384,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4172,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1087,(R Z5492 u124 124),Z1087,Z1087⟩,⟨Z1937,Z6758,Z1937,Z1937⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7586 u52 52),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4564,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1235,(R Z5784 u124 124),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6887,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩⟩,⟨⟨Z762,(R Z5142 u114 114),Z762,Z762⟩,⟨(R u62 Z1516 62),Z6154,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7165 u52 52),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z5378 u26 26) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1777,Z6578,Z1777,Z1777⟩,⟨(R Z2662 u119 119),Z7438,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4259 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u94 94),(R Z5560 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,(R Z6791 u52 52),Z1971,Z1971⟩,⟨(R u121 Z2953 121),(R Z7625 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z628,(R Z4935 u124 124),Z628,Z628⟩,⟨(R u28 Z1347 28),(R (R Z5858 u114 114) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2161 u46 46),Z6919,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,(R (R Z7848 u52 52) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z796 76),(R Z5241 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1586 127),Z6262,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2394 126),Z7208,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z5317 u26 26) u90 90),Z859,Z859⟩,⟨(R (R Z1653 u92 92) u94 94),Z6350,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2472,Z7272,Z2472,Z2472⟩⟩,⟨⟨Z272,Z3862,Z272,Z272⟩,⟨Z1023,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1023,Z1023⟩,⟨(R u36 Z1836 36),Z6674,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2770 u125 125),Z7495,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z484,(R (R Z4294 u26 26) u90 90),Z484,Z484⟩,⟨(R Z1177 u119 119),(R Z5630 u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2030,Z6835,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7699,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z683,(R Z5027 u124 124),Z683,Z683⟩,⟨(R u28 Z1399 28),Z6010,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u111 Z2222 111),(R Z7014 u52 52),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5335 u26 26) u90 90),Z917,Z917⟩,⟨(R u65 Z1700 65),Z6427,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2516 57),(R Z7318 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4058 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1070,Z5439,Z1070,Z1070⟩,⟨Z1905,Z6726,Z1905,Z1905⟩,⟨(R Z2850 u63 63),(R Z7550 u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z573 76),Z4356,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1213,(R Z5745 u124 124),Z1213,Z1213⟩,⟨Z2070,Z6869,Z2070,Z2070⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7776,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z5083 u26 26) u90 90),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1484,Z6078,Z1484,Z1484⟩,⟨(R u36 Z2253 36),(R Z7093 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R (R Z5365 u26 26) u90 90),Z961,Z961⟩,⟨Z1743,(R Z6490 u119 119),Z1743,Z1743⟩,⟨Z2632,(R Z7393 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z4216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1101 u54 54),(R Z5501 u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6764,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),Z7605,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z599,(R Z4616 u124 124),Z599,Z599⟩,⟨(R Z1256 u26 26),(R Z5800 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u121 Z2117 121),Z6892,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7813 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z774,(R (R Z5194 u26 26) u90 90),Z774,Z774⟩,⟨Z1564,Z6186,Z1564,Z1564⟩,⟨(R u111 Z2334 111),Z7181,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3559⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3827,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z987 28),(R (R Z5383 u26 26) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1805,(R Z6598 u119 119),Z1805,Z1805⟩,⟨Z2699,Z7463,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4263 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),(R (R Z5575 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z6799,Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z7637,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,(R (R Z4941 u26 26) u90 90),Z635,Z635⟩,⟨(R u28 Z1351 28),Z5939,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2177,Z6941,Z2177,Z2177⟩,Z3412⟩,⟨⟨(R Z808 u72 72),Z5259,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u127 Z1592 127),Z6271,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7220,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R (R Z5321 u26 26) u90 90) u114 114),Z883,Z883⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6374,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7279,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z1046,(R (R Z5408 u26 26) u90 90),Z1046,Z1046⟩,⟨Z1871,(R Z6686 u119 119),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z7506,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4302 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1195,Z5643,Z1195,Z1195⟩,⟨(R u36 Z2035 36),(R Z6854 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z3059 121),Z7708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5057 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6030,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,⟨Z2230,Z7023,Z2230,Z2230⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5341 u26 26) u90 90),Z940,Z940⟩,⟨Z1706,(R Z6442 u52 52),Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7337,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4080,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,Z5466,Z1075,Z1075⟩,⟨Z1919,Z6742,Z1919,Z1919⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7556 u119 119),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4432,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1221,(R Z5755 u114 114),Z1221,Z1221⟩,⟨(R (R Z2081 u72 72) u100 100),Z6874,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z3319,(R Z7785 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5088,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6086,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2269,Z7122,Z2269,Z2269⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,⟨Z968,(R (R Z5369 u26 26) u90 90),Z968,Z968⟩,⟨(R (R Z1761 u100 100) u114 114),Z6510,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2642,Z7406,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z344 7),(R Z4245 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1106,Z5532,Z1106,Z1106⟩,⟨Z1954,(R Z6777 u52 52),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z7612,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z611,Z4636,Z611,Z611⟩,⟨(R u121 Z1279 121),Z5820,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6896,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,(R Z7821 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5199 u26 26) u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1578 u63 63),Z6206,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2380 126),Z7190,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3831,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,(R (R Z5387 u26 26) u90 90),Z1002,Z1002⟩,⟨(R Z1815 u100 100),Z6610,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z7472 u52 52),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z436,(R (R Z4271 u26 26) u90 90),Z436,Z436⟩,⟨(R u7 Z1141 7),Z5601,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z6810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2965,Z7654,Z2965,Z2965⟩⟩,⟨⟨Z647,(R (R Z4945 u26 26) u90 90),Z647,Z647⟩,⟨Z1378,Z5966,Z1378,Z1378⟩,⟨Z2186,Z6965,Z2186,Z2186⟩,Z3418⟩,⟨⟨(R u1 Z819 1),(R Z5275 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u127 Z1598 127),Z6302,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u111 Z2434 111),(R Z7226 u119 119),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3627⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41664 ok41664)
