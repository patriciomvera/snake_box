import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s25102 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1117015862219309152) (lf 286739) (lf 286739)) (node (lf 95669055742090) (lf 1008906378532192310) (lf 95669055742090) (lf 95669055742090)) (node (lf 52232909905995) (lf 1130522262853320712) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315))) (node (node (lf 927837191354269830) (lf 9150539909450900865052) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 135801968320663) (lf 981902372551442490) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025179297) (lf 1130514568285077542) (lf 123710025179297) (lf 123710025179297)) (lf 3211631)) (node (node (lf 10805764233) (lf 126457259802664) (lf 10805764233) (lf 10805764233)) (node (lf 125907571875973) (lf 136352864600140) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164705535279146) (lf 828752500516749320) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 9329000488)) (node (node (lf 6509830173) (lf 864785693569187884) (lf 6509830173) (lf 6509830173)) (node (lf 14295916739) (lf 8855464092651374805076) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 7231844335302459260950) (lf 1859795) (lf 1859795)) (lf 1008911878976176192))) (node (node (node (lf 1335443) (lf 954848888546983964) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 9150548930943806783542) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810525) (lf 1130517865075179532) (lf 1810525) (lf 1810525)) (node (lf 3473723) (lf 7674755358550294872112) (lf 3473723) (lf 3473723))) (node (node (lf 5570256915) (lf 9150666010240467468316) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 126450951569466) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1130525564072607792) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 828750302433935496) (lf 1080980466318344232) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 114362699776136) (lf 1117012567778066522) (lf 114362699776136) (lf 114362699776136)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999)) (lf 1035922481624170540)) (node (node (lf 3422904355) (lf 1116987273641558060) (lf 3422904355) (lf 3422904355)) (node (lf 121510330671253) (lf 9150621006130030886998) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8781623039076013375510) (lf 16577781975) (lf 16577781975)) (lf 131954818244720))) (node (node (node (lf 11074183301) (lf 8043600157037493141532) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446957) (lf 9150620988537844842550) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 8781623070961850581072) (lf 3195211) (lf 3195211))) (node (node (lf 1243039678052057092) (lf 981884780365135912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 483383) (lf 1008911876090331200) (lf 483383) (lf 483383)) (node (lf 129757741613220) (lf 1130534362313244752) (lf 129757741613220) (lf 129757741613220)) (lf 85771235721244)) (node (node (lf 981871590655615114) (lf 1117015860944044072) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 981897982089117834) (lf 1026937269984591948) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946257) (lf 7969687071156861091852) (lf 62129856946257) (lf 62129856946257)) (lf 1008906381149601846)) (node (node (lf 11611185285) (lf 100060658876470) (lf 11611185285) (lf 11611185285)) (node (lf 1108004270019068054) (lf 9150612004428334268512) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105581) (lf 7969903251635556663322) (lf 2105581) (lf 2105581)) (lf 1008922873824018516))) (node (node (node (lf 5167751181) (lf 954873082634993692) (lf 5167751181) (lf 5167751181)) (node (lf 12282388643) (lf 117661166649402) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708973726) (lf 138001058627616) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473755)) (node (node (lf 1237015) (lf 136347495383080) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 8855419045659984740416) (lf 614467) (lf 614467)) (node (lf 6913040425) (lf 7231799291609604079624) (lf 6913040425) (lf 6913040425)) (lf 105562176487464)) (node (node (lf 86322065875085) (lf 8264961094718503436332) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712209) (lf 1080990361923141708) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 8781587004781436207116) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 119856096297018)) (node (node (lf 26940786663461) (lf 8412580088802280210486) (lf 26940786663461) (lf 26940786663461)) (node (lf 136903762043081) (lf 137999447662624) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260675) (lf 6272640672762163413028) (lf 3260675) (lf 3260675)) (lf 1117010364661170262)))) (node (node (node (node (lf 1106053) (lf 1117018061242564708) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 1080963973643862070) (lf 26941055131685) (lf 26941055131685)) (node (lf 12765570287955625000986) (lf 1130485979237498892) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227943) (lf 7969903258232626429990) (lf 3227943) (lf 3227943))) (node (node (lf 663565) (lf 8486484144393913319452) (lf 663565) (lf 663565)) (node (lf 9076626847213796245654) (lf 1008926169741606970) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890961569) (lf 1130534359494672422) (lf 123709890961569) (lf 123709890961569)) (lf 3482023)) (node (node (lf 14563860617) (lf 116553870311464) (lf 14563860617) (lf 14563860617)) (node (lf 8412670170696942895236) (lf 1026937276695609428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742821) (lf 6272640657369000624136) (lf 7315742821) (lf 7315742821)) (lf 136348770959400)) (node (node (lf 12953329823) (lf 1035937877001551916) (lf 12953329823) (lf 12953329823)) (node (lf 14430134419) (lf 9150666041026793046100) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 828753600967917590) (lf 991349) (lf 991349)) (lf 1035933476740448320))) (node (node (node (lf 1409359877) (lf 1035913683047612444) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 981884781439172662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241869853) (lf 1130491477332590612) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 8191327243009885143088) (lf 3408193) (lf 3408193))) (node (node (lf 14161191059) (lf 109962705862696) (lf 14161191059) (lf 14161191059)) (node (lf 3959840795) (lf 136347495776314) (lf 3959840795) (lf 3959840795)) (node (lf 15504007363) (lf 138003206307928) (lf 15504007363) (lf 15504007363)) (lf 3539325)) (node (node (lf 972878685320429704) (lf 1035945568885194792) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1663051) (lf 1117015866312949856) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 972878683709308936) (lf 7449960551) (lf 7449960551)) (lf 100064618299446)) (node (node (lf 12013838499) (lf 8855419034664868462636) (lf 12013838499) (lf 12013838499)) (node (lf 990909030104334484) (lf 8855446081551400173658) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 8781370839695903424538) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 116557561364556))) (node (node (node (lf 1237127) (lf 864776894657544220) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 109964048203834) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338139) (lf 101165405478938) (lf 6510338139) (lf 6510338139)) (lf 3457357)) (node (node (lf 14295408787) (lf 100062672109608) (lf 14295408787) (lf 14295408787)) (node (lf 4362477601) (lf 8265096213702441074752) (lf 4362477601) (lf 4362477601)) (node (lf 843815) (lf 5534653800828964536328) (lf 843815) (lf 843815)) (lf 981870490002604060)) (node (node (lf 18143888236565) (lf 1117018059967332392) (lf 18143888236565) (lf 18143888236565)) (node (lf 59928551661581) (lf 1008926169741606988) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194641) (lf 6272640659568023879692) (lf 7584194641) (lf 7584194641)) (lf 100064887128118)) (node (node (lf 1026915284114751620) (lf 1008906378532044854) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332287348821) (lf 8855473108646722584676) (lf 53332287348821) (lf 53332287348821)) (node (lf 974959) (lf 6494019613846566944800) (lf 974959) (lf 974959)) (lf 116557561544788))) (node (node (node (lf 94567463469188) (lf 1080973872201596956) (lf 94567463469188) (lf 94567463469188)) (node (lf 12416491669) (lf 126457259802682) (lf 12416491669) (lf 12416491669)) (node (lf 1843297) (lf 1130517866417356832) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 12282159251) (lf 963875879145439272) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 8855464081656258527296) (lf 15235375299) (lf 15235375299)) (node (lf 8121098341) (lf 8781325793804024987656) (lf 8121098341) (lf 8121098341)) (lf 9060319272)) (node (node (lf 990879889489084556) (lf 864785690750566444) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 132506252353743) (lf 1117024657037197388) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 7969687075554907602964) (lf 974947) (lf 974947)) (lf 9329000506)) (node (node (lf 3288670247) (lf 9150449851752004452406) (lf 3288670247) (lf 3288670247)) (node (lf 15101272277) (lf 138003608412254) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 6494019616045590200356) (lf 3514795) (lf 3514795)) (lf 1035947770391609434)))) (node (node (node (node (lf 1597573) (lf 131950724382826) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 954863183674900534) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610379350171) (lf 1130493675819008012) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244331) (lf 7453277332776530870314) (lf 3244331) (lf 3244331))) (node (node (lf 401441) (lf 8486511165991677591580) (lf 401441) (lf 401441)) (node (lf 1515703) (lf 1117012562409111610) (lf 1515703) (lf 1515703)) (node (lf 9445746397716005191888) (lf 1130514568553513002) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408249)) (node (node (lf 14563942549) (lf 126450682921000) (lf 14563942549) (lf 14563942549)) (node (lf 21878325314) (lf 981902379933450326) (lf 21878325314) (lf 21878325314)) (node (lf 7584194637) (lf 8191102041038283653128) (lf 7584194637) (lf 7584194637)) (lf 94567060308012)) (node (node (lf 15100813469) (lf 954857684640301100) (lf 15100813469) (lf 15100813469)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7969786155846221561878) (lf 8121147479) (lf 8121147479)) (lf 1116998270033264704))) (node (node (node (lf 4630683653) (lf 774704901707366428) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1008906379203444790) (lf 16040468655) (lf 16040468655)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3178821) (lf 972888582535184458) (lf 3178821) (lf 3178821))) (node (node (lf 12013756563) (lf 94565113888808) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 963880284305670208) (lf 4094124077) (lf 4094124077)) (node (lf 6778560549) (lf 936859781019861066) (lf 6778560549) (lf 6778560549)) (lf 3506559)) (node (node (lf 1270046982634954770) (lf 1026940568519524392) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1486237360156401730) (lf 126457259835494) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 131957436235982) (lf 5682272791614206427148) (lf 131957436235982) (lf 131957436235982)) (lf 109963377696822)) (node (node (lf 15235080355) (lf 1035922479409578028) (lf 15235080355) (lf 15235080355)) (node (lf 52232775720983) (lf 9150612001129799385178) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708208312) (lf 828755800259641370) (lf 136905708208312) (lf 136905708208312)) (lf 125353654517836))) (node (node (node (lf 13490004101) (lf 1026906483658801180) (lf 13490004101) (lf 13490004101)) (node (lf 1080969475564880044) (lf 981890277923356730) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123710025195735) (lf 1130517866014703642) (lf 123710025195735) (lf 123710025195735)) (lf 3424597)) (node (node (lf 1286293) (lf 13422247976) (lf 1286293) (lf 1286293)) (node (lf 106115221553312) (lf 9150539929242110165056) (lf 106115221553312) (lf 106115221553312)) (node (lf 135255904018658) (lf 6493884492663606050824) (lf 135255904018658) (lf 135255904018658)) (lf 85771235967004)) (node (node (lf 33537050976269) (lf 131948912394280) (lf 33537050976269) (lf 33537050976269)) (node (lf 100344827939109294114897932) (lf 1026943867054456908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107185) (lf 828755799320117260) (lf 132507192107185) (lf 132507192107185)) (lf 105562176487482)) (node (node (lf 1324114369164148775) (lf 1080963973643714614) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1549291054346977364) (lf 9150666049822886068324) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17249018097) (lf 7969786161343779700768) (lf 17249018097) (lf 17249018097)) (lf 981902375571374166))) (node (node (node (lf 1433739) (lf 1008892084881031196) (lf 1433739) (lf 1433739)) (node (lf 11946721428) (lf 119852807847994) (lf 11946721428) (lf 11946721428)) (node (lf 53332287299617) (lf 1130496975964553252) (lf 53332287299617) (lf 53332287299617)) (lf 3424613)) (node (node (lf 118208171532435) (lf 1080969471201902632) (lf 118208171532435) (lf 118208171532435)) (node (lf 11953868503918561476612) (lf 9150620994035402981440) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030211084363) (lf 7231817306008113594376) (lf 61030211084363) (lf 61030211084363)) (lf 117656804573224)) (node (node (lf 10805829783) (lf 1026915279751823404) (lf 10805829783) (lf 10805829783)) (node (lf 131956429430990) (lf 8265123246295321624660) (lf 131956429430990) (lf 131956429430990)) (node (lf 13651122103079349665842) (lf 828753600833699860) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 109964048785472)) (node (node (lf 3288670217) (lf 1026930678417883190) (lf 3288670217) (lf 3288670217)) (node (lf 136904298930377) (lf 1130491476527284232) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162391) (lf 828755801064947750) (lf 3162391) (lf 3162391)) (lf 1026943869403299936)))) (node (node (node (node (lf 1597575) (lf 819740897712603164) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 8265105215404137693238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9224371956933029675162) (lf 1130500272888872972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375405) (lf 7969903260431649685546) (lf 3375405) (lf 3375405))) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1117015860944044090) (lf 16711622839) (lf 16711622839)) (node (lf 9445746397715736690848) (lf 138001058758704) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3187075)) (node (node (lf 12416458889) (lf 963886874261880872) (lf 12416458889) (lf 12416458889)) (node (lf 114912455598217) (lf 1080981571735781462) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 7231889363602151653384) (lf 7315497005) (lf 7315497005)) (lf 963864887586111532)) (node (node (lf 1335331) (lf 1026915279751970860) (lf 1335331) (lf 1335331)) (node (lf 102762974726248130400518164) (lf 8486529212276024311894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 936849887629803542) (lf 7986798679) (lf 7986798679)) (lf 119860190339162))) (node (node (node (lf 13221568645) (lf 8486276978811053899804) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 1130517865746268182) (lf 14832853205) (lf 14832853205)) (node (lf 3227975) (lf 1071975470918910040) (lf 3227975) (lf 3227975))) (node (node (lf 46731190509587) (lf 109963377033256) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 1080973874617516096) (lf 4094009373) (lf 4094009373)) (node (lf 129757741859012) (lf 1130534361910591562) (lf 129757741859012) (lf 129757741859012)) (lf 819740903416971292)) (node (node (lf 87421711769747) (lf 1026943867054456872) (lf 87421711769747) (lf 87421711769747)) (node (lf 981897982089117834) (lf 136352864600170) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080995317645164718) (lf 6125012663782550487052) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 954863185889493046)) (node (node (lf 55528357437477) (lf 1116987273641803820) (lf 55528357437477) (lf 55528357437477)) (node (lf 122610110881943) (lf 1117012562409242714) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711431637323710524) (lf 936849887898239002) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 136348770959436))) (node (node (node (lf 1400971) (lf 8043645193033766928412) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 105560230330426) (lf 3959873587) (lf 3959873587)) (node (lf 123710025162911) (lf 1130493677161185312) (lf 123710025162911) (lf 123710025162911)) (lf 3178841)) (node (node (lf 1745045) (lf 123151745237032) (lf 1745045) (lf 1745045)) (node (lf 1153027619828400288) (lf 9150548936441364922432) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135255904018598) (lf 8191020976244990836744) (lf 135255904018598) (lf 135255904018598)) (lf 94567328481320)) (node (node (lf 85837127663781805736230924) (lf 7084369473998944649260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14966972619) (lf 125351439925324) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 7969786150348663422988) (lf 132507057660081) (lf 132507057660081)) (lf 9328754746)) (node (node (lf 1035923583015338118) (lf 7822284278442500816950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564384981) (lf 1117024657037197418) (lf 14564384981) (lf 14564384981)) (node (lf 17248952513) (lf 1071957877122252832) (lf 17248952513) (lf 17248952513)) (lf 117657073172566))) (node (node (node (lf 1695879) (lf 1116978477548535836) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 136347495530554) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944727638820388896) (lf 1130496976098770982) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3441003)) (node (node (lf 10805764245) (lf 117661166649384) (lf 10805764245) (lf 10805764245)) (node (lf 125907571876035) (lf 116561655005260) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 828750301493461000) (lf 61030076604459) (lf 61030076604459)) (lf 123154631229480)) (node (node (lf 14966579351) (lf 900825490133614636) (lf 14966579351) (lf 14966579351)) (node (lf 6107619411) (lf 8486511196778003169364) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603)) (lf 963875882433953856)) (node (node (lf 1342104577746755618) (lf 1117002670965456950) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 9150593986187843240136) (lf 1130500272620437512) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293463) (lf 8191147093527231856678) (lf 3293463) (lf 3293463)) (lf 123154631311456))))) (node (node (node (node (node (lf 548883) (lf 1035953267949748324) (lf 548883) (lf 548883)) (node (lf 94569476931722) (lf 1026920777310109750) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232909840411) (lf 1130525561388253192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083))) (node (node (lf 106505) (lf 8043744272225569259548) (lf 106505) (lf 106505)) (node (lf 828762948696850582) (lf 1008923970718318650) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 141302345490641) (lf 1130517866820010022) (lf 141302345490641) (lf 141302345490641)) (lf 3285391)) (node (node (lf 12416458903) (lf 13422641192) (lf 12416458903) (lf 12416458903)) (node (lf 125908377182341) (lf 963886881912307796) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355929156955920744490) (lf 7453223270889304653832) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 131950455947304)) (node (node (lf 53330676293661) (lf 8855301941074556616748) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674566193072293806102) (lf 1859763) (lf 1859763)) (lf 1026926277217255488))) (node (node (node (lf 1597587) (lf 981870486713860124) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 8265123229802647207990) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 3522875) (lf 7969903263730184568880) (lf 3522875) (lf 3522875))) (node (node (lf 10134659219) (lf 819749693805658152) (lf 10134659219) (lf 10134659219)) (node (lf 4094124075) (lf 1080990361923141690) (lf 4094124075) (lf 4094124075)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (lf 3441021)) (node (node (lf 972865490509791368) (lf 1117009263874179112) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 118760746287240) (lf 1026943873765376096) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856929895) (lf 8191147077034557440008) (lf 62129856929895) (lf 62129856929895)) (lf 94567328989228)) (node (node (lf 6644129827) (lf 954857686116761644) (lf 6644129827) (lf 6644129827)) (node (lf 990910679573217476) (lf 1117010363385987158) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577781943) (lf 8781650060673777647638) (lf 16577781943) (lf 16577781943)) (lf 136352864723064))) (node (node (node (lf 13221666949) (lf 8412535038512355262492) (lf 13221666949) (lf 13221666949)) (node (lf 4362477609) (lf 1080963973644107830) (lf 4362477609) (lf 4362477609)) (node (lf 1008927827197329564) (lf 1130494776270176282) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3260747)) (node (node (lf 1243039678521843716) (lf 1008906378532012072) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 174826644258870) (lf 105560230428736) (lf 174826644258870) (lf 174826644258870)) (node (lf 1892455) (lf 1130525566756962392) (lf 1892455) (lf 1892455)) (lf 954848891969896476)) (node (node (lf 981870491076804746) (lf 1035953265466703912) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 44535388921869) (lf 116555346772044) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 8781343810401557757964) (lf 7584211025) (lf 7584211025)) (lf 1008906381418037302)) (node (node (lf 15369347237) (lf 954863182198292534) (lf 15369347237) (lf 15369347237)) (node (lf 1108007568621101206) (lf 8855473106447699329120) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2105565) (lf 7969930273233320935450) (lf 2105565) (lf 2105565)) (lf 1008922874092453972))) (node (node (node (lf 42334217805837) (lf 981894680399265820) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 119860189937722) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926708908190) (lf 1130511269347491872) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139)) (node (node (lf 152835740327954) (lf 109964048203816) (lf 152835740327954) (lf 152835740327954)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 8121098343) (lf 7453160220494521352200) (lf 8121098343) (lf 8121098343)) (lf 105562444922920)) (node (node (lf 121506840682637) (lf 8412535047308448284716) (lf 121506840682637) (lf 121506840682637)) (node (lf 62128917192781) (lf 1117019159478976588) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107209818288) (lf 5903633724897170210836) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 123154631229498)) (node (node (lf 22542605918217) (lf 8486367065097252634678) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564384969) (lf 137999716098084) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391)) (lf 1008926172627337306)))) (node (node (node (node (lf 1138821) (lf 126453166194790) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1116992771199696950) (lf 26941055131661) (lf 26941055131661)) (node (lf 12765570287955624935450) (lf 1130488178260787212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711))) (node (node (lf 270345) (lf 8855419025868775440412) (lf 270345) (lf 270345)) (node (lf 1107986675685179542) (lf 1026940568519524410) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890896033) (lf 1130500274902138922) (lf 123709890896033) (lf 123709890896033)) (lf 3359091)) (node (node (lf 14564139159) (lf 119852807847976) (lf 14564139159) (lf 14564139159)) (node (lf 1026937276495052932) (lf 1035944475950366804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742797) (lf 6494001586253917896712) (lf 7315742797) (lf 7315742797)) (lf 819749699509993516)) (node (node (lf 15100813471) (lf 109962706370604) (lf 15100813471) (lf 15100813471)) (node (lf 14698569923) (lf 981902373625217110) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 828759098526138390) (lf 958565) (lf 958565)) (lf 105562445267008))) (node (node (node (lf 2483101701) (lf 85769020833820) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 8855419040162426601526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510321749) (lf 936830094205911060) (lf 6510321749) (lf 6510321749)) (node (lf 3506497) (lf 8781650074967428808752) (lf 3506497) (lf 3506497))) (node (node (lf 10403111059) (lf 94563100622888) (lf 10403111059) (lf 10403111059)) (node (lf 3959775259) (lf 1117024657037197370) (lf 3959775259) (lf 3959775259)) (node (lf 15504007331) (lf 138003608961118) (lf 15504007331) (lf 15504007331)) (lf 3359103)) (node (node (lf 972878685320413320) (lf 1080981565829988392) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 50032947060803) (lf 1035953272043389028) (lf 50032947060803) (lf 50032947060803)) (node (lf 1648379043718709350) (lf 999900281473581064) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 100064886734902)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 990910679573102740) (lf 9150593986731289870426) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754200477912) (lf 6272640667264605274138) (lf 140754200477912) (lf 140754200477912)) (lf 119856096297036))) (node (node (node (lf 1368199) (lf 109961632235548) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 105558217064506) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338135) (lf 138001058578458) (lf 6510338135) (lf 6510338135)) (lf 3490125)) (node (node (lf 10537312403) (lf 1080963973643681832) (lf 10537312403) (lf 10537312403)) (node (lf 1441187618913386528) (lf 8412670166292385923136) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7449927719) (lf 5682227753418909384712) (lf 7449927719) (lf 7449927719)) (lf 1008892087766876188)) (node (node (lf 18143888236557) (lf 126450951569448) (lf 18143888236557) (lf 18143888236557)) (node (lf 100344827939109294114947140) (lf 1026940568519524428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7583965233) (lf 6494001588452941152268) (lf 7583965233) (lf 7583965233)) (lf 1080963975456096310)) (node (node (lf 56628540153895) (lf 1026920777309962294) (lf 56628540153895) (lf 56628540153895)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 974943) (lf 7674611234566125731872) (lf 974943) (lf 974943)) (lf 1080980468130512980))) (node (node (node (lf 94568470126730) (lf 1117002669220626460) (lf 94568470126730) (lf 94568470126730)) (node (lf 12349489316) (lf 131954818023482) (lf 12349489316) (lf 12349489316)) (node (lf 53332690018385) (lf 1130522264463933472) (lf 53332690018385) (lf 53332690018385)) (lf 3440993)) (node (node (lf 14429642899) (lf 981890277923356712) (lf 14429642899) (lf 14429642899)) (node (lf 1017928978064244931) (lf 9150611986836148224064) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7584129065) (lf 6125012661583527231496) (lf 7584129065) (lf 7584129065)) (lf 9328754728)) (node (node (lf 990878240020267148) (lf 109962705977388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 132506252353737) (lf 8412679184486756958292) (lf 132506252353737) (lf 132506252353737)) (node (lf 974931) (lf 8781343814799604269076) (lf 974931) (lf 974931)) (lf 131950724382778)) (node (node (lf 2751782921) (lf 954873084379824182) (lf 2751782921) (lf 2751782921)) (node (lf 136903762026697) (lf 1130480481410842632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 828755800930730020) (lf 3326217) (lf 3326217)) (lf 119856096428122)))) (node (node (node (node (lf 1138823) (lf 136348770959466) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 8855392018564662329398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610245066907) (lf 1130494775330652172) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 909828291207708714) (lf 3260715) (lf 3260715))) (node (node (lf 663585) (lf 8855446047466539712540) (lf 663585) (lf 663585)) (node (lf 16711622839) (lf 1026943867054456890) (lf 16711622839) (lf 16711622839)) (node (lf 8302034753247350751392) (lf 1130517867088445482) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424633)) (node (node (lf 12416360585) (lf 7114162216) (lf 12416360585) (lf 12416360585)) (node (lf 21878325334) (lf 1008923977697722454) (lf 21878325334) (lf 21878325334)) (node (lf 7584194605) (lf 8781397851398063046664) (lf 7584194605) (lf 7584194605)) (lf 94567328743468)) (node (node (lf 123708011454621) (lf 963864884029259820) (lf 123708011454621) (lf 123708011454621)) (node (lf 102762974726248130400632900) (lf 1008923971389489238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 8191147084731138834454) (lf 8121147447) (lf 8121147447)) (lf 13422911564))) (node (node (node (lf 9463472261) (lf 7084324429206577840156) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 8855446061760190873654) (lf 11745452199) (lf 11745452199)) (node (lf 6241820701) (lf 1130500273559961622) (lf 6241820701) (lf 6241820701)) (node (lf 3195205) (lf 972891881070067792) (lf 3195205) (lf 3195205))) (node (node (lf 14161240211) (lf 1116987273641295912) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 1008916280579457088) (lf 4094124061) (lf 4094124061)) (node (lf 107598678076771388835266596) (lf 1130517869235929162) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 85770966990876)) (node (node (lf 1270064574820999186) (lf 1035947767908483112) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1486246156249423938) (lf 1080990367828803686) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 131957436235950) (lf 5903633720499123699724) (lf 131957436235950) (lf 131957436235950)) (lf 109963377729590)) (node (node (lf 15235113123) (lf 8855473077860397006892) (lf 15235113123) (lf 15235113123)) (node (lf 5973401623) (lf 1035947768177016922) (lf 5973401623) (lf 5973401623)) (node (lf 140754200232120) (lf 7453250302382673575962) (lf 140754200232120) (lf 140754200232120)) (lf 126453166161996))) (node (node (node (lf 109960357789828) (lf 85769020981276) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281685166) (lf 1008911876090232890) (lf 131954281685166) (lf 131954281685166)) (node (lf 123710025195727) (lf 999883787524096026) (lf 123710025195727) (lf 123710025195727)) (lf 3490133)) (node (node (lf 14295474325) (lf 116553870164008) (lf 14295474325) (lf 14295474325)) (node (lf 140750441873584) (lf 8043744292016778559552) (lf 140750441873584) (lf 140750441873584)) (node (lf 1108016365720846502) (lf 7453115184498247565320) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1080949681804935196)) (node (node (lf 85837127663781805736280084) (lf 136347495776296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027448523) (lf 123152416637004) (lf 14027448523) (lf 14027448523)) (node (lf 141303419363537) (lf 7453250294686092181516) (lf 141303419363537) (lf 141303419363537)) (lf 105562444922938)) (node (node (lf 127005875298467) (lf 1116992771199549494) (lf 127005875298467) (lf 127005875298467)) (node (lf 1549304248486510676) (lf 1080990361923174502) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17249018081) (lf 8781442900588476366880) (lf 17249018081) (lf 17249018081)) (lf 1008923973335646294))) (node (node (node (lf 1695883) (lf 1026906483658948636) (lf 1695883) (lf 1695883)) (node (lf 12349374612) (lf 123151745384506) (lf 12349374612) (lf 12349374612)) (node (lf 12986944728738600517712) (lf 1130514568150859812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457381)) (node (node (lf 118209782145171) (lf 1116998268757737512) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953940561512599404548) (lf 1080969471202246720) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61030211084331) (lf 7453178234893030866952) (lf 61030211084331) (lf 61030211084331)) (lf 117657073008680)) (node (node (lf 14966595743) (lf 94565114003500) (lf 14966595743) (lf 14966595743)) (node (lf 1728595) (lf 8855419056655101018196) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 6494019607249497178132) (lf 2056439) (lf 2056439)) (lf 109964048818240)) (node (node (lf 1400875) (lf 1035937877672640566) (lf 1400875) (lf 1400875)) (node (lf 15101272265) (lf 1130493675550572552) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 8781415882289246978086) (lf 3211543) (lf 3211543)) (lf 1026943869671735392)))) (node (node (node (node (lf 1204363) (lf 85765799608348) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 8486466144289054965814) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224371956933029609626) (lf 101164465954828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440941) (lf 936849889374634032) (lf 3440941) (lf 3440941))) (node (node (lf 1812111379) (lf 8855473069064303984668) (lf 1812111379) (lf 1812111379)) (node (lf 1581241) (lf 1035953265466703930) (lf 1581241) (lf 1581241)) (node (lf 9445746396616225063072) (lf 1130514568956166192) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3219847)) (node (node (lf 14563942537) (lf 1008922871206674472) (lf 14563942537) (lf 14563942537)) (node (lf 119310502109321) (lf 1117010368754810966) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 7453250292487068925960) (lf 16175177957) (lf 16175177957)) (lf 981879286095626284)) (node (node (lf 2617548835) (lf 1035922479140929580) (lf 2617548835) (lf 2617548835)) (node (lf 121510330785941) (lf 8855464093750886432854) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 999900282413105174) (lf 16712130791) (lf 16712130791)) (lf 123158725189728))) (node (node (node (lf 10000375941) (lf 8855211860285916020764) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 9150611981338590085174) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853149) (lf 1130525562327777302) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 1071978769453793374) (lf 3260743) (lf 3260743))) (node (node (lf 46731190509573) (lf 100060658843688) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362559543) (lf 1117002671636545600) (lf 4362559543) (lf 4362559543)) (node (lf 129757741858980) (lf 999913474338046032) (lf 129757741858980) (lf 129757741858980)) (lf 85771235573788)) (node (node (lf 120407194837147) (lf 1035951066443415592) (lf 120407194837147) (lf 120407194837147)) (node (lf 113263322349706) (lf 1117024662405972080) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678)) (lf 963870384875814966)) (node (node (lf 11611185315) (lf 9150666019036560490540) (lf 11611185315) (lf 11611185315)) (node (lf 1108007568621101266) (lf 9150666044325327929434) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105595) (lf 972878684917268506) (lf 2105595) (lf 2105595)) (lf 963886877550231636))) (node (node (node (lf 1663115) (lf 8855301932278463594524) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 1080969471201902650) (lf 1499315) (lf 1499315)) (node (lf 122610245099727) (lf 1130494776672829472) (lf 122610245099727) (lf 122610245099727)) (lf 3277145)) (node (node (lf 10537312389) (lf 125351036928040) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 5682272789415183171592) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064886702120)) (node (node (lf 88521223397525) (lf 900819992575393836) (lf 88521223397525) (lf 88521223397525)) (node (lf 16040714443) (lf 1080989262411497548) (lf 16040714443) (lf 16040714443)) (node (lf 141303419117745) (lf 8781442889593360089100) (lf 141303419117745) (lf 141303419117745)) (lf 116557561364538)) (node (node (lf 1035927981061849222) (lf 7896071254737473241142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709622509769) (lf 137997837049864) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 7969930276531855818784) (lf 17248821441) (lf 17248821441)) (lf 1080981567373705302))) (node (node (node (lf 1433759) (lf 8265096193911231774748) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 1008922871206674490) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025212113) (lf 1130500274633703462) (lf 123710025212113) (lf 123710025212113)) (lf 3457387)) (node (node (lf 10134659209) (lf 119860189937704) (lf 10134659209) (lf 10134659209)) (node (lf 125908377182403) (lf 123158724870220) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830516477995) (lf 7969714090555602108424) (lf 58830516477995) (lf 58830516477995)) (lf 125353386082344)) (node (node (lf 999887088878043286) (lf 864785691555921964) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5839151123) (lf 8855446078252865290324) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 972878684514615316) (lf 2056419) (lf 2056419)) (lf 963875882702389312)) (node (node (lf 1342130966965354539) (lf 954863182198439990) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1794139) (lf 138001058430984) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 8781442903887011250214) (lf 3326231) (lf 3326231)) (lf 1080987064931844192))))) (node (node (node (node (node (lf 548899) (lf 125353654567012) (lf 548899) (lf 548899)) (node (lf 95668988559498) (lf 1035927976699068470) (lf 95668988559498) (lf 95668988559498)) (node (lf 50033349713947) (lf 1130534357481406472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 999900283486847014) (lf 3490077) (lf 3490077))) (node (node (lf 270349) (lf 8265123215508996046876) (lf 270349) (lf 270349)) (node (lf 1107986675685277862) (lf 1080981565829988410) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025113761) (lf 1130522264866586662) (lf 123710025113761) (lf 123710025113761)) (lf 3408241)) (node (node (lf 14563942551) (lf 131954818023464) (lf 14563942551) (lf 14563942551)) (node (lf 954873085387358340) (lf 981901280421822548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 8191093033839028895752) (lf 1941613) (lf 1941613)) (lf 131950724382760)) (node (node (lf 10805829789) (lf 9150449846254446313516) (lf 10805829789) (lf 10805829789)) (node (lf 14698602707) (lf 8855473099850629562452) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691)) (lf 1026926277485690944))) (node (node (node (lf 1597603) (lf 1008892084880736284) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 8412697182392592056374) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6241869909) (lf 1130534357749841932) (lf 6241869909) (lf 6241869909)) (node (lf 3244351) (lf 7969930285327948841008) (lf 3244351) (lf 3244351))) (node (node (lf 10403094675) (lf 94561892663336) (lf 10403094675) (lf 10403094675)) (node (lf 4094124059) (lf 1117019159478976570) (lf 4094124059) (lf 4094124059)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (lf 3473789)) (node (node (lf 972878685320429716) (lf 1008923970718318632) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 118761216090248) (lf 1035951073020133472) (lf 118761216090248) (lf 118761216090248)) (node (lf 7584211051) (lf 8781442887394336833544) (lf 7584211051) (lf 7584211051)) (lf 1080958477897957420)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 990910679573217428) (lf 9150666042126304673878) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577650871) (lf 828750302701420570) (lf 16577650871) (lf 16577650871)) (lf 136352864755832))) (node (node (node (lf 13221798021) (lf 8486322014807327686684) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446953) (lf 1116992771199942710) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (lf 3293515)) (node (node (lf 10537312403) (lf 1026920777309929512) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 1080969471202000960) (lf 1581121) (lf 1581121)) (node (lf 909415) (lf 1071978764957499486) (lf 909415) (lf 909415)) (lf 954848892238331932)) (node (node (lf 981871590588432522) (lf 125351439925288) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 42336231399437) (lf 1080980466318344268) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 6272613637970259607564) (lf 7584210993) (lf 7584210993)) (lf 1026920779927552054)) (node (node (lf 125905692565637) (lf 963870381587251254) (lf 125905692565637) (lf 125905692565637)) (node (lf 1108007568553951382) (lf 1117015860944126048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1941725) (lf 8781623041275036631066) (lf 1941725) (lf 1941725)) (lf 1026937272333533268))) (node (node (node (lf 774704907278172292) (lf 1008916278163537948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416606373) (lf 123158724870202) (lf 12416606373) (lf 12416606373)) (node (lf 1008928926440472734) (lf 1130514567882424352) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211615)) (node (node (lf 152837887811602) (lf 105558217064488) (lf 152837887811602) (lf 152837887811602)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 7584145449) (lf 7674521149379438624776) (lf 7584145449) (lf 7584145449)) (lf 13422878760)) (node (node (lf 720662262378037388) (lf 8855256905078282829868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 123709085573321) (lf 131948912394316) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153054011731607728) (lf 6493929535256949604372) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 125353654517818)) (node (node (lf 2751782949) (lf 864791191127326774) (lf 2751782949) (lf 2751782949)) (node (lf 16711885015) (lf 138000118751274) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 828753601907441700) (lf 3293443) (lf 3293443)) (lf 1026940571136852058)))) (node (node (node (node (lf 1204357) (lf 1080990363735162982) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765561280206010400794) (lf 720652914045222924) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3309863) (lf 8191327237512327004198) (lf 3309863) (lf 3309863))) (node (node (lf 401417) (lf 9150566931048665137180) (lf 401417) (lf 401417)) (node (lf 1107986125593821334) (lf 1035947767908483130) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345441489) (lf 101166479220778) (lf 141302345441489) (lf 141302345441489)) (lf 3252619)) (node (node (lf 10805747849) (lf 123151745384488) (lf 10805747849) (lf 10805747849)) (node (lf 6912925763) (lf 1080980472224153684) (lf 6912925763) (lf 6912925763)) (node (lf 7315742765) (lf 828753600028393480) (lf 7315742765) (lf 7315742765)) (lf 94567328596012)) (node (node (lf 123708011454623) (lf 1080973873275338796) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698569875) (lf 8855419057754612645974) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 7231916392896497319958) (lf 958549) (lf 958549)) (lf 1080969473014235200))) (node (node (node (lf 1409392645) (lf 1080949679992406044) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 9150566945342316298294) (lf 11879702699) (lf 11879702699)) (node (lf 6510321741) (lf 1130488178931875862) (lf 6510321741) (lf 6510321741)) (node (lf 3522881) (lf 936856486981271620) (lf 3522881) (lf 3522881))) (node (node (lf 12013723795) (lf 954857684640038952) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 109964048302144) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 1269787) (lf 1117010363385823272) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 1080989268317175908) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 7969903241739952013320) (lf 132507192058063) (lf 132507192058063)) (lf 864791193073483830)) (node (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 1761367) (lf 8486529214475047567450) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 828753601236353050) (lf 140754200477880) (lf 140754200477880)) (lf 123154362794060))) (node (node (node (lf 1122313) (lf 85767007715356) (lf 1122313) (lf 1122313)) (node (lf 105564995961004) (lf 954868679756480570) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376087639) (lf 1130514567479771162) (lf 6376087639) (lf 6376087639)) (lf 3375445)) (node (node (lf 117108525670547) (lf 1116992771199516712) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288670369) (lf 8486457142587358347328) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 6124949611188743929864) (lf 131407143526567) (lf 131407143526567)) (lf 1026906486276390940)) (node (node (lf 15944730714125) (lf 1080990361923141672) (lf 15944730714125) (lf 15944730714125)) (node (lf 100344827939109294114947084) (lf 1080983764853276748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510795824) (lf 828753600296828940) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1116992772206690358)) (node (node (lf 1324087979945549858) (lf 1035927976698921014) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 66526963769431) (lf 1080989262411546724) (lf 66526963769431) (lf 66526963769431)) (node (lf 909407) (lf 828759099197227040) (lf 909407) (lf 909407)) (lf 1117009264881107028))) (node (node (node (lf 774704907278172292) (lf 954848888547278876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12349489300) (lf 136352864600122) (lf 12349489300) (lf 12349489300)) (node (lf 53332690018337) (lf 1130525562998865952) (lf 53332690018337) (lf 53332690018337)) (lf 3490145)) (node (node (lf 12282224791) (lf 1026926274868150312) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 1035933474525855808) (lf 1613893) (lf 1613893)) (node (lf 8120999977) (lf 6272586614173472079880) (lf 8120999977) (lf 8120999977)) (lf 116557292929064)) (node (node (lf 990879889489035404) (lf 94563100737580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 123159329751240) (lf 8855401042256591503444) (lf 123159329751240) (lf 123159329751240)) (node (lf 811091) (lf 7674566191972782178324) (lf 811091) (lf 811091)) (lf 136348502523962)) (node (node (lf 3288670245) (lf 963880283634581558) (lf 3288670245) (lf 3288670245)) (node (lf 14564368585) (lf 1130485978969063432) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 8781442902787499622436) (lf 3178773) (lf 3178773)) (lf 1080983766665396314)))) (node (node (node (node (lf 1204359) (lf 1117024658312331376) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 9150539923744552026166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610245001371) (lf 1130496974353940492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 936849888971980842) (lf 3309867) (lf 3309867))) (node (node (lf 663601) (lf 9150593952646429409308) (lf 663601) (lf 663601)) (node (lf 12953526455) (lf 1035951066443415610) (lf 12953526455) (lf 12953526455)) (node (lf 9445746397716005191840) (lf 1130525563669954602) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3449251)) (node (node (lf 14563844233) (lf 131948912148520) (lf 14563844233) (lf 14563844233)) (node (lf 179227241136194) (lf 1026938376207237206) (lf 179227241136194) (lf 179227241136194)) (node (lf 7315693645) (lf 6494019600652427411464) (lf 7315693645) (lf 7315693645)) (lf 954857688062918700)) (node (node (lf 15101075617) (lf 981879282807177260) (lf 15101075617) (lf 15101075617)) (node (lf 102762974726248130400632852) (lf 8855446079352376918102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 8781442895090918227990) (lf 974951) (lf 974951)) (lf 116561655423060))) (node (node (node (lf 10000343173) (lf 8043555121041219354652) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 9150593966940080570422) (lf 16040452267) (lf 16040452267)) (node (lf 6241755165) (lf 138001058545686) (lf 6241755165) (lf 6241755165)) (node (lf 3162439) (lf 1071971072872398928) (lf 3162439) (lf 3162439))) (node (node (lf 7748434236364146507923) (lf 100059450884136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1026930679088971840) (lf 4362575917) (lf 4362575917)) (node (lf 125909316706469) (lf 999910175803162698) (lf 125909316706469) (lf 125909316706469)) (lf 85771235426332)) (node (node (lf 1270064576834273307) (lf 1080983764853276712) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1486246157188948034) (lf 1117019164847833190) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1080995317645164718) (lf 6493929530858903093260) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064886882358)) (node (node (lf 8338730055520019054755) (lf 9150620983040286703660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376054807) (lf 8855473103149164445786) (lf 6376054807) (lf 6376054807)) (node (lf 2056411) (lf 7969759136447480545306) (lf 2056411) (lf 2056411)) (lf 9329000524))) (node (node (node (lf 1155211) (lf 1080949679992553500) (lf 1155211) (lf 1155211)) (node (lf 131954281685164) (lf 1026926274868150330) (lf 131954281685164) (lf 131954281685164)) (node (lf 123710025195679) (lf 1130525562596212762) (lf 123710025195679) (lf 123710025195679)) (lf 3359063)) (node (node (lf 1220741) (lf 117653516009512) (lf 1220741) (lf 1220741)) (node (lf 140750441873568) (lf 8265105220901695832128) (lf 140750441873568) (lf 140750441873568)) (node (lf 130857387704486) (lf 8190984947447971807240) (lf 130857387704486) (lf 130857387704486)) (lf 1116978478823964700)) (node (node (lf 85837127663781805736280076) (lf 1117024657037197352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14966989007) (lf 1080987063388209228) (lf 14966989007) (lf 14966989007)) (node (lf 141303419363505) (lf 7969759128750899150860) (lf 141303419363505) (lf 141303419363505)) (lf 13422878778)) (node (node (lf 127005875364007) (lf 900825490804703286) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709622509781) (lf 1117019159479009382) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249018049) (lf 936849888300892192) (lf 17249018049) (lf 17249018049)) (lf 1008923973604081750))) (node (node (node (lf 1302663) (lf 1035913683047907356) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 126450682921018) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517664) (lf 1130517866685792292) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359083)) (node (node (lf 118209782210711) (lf 13422395432) (lf 118209782210711) (lf 118209782210711)) (node (lf 11953940565910645915652) (lf 1116998268758081600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930564976683) (lf 7674539163777948139528) (lf 59930564976683) (lf 59930564976683)) (lf 119856096297000)) (node (node (lf 10671579287) (lf 1080958476085575724) (lf 10671579287) (lf 10671579287)) (node (lf 5839167571) (lf 9150566961834990714964) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7969759133148945661972) (lf 2023651) (lf 2023651)) (lf 105562445021248)) (node (node (lf 32438613270563) (lf 109963377459254) (lf 32438613270563) (lf 32438613270563)) (node (lf 16711950553) (lf 1130494775062216712) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927)) (lf 1035951068658057312)))) (node (node (node (node (lf 1335435) (lf 109961632088092) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 963870382929657910) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 972878686393663536) (lf 3457325) (lf 3457325))) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 1080989262411497530) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 1130517867491098672) (lf 1859683) (lf 1859683)) (lf 3375485)) (node (node (lf 14564139169) (lf 1026937269984591912) (lf 14564139169) (lf 14564139169)) (node (lf 119311039013001) (lf 1008926176720978010) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177901) (lf 8191120055436793167880) (lf 16175177901) (lf 16175177901)) (lf 1008900883859898412)) (node (node (lf 2885984291) (lf 94565114150956) (lf 2885984291) (lf 2885984291)) (node (lf 117112149942421) (lf 9150611998930776129622) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 1071957876451164182) (lf 16712130775) (lf 16712130775)) (lf 126457260073062))) (node (node (node (lf 11074117765) (lf 9150359765465805717532) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672361) (lf 1035927976967716918) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 7969930299621600002122) (lf 3293511) (lf 3293511))) (node (node (lf 1243008891726479364) (lf 954863182198259752) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 532539) (lf 954868679756578880) (lf 532539) (lf 532539)) (node (lf 125909249589412) (lf 1130525566220091472) (lf 125909249589412) (lf 125909249589412)) (lf 864776899690758172)) (node (node (lf 120407060603027) (lf 123152416636968) (lf 120407060603027) (lf 120407060603027)) (node (lf 119860593516682) (lf 981901273039798348) (lf 119860593516682) (lf 119860593516682)) (node (lf 1974385) (lf 6493947545257412608012) (lf 1974385) (lf 1974385)) (lf 963870385144250422)) (node (node (lf 125905692565667) (lf 864791188308705334) (lf 125905692565667) (lf 125905692565667)) (node (lf 999917878962176150) (lf 8486529217773582450784) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056429) (lf 999900282681540634) (lf 2056429) (lf 2056429)) (lf 963886877818667092))) (node (node (node (lf 1155085) (lf 9150449837458353291292) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 1116998268757737530) (lf 1466531) (lf 1466531)) (node (lf 1008928926708973774) (lf 1130496975696117792) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359067)) (node (node (lf 14295474325) (lf 126450682773544) (lf 14295474325) (lf 14295474325)) (node (lf 565315) (lf 8412697187890150195264) (lf 565315) (lf 565315)) (node (lf 7584145509) (lf 6272568599774962565128) (lf 7584145509) (lf 7584145509)) (lf 9060171816)) (node (node (lf 88521223397517) (lf 819749695282135084) (lf 88521223397517) (lf 88521223397517)) (node (lf 16040845519) (lf 1117018059967332428) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837136) (lf 936849886958714892) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 117657073008698)) (node (node (lf 1035927981531652230) (lf 8043645207327418089526) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 136904298930391) (lf 137998105485324) (lf 136904298930391) (lf 136904298930391)) (node (lf 1157561459784024256) (lf 8781587015776552484896) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 1080981567642140758))) (node (node (node (lf 1695903) (lf 8412670146501176623132) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 1080980466318344250) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025212065) (lf 101166210785318) (lf 123710025212065) (lf 123710025212065)) (lf 3506539)) (node (node (lf 12416376981) (lf 123158724870184) (lf 12416376981) (lf 12416376981)) (node (lf 125908377215173) (lf 126457259802700) (lf 125908377215173) (lf 125908377215173)) (node (lf 13355938164705535475786) (lf 6125057697579801018376) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 125353654517800)) (node (node (lf 1318945) (lf 8043645201829859950636) (lf 1318945) (lf 1318945)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 6493974572352735019030) (lf 2056403) (lf 2056403)) (lf 981890281211904064)) (node (node (lf 1342130966965346338) (lf 963870381587398710) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 52233044189259) (lf 1130514566271811592) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395)) (lf 1080987065200279648))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1080989264223535204) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1417261) (lf 100062672289846) (lf 1417261) (lf 1417261)) (node (lf 12765570287955625001034) (lf 1130484879725854732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3522845) (lf 1071957877524906022) (lf 3522845) (lf 3522845))) (node (node (lf 401421) (lf 8412697168098940895260) (lf 401421) (lf 401421)) (node (lf 1107986675685277846) (lf 1117010363385823290) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890961617) (lf 1130525563401519142) (lf 123709890961617) (lf 123709890961617)) (lf 3457393)) (node (node (lf 12416376969) (lf 136352864600104) (lf 12416376969) (lf 12416376969)) (node (lf 1026930679425286276) (lf 1008922878186094676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194667) (lf 8781388844198808289288) (lf 7584194667) (lf 7584194667)) (lf 136348502523944)) (node (node (lf 106113677910173) (lf 109962706124844) (lf 106113677910173) (lf 106113677910173)) (node (lf 14430134467) (lf 1117009263874359380) (lf 14430134467) (lf 14430134467)) (node (lf 1126035161941164210) (lf 8781370837496880168982) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1035933476472012864))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658653724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 8486484158687564480566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6241869901) (lf 1130488178797658132) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 8191291214212866113584) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 864785690750451752) (lf 12013707411) (lf 12013707411)) (node (lf 3959840811) (lf 131948912394298) (lf 3959840811) (lf 3959840811)) (node (lf 15369789603) (lf 138002669437008) (lf 15369789603) (lf 15369789603)) (lf 3506557)) (node (node (lf 972878684649324680) (lf 1026938369496236072) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 972891882211803272) (lf 1080987069293920352) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584211047) (lf 936849886690279432) (lf 7584211047) (lf 7584211047)) (lf 1116987274916986924)) (node (node (lf 11476967587) (lf 8043744281021662281772) (lf 11476967587) (lf 11476967587)) (node (lf 972894631594852500) (lf 8412724223781565628506) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929)) (lf 116557292929100))) (node (node (node (lf 1122439) (lf 9150404801462079504412) (lf 1122439) (lf 1122439)) (node (lf 132503030849709) (lf 9150666024534118629430) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (lf 3375437)) (node (node (lf 1220755) (lf 1035927976698888232) (lf 1220755) (lf 1220755)) (node (lf 4362575905) (lf 1116998268757835840) (lf 4362575905) (lf 4362575905)) (node (lf 7449927719) (lf 1130534363252768862) (lf 7449927719) (lf 7449927719)) (lf 963856091493089308)) (node (node (lf 1286173) (lf 1080989262411497512) (lf 1286173) (lf 1286173)) (node (lf 44535388872717) (lf 1117009263874179148) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7674566187574735667212) (lf 62129856716849) (lf 62129856716849)) (lf 1035927979182309430)) (node (node (lf 15369281669) (lf 981884780365168694) (lf 15369281669) (lf 15369281669)) (node (lf 1777753) (lf 9150666047623862812768) (lf 1777753) (lf 1777753)) (node (lf 140754267504860) (lf 828753601639006240) (lf 140754267504860) (lf 140754267504860)) (lf 1035944471588290644))) (node (node (node (lf 85771370446980) (lf 1035937875927810076) (lf 85771370446980) (lf 85771370446980)) (node (lf 12013838485) (lf 125357748158522) (lf 12013838485) (lf 12013838485)) (node (lf 1004422578034032798) (lf 936836691275677728) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3318163)) (node (node (lf 1252047979033059346) (lf 954868679756480552) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 8121016361) (lf 8191029983444245594120) (lf 8121016361) (lf 8121016361)) (lf 13422911528)) (node (node (lf 990879889489084564) (lf 9150404810258172526636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 132505178595529) (lf 136347495776332) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011597390000) (lf 828747003763834900) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 126453166161978)) (node (node (lf 26940786663433) (lf 8855301946572114755638) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709622493385) (lf 138000521404464) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 8781397866791225835556) (lf 3482023) (lf 3482023)) (lf 1035947770123173978)))) (node (node (node (node (lf 1335429) (lf 1117019160754192486) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 8412670160794827784246) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610379350227) (lf 1130491476795719692) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195179) (lf 828759099868315690) (lf 3195179) (lf 3195179))) (node (node (lf 663561) (lf 8412724189696705167388) (lf 663561) (lf 663561)) (node (lf 12953526455) (lf 119853881704506) (lf 12953526455) (lf 12953526455)) (node (lf 123709622460577) (lf 138001058709546) (lf 123709622460577) (lf 123709622460577)) (lf 3375481)) (node (node (lf 12416458901) (lf 125351037075496) (lf 12416458901) (lf 12416458901)) (node (lf 21878194242) (lf 1117009269243183188) (lf 21878194242) (lf 21878194242)) (node (lf 7584194661) (lf 7453232278088559411208) (lf 7584194661) (lf 7584194661)) (lf 864785695783780396)) (node (node (lf 12953329821) (lf 1117002670294368300) (lf 12953329821) (lf 12953329821)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 7674638250666331865110) (lf 991351) (lf 991351)) (lf 1116998269764829248))) (node (node (node (lf 4630618117) (lf 1116978477548240924) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 8412724203990356328502) (lf 11879702695) (lf 11879702695)) (node (lf 6510321693) (lf 1130491477466808342) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 936859785516154954) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 981879282806915112) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 954873085050912832) (lf 4362575931) (lf 4362575931)) (node (lf 7315693637) (lf 1130514570298343492) (lf 7315693637) (lf 7315693637)) (lf 3408255)) (node (node (lf 50031738724379) (lf 1008926169741606952) (lf 50031738724379) (lf 50031738724379)) (node (lf 58829979607107) (lf 1117018065336205412) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058031) (lf 8191264170624869285896) (lf 132507192058031) (lf 132507192058031)) (lf 864791193341919286)) (node (node (lf 12013854883) (lf 1026915280154820652) (lf 12013854883) (lf 12013854883)) (node (lf 6376071255) (lf 8855464095949909688410) (lf 6376071255) (lf 6376071255)) (node (lf 1153058410315055288) (lf 6494019610548032061466) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 123154631229516))) (node (node (node (lf 145138219294724) (lf 981870486714007580) (lf 145138219294724) (lf 145138219294724)) (node (lf 131953275027628) (lf 963875879145439290) (lf 131953275027628) (lf 131953275027628)) (node (lf 1576312652513886294) (lf 936833392740794394) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3391829)) (node (node (lf 14295408787) (lf 105557411708968) (lf 14295408787) (lf 14295408787)) (node (lf 141300197630113) (lf 8855392024062220468288) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941351) (lf 6272523563778688778248) (lf 135805726941351) (lf 135805726941351)) (lf 1035913685531148316)) (node (node (lf 18143888187405) (lf 1117019159478976552) (lf 18143888187405) (lf 18143888187405)) (node (lf 100344827939107644646129676) (lf 1117012562409111628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192107217) (lf 6494019602851450667020) (lf 132507192107217) (lf 132507192107217)) (lf 1116992772475125814)) (node (node (lf 1324114368224616482) (lf 100062672142390) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 66526963769429) (lf 1117018059967381604) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652382) (lf 7674638256163890004000) (lf 210014640652382) (lf 210014640652382)) (lf 1117009265149542484))) (node (node (node (lf 1302667) (lf 981870486714155036) (lf 1302667) (lf 1302667)) (node (lf 101167016476820) (lf 116553870311482) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332689952801) (lf 1130534359092019232) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 14429905047) (lf 1035933474257109032) (lf 14429905047) (lf 14429905047)) (node (lf 55531042086981) (lf 8855473088855513284672) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098281) (lf 6493947543058389352456) (lf 8121098281) (lf 8121098281)) (lf 116557561364520)) (node (node (lf 10805829787) (lf 981879282807029804) (lf 10805829787) (lf 10805829787)) (node (lf 131955422773448) (lf 9150548947436481200212) (lf 131955422773448) (lf 131955422773448)) (node (lf 679987) (lf 6272640663966070390804) (lf 679987) (lf 679987)) (lf 136348770959418)) (node (node (lf 2751766537) (lf 1008916279908368438) (lf 2751766537) (lf 2751766537)) (node (lf 16711885013) (lf 1130488177992351752) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 1071957877390688292) (lf 3195157) (lf 3195157)) (lf 1117012563684425818)))) (node (node (node (node (lf 1335431) (lf 774704900767809564) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 8043744286519220420662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9224371956933029675210) (lf 792710508083281932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326251) (lf 972878685991010346) (lf 3326251) (lf 3326251))) (node (node (lf 1204243) (lf 8855464061865049227292) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1080987063388209210) (lf 136902151184567) (lf 136902151184567)) (node (lf 9445746397716005126304) (lf 1130534359763107882) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506553)) (node (node (lf 14564139157) (lf 136347495530536) (lf 14564139157) (lf 14564139157)) (node (lf 119311039013061) (lf 1035945575461994582) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693613) (lf 828755799051681800) (lf 7315693613) (lf 7315693613)) (lf 954857688331354156)) (node (node (lf 1008911880453079196) (lf 1008900880974053420) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 102762974726246480931749908) (lf 9150593984532266614870) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 909828289865531414) (lf 974935) (lf 974935)) (lf 117661167050838))) (node (node (node (lf 11074084997) (lf 8412490002516081475612) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 1026920777712959542) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 1130514567211335702) (lf 15101305051) (lf 15101305051)) (node (lf 3211591) (lf 999917876880851032) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 864791188308672552) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 1035937878343729216) (lf 4362575901) (lf 4362575901)) (node (lf 130307497435301) (lf 1130525565817438282) (lf 130307497435301) (lf 130307497435301)) (lf 774704907143184412)) (node (node (lf 1270064576834265106) (lf 1117012562409111592) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 120410416439491) (lf 131954818023530) (lf 120410416439491) (lf 120410416439491)) (node (lf 131957436039342) (lf 828744804203675660) (lf 131957436039342) (lf 131957436039342)) (lf 954863185621057590)) (node (node (lf 1351717) (lf 1080958476085968940) (lf 1351717) (lf 1351717)) (node (lf 103367511432038939215151126) (lf 1080983764853407834) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 761917) (lf 7674638252865355120666) (lf 761917) (lf 761917)) (lf 131950724382796))) (node (node (node (lf 1269899) (lf 1116978477548388380) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1035933474257109050) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 1130534358689366042) (lf 123710025162959) (lf 123710025162959)) (lf 3490135)) (node (node (lf 14295408773) (lf 119852807700520) (lf 14295408773) (lf 14295408773)) (node (lf 140750441808032) (lf 8855401031261475225664) (lf 140750441808032) (lf 140750441808032)) (node (lf 135255434215590) (lf 7453151213295266594824) (lf 135255434215590) (lf 135255434215590)) (lf 94567060045864)) (node (node (lf 85837127663780156267462668) (lf 819749694074175532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16040730831) (lf 1117015860944044108) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 7453277316283856453644) (lf 132507191877809) (lf 132507191877809)) (lf 13422911546)) (node (node (lf 819750800901554310) (lf 864791189114060854) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311441764553) (lf 9150666050922397696102) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248952545) (lf 972878685319921696) (lf 17248952545) (lf 17248952545)) (lf 1035945571099918422))) (node (node (node (lf 1433735) (lf 1080949679992700956) (lf 1433735) (lf 1433735)) (node (lf 3691307031) (lf 7114162234) (lf 3691307031) (lf 3691307031)) (node (lf 12986944728738600452128) (lf 1130525563267301412) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391851)) (node (node (lf 7896026205551422750854) (lf 116561655005224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111478853827) (lf 9150666030031676768320) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801099) (lf 8191047997842755108872) (lf 61030076801099) (lf 61030076801099)) (lf 123154362794024)) (node (node (lf 14966579355) (lf 1116987273641410604) (lf 14966579355) (lf 14966579355)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7674638249566820237332) (lf 2023635) (lf 2023635)) (lf 954868683447631936)) (node (node (lf 58827831877675) (lf 1080973873946427446) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711885001) (lf 1130496974085505032) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 7969786164642314584102) (lf 3277079) (lf 3277079)) (lf 1035951068926492768)))) (node (node (node (node (lf 1597579) (lf 85767007567900) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 8855401025763917086774) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956382669815962) (lf 936825696159399948) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522861) (lf 1071957878195994672) (lf 3522861) (lf 3522861))) (node (node (lf 3422773267) (lf 1116978477548781596) (lf 3422773267) (lf 3422773267)) (node (lf 2039993) (lf 1117018059967332410) (lf 2039993) (lf 2039993)) (node (lf 7181475939) (lf 1130522265537675312) (lf 7181475939) (lf 7181475939)) (lf 3391869)) (node (node (lf 14564139145) (lf 1035944469373550632) (lf 14564139145) (lf 14564139145)) (node (lf 118761216090308) (lf 1035947774485250138) (lf 118761216090308) (lf 118761216090308)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909)) (lf 1026915282369413164)) (node (node (lf 2886000675) (lf 1080958476085723180) (lf 2886000675) (lf 2886000675)) (node (lf 121510599237829) (lf 8855473100950141190230) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130743) (lf 8781587010278994346006) (lf 16712130743) (lf 16712130743)) (lf 126457260105830))) (node (node (node (lf 13221601413) (lf 900819991501651996) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 8855473083357955145782) (lf 4362477613) (lf 4362477613)) (node (lf 15101304989) (lf 1130491477735243802) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 8781650089261079969866) (lf 3342663) (lf 3342663))) (node (node (lf 10182981046450943836164) (lf 963870381587218472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532535) (lf 981890277923455040) (lf 532535) (lf 532535)) (node (lf 1062975421309026468) (lf 1071971068376105040) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 109961632866332)) (node (node (lf 711654513434574986) (lf 1080987063388209192) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 119860392116362) (lf 1008922871206674508) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584211053) (lf 828747003226963980) (lf 7584211053) (lf 7584211053)) (lf 981884783653765174)) (node (node (lf 15369281699) (lf 109963377066038) (lf 15369281699) (lf 15369281699)) (node (lf 9076798002144061571222) (lf 8855464099248444571744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056413) (lf 1071957876719599642) (lf 2056413) (lf 2056413)) (lf 981901276328181844))) (node (node (node (lf 3020136461) (lf 109961632383004) (lf 3020136461) (lf 3020136461)) (node (lf 1466515) (lf 116561655005242) (lf 1466515) (lf 1466515)) (node (lf 8265145767599913156766) (lf 1130500274231050272) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391835)) (node (node (lf 14295408773) (lf 131948912001064) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 8121016421) (lf 828744803935240200) (lf 8121016421) (lf 8121016421)) (lf 9328607272)) (node (node (lf 121506840682651) (lf 8043600165833586163756) (lf 121506840682651) (lf 121506840682651)) (node (lf 1071978771065200842) (lf 126450951569484) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153054011731837104) (lf 972878683977744396) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 119855827861562)) (node (node (lf 8486322024707295297670) (lf 8265006136212335362102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101272279) (lf 137999045009434) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 8191327234213792120864) (lf 3162371) (lf 3162371)) (lf 1117010364392734806))) (node (node (node (lf 1695919) (lf 8855392004271011168284) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 1117009263874179130) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025179345) (lf 138001058676774) (lf 123710025179345) (lf 123710025179345)) (lf 3539307)) (node (node (lf 14563860629) (lf 125357748158504) (lf 14563860629) (lf 14563860629)) (node (lf 117111478853765) (lf 13422641228) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355938164705535475754) (lf 6493992579054663139336) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 126453166161960)) (node (node (lf 4362346525) (lf 8412580083304722071596) (lf 4362346525) (lf 4362346525)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 828750302432985110) (lf 2056371) (lf 2056371)) (lf 1008911878707740736)) (node (node (lf 783720904639398026) (lf 981884780365316150) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51133398212635) (lf 1130517864806744072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163)) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p25102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32041a083c5004a0ed41028c7905563d4e15f89c49e970afc7a94efb8116316c0b98c8700f603842bf8573051a178c621807d00de16d477d8c890a6e3d2c63c8205040200941a08c8108063d74125808d18f53d762da8f5b93ba0b045284f4b8116316c0b98c8701c2178c62185b50ae615f41558f4b14a211341e28a4e9e97022c62d808d18f60b3463f4efb8116316c0b985cd190d0b0e15582c29dbf081c79b45e38bc63bec79e816f1e9605bc026808b1cba020c76f8c5e9eb30a441434edf825a3c9c0b7807d00f6022c0478c69181e3b7476f8c649eaf13e465b4f4b8116317276fc4f91e2231ba75ec07b00ea3af22f1c16f1d7e3d240b7804d0bc6022c72e8c5e9d8301ec0378ec1039a3b7c62e45e383d63d2c0b7807b0116020c60781611e8630a462e80990bc63b027aac4d70a753d4e2da8f51857a271a7a7c5cd192d3d3662e820318b13d2e13b816f1d7e3d260458c2e9dab09dc6194601813a0aac13b81311e723b543004f4793ca296230ac6670c293d16118853a8c7f18fc62b4203834e080a31fc2ab192d189e313863e9e87015410e82009e8308c42ae4efb8116020c62d8efb18253cfe1558c8a9e7b0164783420380b2086c1014f3b8116020c62f8c591e3e303a79cc09d01c53cde15581f89e6b108c1bc844708113cce0258f0e9e6305bc75c801500423afc02b857f0ae60a3411781d90102094c797c52d0af615cc2684f2d845e0932795c2b504760b2a794c29104d93c9e0a08f2105223afc2bf8573050d3c962df85b50b761174233836509352e4e2df85730b7615f45c94f2384420932790c1410522312a78fc05504423baa78ec1b704e13c1e0d682330409179630a80070cce1792518c22f03ad28a62dc86910d421a7a0a0c14105823c1a50ec5730afa28461e28105077505064f28eff0b6a28a43a48a1d1422063c0c48195028228c42248c551cca3c6e0478c50942328444f28eff17de05bc7678beb17f60b340438bf8942328442bf811904d93c66006803302da050a50ec9e51dfe16ec77e4a119e0e16d478c80571d7e02940a18eb902b605dc4f28eff0b760b542b9857d01a60a8408b83bf058216d45148a11148a287422683cb19853c664f28eff0536312a78bc5bb021a044c16a4f1581fa3c4e07c82d49e23155c29b4f078ed2279477f829b0b6a16ec6258f0705a917a62f486529e1f08bc75e4f0d9d2211d25c9c46d076211141df849517253c2e14d826a9e131abc32fc6a10cbd3c1e0b7818f02811a4e34a86928caf195c33786b08c9f1a843274f0581a209b2781c3df09293bf614d82d493cb0b144f28efc9e03151c5534eff94b2279616082bd13c93bf615f89ce9df705bc7674ebf82ea3afa0b0c0570b6a02940b081429df3311427c8c4c88c311845f74ef78b6a16ec2de8e6506ba3bd62b3853698e30d5c0404c2786ba118a603cc71184e301c0a48c0a984f053c0a58c2698e330a461f814d181d30466388c1118293bce046808717d531c6108820b18e13bc60488c5b011a04645fa4eef8b6a3bb602d833c9cbb02440468bf098230824608468b899632022b8c5710b72397434546ab8b7239743554eeb807a0192774c69b0c1d3b9e02a803300c93b962928aa09dc703ec0b34ee18b7e00cc01a816a936714944d94edd86a63b7276fc19904093b7602a85b506793b6e17083b506293b667678c5e9d7f015c75f4ed780b60d4c0404ed58d1a17d2769c095011a2ffa2f8c6990be1180e34186029da326dc29389b08bc7182c2f185f701c53b3e0ae8ec69d9b04341364ecb8d3617fa764c22b034e081231ac6990c693b1e2da8ec580ae05022f7c69b0bdd3afe2da8ebe9d87015c75f4ec1833e073275fc0ab02893af60d281d68d0f0a4c2d645e78bce1a1a75dc0391ccd3ae62da8eb780ae051275ac1af0362161a2f4c5e90d2d3ace07782889d6304bc0a94eaf82fa0b62756c25b04d93a7e2dc84771d3e1a7a755c59f052616ba754c59f0baa0a5c2d74ea78ba216aa752c0ef07813a8e0d580268cd711d42c683750cd619441ca4ea1853e09b274fc6a10cd13a761be83d90882034c1d24e9b8536036413645a98b1216a274cc59d07ca175474bc29d0b5d194634a86508cbb1ab432e46558d5a195274ac24901013a4e2398e918d261a543354e8f897217141d14e8d801a008c1824b4192122d1c2768b409d17174c2d94e8981ca3a1e31d8e858d0617da741c07300f2009a740c5b90ce21a5435141ab835206ac2c34e7f8b3a117273ec55d0ace08c473dc35d010139e6054838e9cef17542d94e758b3616c2739c2e505ce099c2c34e7187f639942304e6f87e216ca736c07b032d39ae02380529cd3031c0dd8026878708c429c43bd878615dc1de4483890611ec2e3446197fa100c601433980b60b8c19c445d88c201f422e4e67808e0c640294e6582e61214731c35508c50ce61a983389cc3071c0df80269cbf109c196850b080e16e432e8e5d8d5a1a7272dc50b065a140272cc2131caf16e430e86890d493956213832d0819394e21184089ca30d940404e4f8d1e393635686aa9c97174c14c83f50b5d2e562c0857709ae134411b81d696db2db45bd83cb17292db61e683cf16d939262c485930b51391e15b82b91305216e42d82b5107539161c08383004d0d2e288842d0695390e12085130425) (q (ReplayFast.packedGroup 6 0x1d7c040823718f607ac46b4fa39d9618da7d0c08f010602340e8802b0b6a32746108ef504620aac02a875f01020d747cd808f011631a40e885bf0b6a16ec5318a1d15020fcc2484f5d859229427a5cf4b1eb93dc664582351ee13dd602d8f749f3f0aac13b89c69e373c6c65141a38b7616f40d14bb78b6a2edc2948bb49ddf3bbc6594f9d8b6a0aac3b080809f370d741ab8cbc9ebf0b847af4a818b6a2a242258a809f3308c47884f9384960802050c5cd1f26325204fccbd0b9a3302002c33109ea13ec2e584350142027c0024f978c6e3e5634d86409f2701641168080982731e47a18c129f2313246444f8d8b6a3e2e02d83409dcb2534294895097c72a8c2938aa695473b945514a77868629dc2948a74867b13e44e741d183a2022c041808f1f1a01540468f891f0e0aac01585b517c63e3c19e8f8a9f1f012c117808097c707441ac8be29f1b16d46108e65181d3e2e2da857b0ae631dc26d83331cca31946378c5b09f23dca199ccb3198213e41994f898b6a317c7328c9c9f0f16d477a8e6518ba3d0c6074ef598423d0c6494eeb992e3d0c6124be3811e020c04681d106aa3e0c6598c9d18420b847a18c9303421a6c31b8bdd898a0c420d0c5ff0c1e19040d043338af615cc7bb8c82834708dc77a41a1855610141ff800309f20ccc0fe876903f61464000819d0346068410385c90262051c15c80630ae22f747758be28cef19dc3508f858d5e173a7c1c35506ba33027c0c05b06b20cf27bfc35508cd3d56170830e9e3f0d7463bc57b0ae608c47aa41d198ee0744041808f1e3d07460e88c77198e15ec2b98cb7011a020c6508c231e86325427c82ab09a23df62628aa09ef7321c6638f798af615cc7bbc4db1ee7132c5504f43845a3d0a63bc1d11ee6020c04785cd18ed3dd61a9833c9dbb016c2da83531dba0d02256c4ad03913dce0e884031ed3173465c46dd820632920e8c1d10dba08c47b446dd8dba0d5c0e885370aae3da60468ca08dbb07440478cbc8bc70b8418841d183a201fc03884030b6a0cf42f145f9811a020c60c45e38462023464d41d18806178c01581d106c20d5c7b885f91dde00ac1ab85370aae3dc464d81f11ed21b740404f69993616f47b445f9810617e27b8c0590bcb081400b85e49ed3015460e822704161c327a4cc1d044e3c1e1058ede8bcb016404045e38bc63c1c03b85e49e0f0aac2f28c95002e004c1024edd803202022f2c02b0556325402c8235011e31c465e45e38556100c2da85e303a3100c2da81d1011e32ca2f1c3570bc63bb464845e386ae15ec2b980591e0e08d47aa41d180b60d6c19e402b80f601f42f1808d0106023c0158c471816314476e8f111ed1066679e8efa805707440b98171011e020c0cc8f3d0b6a15cc2be83c50bca00ac77d82ab151e2a047b584f91e9218927b5ccc7076a30f2015c5e503a205cc0478083011a3d243128403005632827a4cc770b9a3c7e6118edd197931de6128edd198118967b78cb88057066479e8083011e07440b985f9055605c4312809d0bca01ec1708403198e308c27c802b18ee3c7c0c38f228c4b3db46048edd187117e664a8c151926100c76e8c908bcb15f40e881730ae605c41e2808f011a066479e807d00f616d429b85f90bca18947a485571e7e3cec6504f498b6a32f41558f3b876a2a02312c08d00fa01ec29b81d102e6020c31282c38aae30646508edd058518960e8807d02e6023c03785b5197a100c7a445e59916155c64941d18116020c607808f18d23b7463281991e7a31743128c6f09f216d40e882ab151e0cac53b41d18116020c607808f18d23b7463281991e7a31743128c6f09f2023462f85e300ea16fc2bf857303a20aac6368179185e02740158f3b18b23dac0b3402b805606742f281fc8c4b022c03e807b0c4a14da7abc5cd1ead3dbe2e68cb69edb30ec2018c369df73bec64b4f6b9e1e09a41434f6983323cf42f18f679e4e3be462b4f5f89f20cd27a6c06f00cd3d2619e8cb2865f02740724005857215c2001c2ab0006001409b832f03f93c6e2e68ca09df7173464a4edf85920aac4b44ec180f6182a312c08d011e317c2ab8c68833301f403d81990c1714ec2bd857309ad0b0e2018c9a83a316d41614199833205c40e885e300f616d4045808d0106023c61f8c6d18de317c6078c691e863b7462e82c398ca0aac27c8403151d06660cc807d00f60b0c61e85370bf302340478c330aae30e2161c19903a2173461d41cd857e07320e8c19902f205cc7a4419980f615fc2b980e101163bec7a68277051a07ac78d808d010606640b9860b1d82303c3048f430d1a317431282c2833309dc07085e302f63b7c04e827700fa01ec0378f5f055617e40e881cd0986066429d82051e9d17e62da860d0cce17e4073844b089a3d740c68a229dbf178c0bd8cab19420b3476f89bc8c173c6c2dd817305ae182a78dc5e31ec2173462b8f1b1ecb02346234f1b80fa01ec29b85e30aae3c6a7afc5b51ebe271a7a6cefb01c215fc2b98277051a07ac3094edf80f60aac64a8f430106308a309c2bd1169182e13b807b02e63ce42fb86830c16184c76081e703c6317c7a6824d033e3b7a7b1c68d0bea3ce27b0cc5502e630fa7afc4490316272277dc08b01c2178c03e807b00de16d42bf85730afa310c62d8173051a321c77d8f4b0806) (ReplayFast.packedGroup 6 0x289a154c57d0ae60f142da82a9144e285c2638f6a8553100c20283ff198e2fa42638a3d139a13dc27882a585520a942e485708337066c36e863c83fb15cc27d857b09b6000c02c822d040a008400b8f4303e616fc2bf81fd0dba066c0838081050a03dc07d81090202115c0b58c07195a22446098c851906316c238887106863292448cc61194e32a4265847111211b761aa808083fb13ec0018059045a08140fe863d805630142f2c5cd180513ee0018059045a08147a1802b0afe15cc2be81990bca0d7427d8c55189a2fbc6218c51181607f41a1828d185a0f1413b83b513f9179602c822d0bc913ee0cc800300b208b41028f431e3e066c0fe84fb0bff32cc0448c1c89f73c7c2b9857f051a3d0c0cc8059045a08042bd84fb08063d2c12584d70a6513ee65e808918450a9e53882c113fd07f601080170afe15cc2be8107050a18f407b419b80562ffc0448bea800b100c7b68277190d000e2b980050af6136c1538f670afe000c14682ab0336320461b8cb90d1609dc4e6419b854e00147b3857f0ae6000c14681fd03360d5427d419b8b6a15cc2be819a89f70aac2da84fb0bfe13d627a89c68bff15cc2bd84db0b96322427c89e518fe0b3452c45cb84ee30f40e88f7289f70aac2da85cb151e271c27c84fb1911172e15584f509f6320c0498c5a89f709dc61e81d11ef113d64e7832d13810a9e0028f670afe15cc001828d192231e461882770547325c5f285b50af615cc26d8a63139a289c51e809f85520a9420283ff0b9213dc2788570800b15fc2b98003051a00146268c45188630b413b8f2109f613d45ef85b50ae615f478f83c518aa0ed44e28a170b960a8c153809e800b000c002857f0ae60a3478f85f90afa15cc78f83c518ee066415585ff143a3db436e8c81196e09dc1da89c4943b3d2c0ca86668dbb15f42b983c51eda100c6438277138a0ecc08d8cc28bff15f42b983c50b7e16ec24b86670bfe1d7a333c5b5138e2a046438277187517fe2018a1c8bf315fc2b9828d005616d45fa8bed08c23e7a002c57f0ae60a346488c79186209dc61885b50ae615f478f83c5192a0ed42018a16800717e40018f67000a17fa199ccc70b7e16ec19945ff8ae615ec26d80490b6a0aac2ff8c811972132c2e68aa30ece32dc74a846714ae0afc07789cc8bff0aac2b9857b09b617fc320c4f91ef917fe2b9857b09b616d464484c9151a2a841968a748667125c2ff8cc0800b000c2fc800502020cca1a0c4f917c50cce2fc8003000a0ccc0838ca48667000c2fc834106aa0aac19982ab0ae615ec26d864109f22a8404984cb18b519060498c6e8bff16d415585cd151211bc63743418c4a07f60fe8cc7055613e47bd41fd8ae615ec26d84030b6a0aac2e68f9115190016015857b0ae62fd45fe8c05055613e47bb400398ee199c015800302022fba001c35d0cce00ac36e80030202300a001c6670bf2000c34d863708060d740cc85bf0b6a16ec15582e1000a2a240828490800b112c187400386ba0404320860f0bfe100c0158bf517b6067c155800303fa0d0409b80050269199e0cc866718a2024c61f466798ee06642fc835d0ebe199c50ecc6d01263e6a3afccb301263192333c2ab0c1a16ec2df84970ae615f42018a810c7b04241dd460d80562fc40498bfe8bf300ac5fb810100562fdc2df8c5d010a305402a80331dc6019a200cc93012631721fecca506cb100c655434183f200040cf81371902100c643431586ba068a0e8cbb71879073e64d8c8b09f2328a050c36b0acd027e20083fd0ae100ae050809f0056022c0468ed90bf1066e23381cf08c5028604f80a11ec9027e0e8802b0b6a027c0cd8f3d045e0d947768c248337027c2da8eed013e16d4015834108ce0eb423181d10ae615f40cd8ebf039f0f7c1e0419b8142315c6218c4d184a132c1708203062a310431e819b03c6199c30681ce8683074404f80a1005616d450e805b0682008c75c875e943b074404f80a11e4e00ac50e8365045a3bec7ab802b0116020c58f43658b6a0d92612c0a11ecd027e047809f00fe01cc0508f27005616d41aa8f8306b23144659814509f200841028c92813f0744047807f0056309476e809e984b02840e8807f00e63c9c01585b5184a051401082050116020c77d8b1f09f231947678c1c984b02847938c571df23d0c0418c0a976f13e46184bb384ee038a58fcc6f1d9e3092531cc97099631e250ec0a10ebf315c2e68c5483a306640e8436580ae051400a808083a30284015808b0106023c6348c211d9e31420ccc3571f310286047808d01161d7c0cc802b03a20234041808f0ebe3bbc58f822f1dba02842da82ab151e1d847c783551eae00ac0e8808d0106023c3af8eef163e16d43b08f8f06aa022c6378cc706aa07442da8a63143a0d945404b1f8b6a074405082ab0ebe15ec2b984db151a235c3af85b503a22a3c2948c89011631bc2bf8573039632b44e387e782060a32050c08d011e1d7c04580a103333e2478d40a18106023c3af808b1f0e06640418c130116023c7c3875f1dd600ac0e88b1f0b6a15ec2b984cb09b61f9c0504b1f83a20234041808f0ebe3bbc2bd857309b6132c2da8bb3163e14941b38bb69ddf16d464e8cc11dea0aac2e68a8f197a13e465983591ddd1d7e04681d1005616d47d083571f323dc42fc80550556))) (q (q (ReplayFast.packedGroup 6 0x31942df85b50ae616ec2be8199092e32cc2378a89089a2a0c1dd8109078907ee001822f1e7a0aa426d824d04a6081c2fc86090bfe331c64a84f905560a940fd827504f618447b18c3a8bff1824117804b0ae615f42018f4b04f605ec2ff8f9d05560da41e28a808c1332ac2e68cac8bff3cf47a745f98b7616f42ae44db845e012c2bd85730b76136c16a45cb845e012c2bd857309b70a5426881dc8553000c79e81990552136c27dcca70126318226dc5bb0b7e125c79e85730afa13ec65e84db192513ee79e85730afa024c62e8c6d09b70aac2018a81023e0eea154c02b17ee0aac15440058232312a001c003000a1016625802b02322fba001c00500060ffe6238091187d07f60fe8ee68337011c0cd424388c6078622e81790781066e01b8052800b000c2da819b000a39940f0824310890b1e52d82c113cd090e001819b0b6a0014732824283c3078464c42a3857a0a8a152c2ab09b5090e0f081191da508fe0158bf717fe0aac27c8f00800b066c002802b06c90016002819b000600ac11f85f9180508fe2bf85730806172c3f38f4a840300ac2f240058b76000c169819b000a046431e41e1805604645fc419b8006182c11f807b00de16ec00182d7000a15fc2b984fb088a05e4146819b0402090c10f82c718b62f8462f8c6f185e316413b81e10c260a92163c0910afe15cc1468f4b080a31ec5f38ca31daa0a9416389e51cbe0af44e042a59e960ffc20282a51dfd066e2bf8573051a16ec16b85ff0122316c62e8c6f185e09dc0cd45ff839e3cfc7a344fb8b76000c16b802b09f625cc5fc44f78b6a294452c840309f2331a11fc0030c16000c2da823f09f6024463084f708c6119c0158bf107be15cc2be8107078113de1aa809518d10a9627b84f1054a26f227dc003000a224431e423f8b760b5c01585b517f208fc65084fb08c6119c1ef85730afa0f040158bf9020e326227dc35509f63272121c0590b7a3b24100423f8afe15cc4b640058056090c002823f06cb17fc5fe4005800a08d4304423f8006001402c8235040a090c00b808106ae0d7411f8ed302320d942e5460b9936024463242438006001411a82430c1301f4305424380b208d4102801701020d5c2b84005800a01f47604005800600ac0028bfd048617fe08c8ca484873244155802b17fa011c64d85bf0b6a16ec16b8c65059205fc01981cd06ba118c23383df0936014c2bd857306d6199a0e6c5b514a216fc2dd8cb7089a11245278f0314a505fe6488c9b0b7a3d22002c003000a05fc0e682430bfe16d473284030bf3046465545c98b76046416942438b6a3994001802b0bf2118408185ca847f00ac5fc8625194107362da8e65192a100c2e5802b02322fda0bfc00302fe31ec0488c5a82ff16ec00182d7000a0d5c2da85c908ce281c155819f02fe273c4ff823f048607e4308868d0c120732300c2c914b227f4528417f800600142e485bb05ae0d5c2da8467140e0aac0158bf918be273c4ff817f193218040838c32942f08940344a079916024462e49ff94b227f61968a4a939f15fc2b98f4b01de0a322e4c5bb00060b5c2e489731123224420189c5812231b2448c5bb05ae15fc2b9889092e715fc2b98ca112db100c448c5cb1e96041c14646418b7e16f411381690c820aac448896d080631b47838c2292db16d4528896f0592082c60748918b6a317c60c8ca10296100c42746418b6a322c60a8c5d192a052c164840310b1172601585b517ee2fe45f8846105563d72002c003000a17243208119108b0254653466789ae14c2320c119193118fe105897312de0cb44b64625880617fe08c85cb8afe15cc2dd828505a63d2a2e4c0030ae313ec64e809118d113ee04a809318bd13d62dd85bf092e16d46458c5d192a324c164840308de2b6a002c02b17fe02545fc40038006001427a8f6718ae3d0c60580850b9a3d8227ac19918a200ac5f780890126302c61f818500663d3226dc4f91e8d11c62ae82528667100c2e68332867b184c45b42a98b7616fc24b802b0b6a11846018bff17e211bc54442a38b6a13d20fec11302cd00162b9800300fa31dc2bd84db00f601bc2bf833d000601f463b85730af6136c2df857f08e20a340028173055207f40f98f4302d20a8c27d8c5b010a304a27dc277185e021460442a3898a16d44e68a27025e21120fec5730af6136c0fe82a318f20aac32042a98ae615ec26d85bf0b6a322461e827709922734513863f025e3d0c0b48844800b15fc2b98471051a000c03e8c7702f60aa400281891e9511c62b9800300fa31dc2bf85bb02e205e431e8107050a0b541b28f4a867b320465c868b067a0a3461b8277139a28f415582bd0a4a32444f18f93147d0cf60bc8f6e854709dc2e582ab186107f6151819b85560cf2001c00309f6315c6218c4d0afe15ec2b984db099607f41468c2d04ee15c2001c4fb000601641168205002e3d0c2bf857303fa0a340cd86dd0bfe3d0c2b9857b09b607cc23885c90c4a304c0448c828c4b09dc61c8c09058229da2e4c1f30ae2132c60985c9190515c62da8571144d17261a18529140d15c651e832d140911c666080891dd5066e27d8625000601641168205002e3d0c27d819b0ae602041af857d03fa0f142bf828d001e0aa400280531ca20b0433342a98ae615ec26d85b5055232246438403098a) (ReplayFast.packedGroup 6 0x5140108a31050e0b34798400580ca3cf402580031d7e04b42bf85730b7616f40bd82d5050e3cb40a08f0f146208a4002800f02c2014c092831d09f505ee032822f009615ec2b9829103ba05ec0cc84d082f7000c032804b052228c40968141000a003c08f8113004a3c3c2df857d074a012c029857b0b7a0c7c25d830a800b019479e802b17fa2fdc00284f91809056e011830a80cb000c0328ebf0afe15cc146816f1d8e056c09681411d7e15fc0bd826c830f06847a5417f80562fea0bdc2cd02323d2c0158bf517fa2fb413b81a0821304247a5409f991e13e4656406580063afc2bf8573051a0194096814100ae16fc2da809f1e8608b40bd409f80063afc2bf8573051a027c2dd818705aa05fa0d1c035034505fe09681411d7e05fc652418780ca15fc08981cd030e09c20d1c0570b7e16d478c418780ca047c089812d02823afc2da857b0ae615f401b8e6b09a60f0414d81a306d611740bf8c81197230dc3458cb704ee0ed450d417f9e960744196818702fd073603281130afe09c42dd8065022616f414d855d034716fc129825500f608840b68ec6830f09dc63c84f9191105ee1028021028605b478b81131e963294084c32d186a061c0bf409f8332000c75f857f0ae60a3409681410b76027c0bd82d51e9604240c3875f03430cb40bf418784ee31fa0bfc2a313ad05ee032857f022609c2084cc39012630ba04fc231033216ec08482d5013d04260cc82310536027e79182a880cb04b40a0805700562ff40028c0509f22fdc116820500423ae40bb85e4800b0664306400380ca000c20283fe800701940018f3d1ece00ac5f7819918a2024c0028c3e80cb04240bd809f000615fc2b9806502fe04640808287030e068c6564187846e15fc2b982871e963bdc1fe417f813e01940bd85c880cb0424155817b013e000c79e802b0b6a16f45fc817f00ca061c46b8a51047625bc5fd8225034a06820c3c02b08c239c418a4065800616ec16981a1001e01920bfc02b17f22ff42da85bb0b7a30141008e650ac608fa032cf3d02fe01540158bf9009616d42de8237034206945f98225041201944b781871cf611820d0c02b046e012c2da85730afa075c13d8ef717da118460183c51e7505fe0158bf917fa16d42de82270c7e2faa0bdc09f000615fc2b9817b021205fc0808119050e32b40d081a3854a32920d0c003013e05ec79e817f034216f40d18229006601540c78066834708bc12781a3049905fe01585b5180a0804732822f0b7616f40bf8470834304640d041a3859a08bc025857f0ae6040414381891462077400e8f2f1f1d05ee04f802b06ca000c04f810902f6073401981190345073608c822f1e7a012c2bf85730b7a0684114824f0346003c0058a3103b20a1c79781710101068e2bd85bd034212ec0cc804b0b7e15fc2b9857d0202014c143811b021a28c41d2831f004a0c2a0d0c04b0afe15cc7878101050d05ee155817b05c200ac155822f0b6a15ec2de817f049a3c8c1038bf30976067479b86110d1a18e418884c30a760d7423088d709c22a2a0bfc02b059a2fea0bdc02b03322ffc2da8beb06861d64538846102e60d747c741098006027c0158f3d17ee0464647409f8b76042416b80031e7a00ac2de809f17fa326c6328c9102fe0b241558a59039a05ec65c85250abe296a0bdc033009608dc1ae81a303f614da04fc003021216ec16b81a102f6027c0f082ab03fa0b0c02a81a1055607f479e857b0ae616f42be8e6705d6134425c8a17009615fc2be81a50486076c0138e69066703a405a42c39e7a19041aa8f3d0b7a089c155804b0af615cc73381fb09a212e412183410b7a089c6518c6f18223b7a121c1a50391078679e8a06813f000c08485bb05ae068479e817b013e0aac0fe8f3d0b760b5c04f81e1009616fc2da85730afa014c121849b08ba0f0408380ef054a32b2121c5b507e60f8c22e409f8b7616f42b185b51916325c5f28c5d19260b242a38af315c2027c52d41e189ea0ccc1558ca118da0b2427b417b800604242dd82d703423cf4025823703c20d5c29b817b140e0aac0fd81fd8b6a00d40198ee1180e213c429832d109907ee2da85730afa014c18e836b048505ee11b83570a6e16ec16b8f3d0096190402e8055010205ec0768f4b0806271416141e1821215c20d0cf3d005616d45fb8bf917e20aac300410983f6000c1178f3d009600ac2bd85730b7a06845fe8c9119720aac08484d103b2131400781a51cce31cc25d8caf09622a6a084c109034200ac5fe800303f607f20d0c1fb0212000c117804b0b6a15ec2b9857d034207f420084d103b2003c00e80530dba0c741b581e0880308bc2dd82530b960b520fec5bb0b7a157411785bf0b6a15cc2dd857d04a60b54083811f09360f0422e41a19e7a00ac2da8c0517ee13e41558a8f03421a6c31b868105c207f429e84c50a5507f65538527062107ee0cc875f000608bc084835d0a76130c0cc81fd049a081c0fd840118d202241708c0f06223c8c31b8c590d3606743078f368803081c0cc822f0a76130c049808508020b840ce8f370c2e189c188440198ea088461041fd8332000c117810906ba14dc30685bb05aa092c0fe82a9855231a40448c0e8553024c0428c2083fb16fc0fe41fb9e7a1002084c0031e7a07ec65b8c9105563da40158bfd196e)) (q (ReplayFast.packedGroup 6 0x2f8e02a8057020603f40b24be1803601bc58f80f715e6015402b8be3031e03e4081816b0b862f843a782bb0f212f8e02a805717bf03440b24af395e61aec068801b00de2bcc35d8b1f01ee3a743ad805500ae059408181910ec6015402b816b0b8610ec3ac876117be09b25f0c59d0b5d2f7e02d85790b5e1dbc3b483cf065a38c258fc05500ae03fc082816495e72c7c5518bdb15e6041416a425784ae09b2579cb1f15462bcc5edc07300e201bc02d80570b76170c2ec85db0ed6027c29b876304021d843b484490a4a38ea5dbc071049d19b633682c28d4f1a9c1c94af380de006c07b8b1f15462e4c3b7805500ae1b7c16a819501f21d8c5798a8e972716741f285d50b5d2c7e395829b057e1d4a579c3cf0eae1d6c34c82fd09da1d92553c4490ec12a8e3a98aa1857e1caa547cd7b1b7605346af4a89846606b40ec42a59506069415285a304b609b407c8286950708bc53b4a81807e01a253bc1a503b10cd67cb8334890312042324a7582e60202538c4e91665298e27184df165912ce24f84b294b3392415a8a28947b3c242044131813a04c2518c461067d02fe01880be841b10ec0b541f9808a009a0cec19d041a07e250ec4a91437168c2c34a17845e093a503c41f0d62198420b852509fa15a42e749ff87aa0f6c18245b7889618e42db466b832a0b522dbc5b7079219aa4fec37507920e524f3c3f51d15279623086b0939f175414e85b2938b17442d649bd870a08224b9c0a5027d25b62bc8ea091230e8c2c084b890b70dfc1d148538b6a171a426c5d10b8d211628d85668fcf191c1a7475f807e1ab617183048d53160c25f46a7883a0cfa352c59d1d2d1a8e21c837f07491a860e182708d3f0a6c13945018a1a0c541ff85008d3b03bc2d283c48d371694143469986fa0e9a34ac2fd07551a362eb836b0935140e18884170a051a2e2c084bb0972011417283048d130df41d2468384b609ba30cc3ff0c311a062d280ef050d19ee2eb85c68ceb0a3c339c5db03260b52323c3ff0c8d19c674885a88cdf0bf4747466d8ca20e52333c58f0b51198e2ec85c68cb71a4c1ca856b0b51194e25384a5004d192e1ff83148c93091c040440d884a1032320c0dd04e118fe12585668c7b0fac753463982fa0b52319c6930b5110361bb840c8c5f00fc033462d887e05b2312c2310aae0d5c29a462382ea02ac09f449987e6124e24c85c30925187e058813e8c3b39dc74581968c2f0e1421b845103f5184e0e4825d04d9184609f8ec5016607ea307c05502d5183617383048c170b3c2e3460980fe0dc2303c25b04d5181612786018bb20b522ffc231049917f601980668ab7156c2ac85c68bf3093403f836c8bef00f42f045f58076019a2f2c2ab0261178611080688bbf0b7418745dd808a0c122e5c4310681172604d80bc800f3a1400340bf872202fa2dcce8109650b9e17382e50b0d0a2e19f846108e50666134819885070a0c2bc828a8ae3035473444b38b1612ca1a5c36306950e662c68398872f16341cb43958b1a0e521c9c58d0725151e723885a8a570ad472144fb8d2a19c219dc6a106750aa634c82a889ef18bc31644f58c5e188a26dc62f0c3d11c6317860688c319bc336441f8cde198a20ec66f0ca5106e337864a883319bc30244178d1219ea202c6890c911006344867287ff1ab433a43fd8d06196a1b2c69b0c650d0635485b8867f1a9c2dc433b8d3e16e218ac69d0b710c4635285b885871a8c2dc40078bc2001a154c5df000d0a960258a3080db0154036406980aa01a20ebc04b03ad0a8e02d833a847f016c19f41df8096077a0edc04b03b5076602581d883bb012c0ee420580b208120ffc05903fd08262da8418840316d420d41fd8b6a10720fdc5b5082d03de02480f680cf0154033406b80aa01aa09fc057027d050e02b814283c316d420f41d18652000a0e7c59b1d4d00ae0158c00839b00ac5fe41a380562fda0d0c02b17d5066666b814d19a5061e2ee85c682f71a2430e416187c216742d541458c221a342fa814184ee3ce2084c17308cd027e2318465070a1072029cdff04ee365a002c6990bf9000e0298ca500063afc029816102de04b42bf8573050e05040028f3d0b6a015c0a280150042075c11b809e800b000c096857f0ae63afc0298287028216ec00282d302110586001800500a605fc0d18047025a15fc2b98ebf050e05042dd82d300ae16fc2da85bd02123cf40b08eb9028601ec0bb81d7034a0894034816d022a05ec0cc8c6082c3011c2bd85730042075c0ed823709a1014e002800300a604640b78ecf00563bcc5fc4053800a182c00281870b760b5c00181610346044c08f817b00a605dc0cc8c2918d631b404c83b1039906662b98ebf0afa0efc2dd85bf092a024464f8ca1076211b456a82bd1505014e001800502c205ec0d1804b00ae16d40a2809700a606640d081cd81ca17dc341863b0ae2399c63182df061d068663583ad07623c946364199800a05840bd80910096000c0d1805300ae001479e8ebf0ae615f464f8199039e2e4c65083c11e490666025823701020d5c0498c9c82f700140bd8002830f00143058003000a3afc2bf8573051a16ec16b812d028205ec0c382771de231ea0bdcebf185e02446194161805639745fc40658132038a002c0650096000c75f80570b6a15fc2b9800502de) (ReplayFast.packedGroup 6 0x107402a805707920dd40fa817d072a02dc0b286b902922fea05dc05500ae02ec35c8c0102a907d6518847482ab1c2c1588b930e861cf4223873906ee163439a8e5f0e9102ee0978b930e86108c1fd870b17da0ac4039806f00ae117c39e8f35088e107c629833e8173001c3a7829b0172188435c812f151e1c2a05cc5d5053601cc037805b00ae1cfc21b8617040207f42bb85af09020b52003c29b01fa016c02b8589184a0ac40aa84f305822fb435c874317be1ce421980070e7e10dc30b820103fa1cf422285770b02164418a8e4d0b9e131429084d10e8d001e39c843317da0ac42c4805500b2015c0978341062a11c432e840d0e6a018c1958d3b1a62055c0fa80bb0172001c0324bdf84ae1cfc0978a8f80aa015c6168d3e8f53065416c4745886a1ea2399c5db053619aa32dc583039209aa205c431163d083e28d85c682ab309402a805702aa083c32d84410815196e0aa8bfc841f13cc10786c508560f3c2c982b10b122fbc36044f380aa015c5ef420f88d20ac42c4805500ae2fb435c8c0717d61ce4215833f083a063c0b48165087602dc2794155984a0ac42c4829b01fa10bc10782c117da1ce41a0831504ae11c432e873f025e3cd439e815500aa015c1ec8c2d1a81055621783c70e6a018c0ab8155016e05f409244f58a3213d2107c42f184a0ac42c4829b0d4a0f3c107865b0b2616a4348833b0a2e1d1232dc3cf085e162402a805717da0cec2b78691016e16a454785910e7a0f8c399420f80b20f3c21781470562162402a8057185230bc7248691067614142868c030bb2171c32d8db1041e34fa617c2b10b122fb43a4834103ee136c27784e70e961d1c28d84a3097606dc10b8c2d80c61cd2614c42f079e0ac42c48c2906761a4472486da985314343804c2585821c2a1dfc3e3077d308e389850b0e45308621a84290f55307602a80591823147c6084c1987ce0e8a60ac4ef0dbd304e02a805904960ee2605c5c5044d301e02a80571803110406e816a8c43015402b862097f339241e383cd079e139c3ae875b0ece0df45f9c5a107811ed6286876887ab10f41ea86888e8b0b043a2465b88420ac42c487490cb6164c21c843717e61ed45f7c519163f18cc1614af380aa01646a7814d1ae51b46039806f00b6015c5f1846504011a9602d80028cb7301c3684621887e064c0b4456f885616241e7833f0586107432d44f58a1a1ed2279c39506ee1cfa12bc05b00ae10e412b44f1831e0592205c18f02d1095e1bf81fc81fb2bcc5f280fd15e6006c03780f70816095c1f28152881717540a9425795e601bc00d80f701fa095a1dcc51d044d0ab628681f7055a13fc20b862084af1a940a9c2c10e9d03f607e8af3163e054c5fe82b308420ee4600825709e20b0420544f180de006c07b805b00ae04bc5f7440b8b121c2c5f6834109ea0ab40fb8c1487732f94579414f882e13fa07ec15315e603f46058be482070aec39a40fd82a601645798b1f17fa0acc210858900e601c402d80570a6e304c1dc8bf9182a03f40818db309e60cfc20f85cd0815040e27884f9067e0d0420f84f5055a15bc2e6840881fb015c0818d6b01fa36fa081c05700aa350c0a78da9020636fa60ac2c10e910ee602c805b00e601c429b806f003603dc02a8057070a185c0f08c1506e20ee46e08d411b6a37146e184f906861ed2609c06f003603dc5798b1f02a62ff402d8057025e304c6008bef97f230545f783850772078260ac05b0c2e10e41608bea9827054c03885c500b2015412982269823070c1144c0f83ee192e32584fe9817171402a80590496089a604c3110bce1532603c12f0fd5095e14d8256980b160c1384c039806204428987229807141c28687249803170c78a4bff89da13a43824153963e2bcc0a98bfd85821ae20a9caf302a603fc0858bff020a2ff25ffc01b00de03dc5f18bf915e5054e579815300de006c07b8be317f30b0439f4bef80aa01641558d55029a35d20a9caf302a62f961608bee82a701bc00d80f702a61a2458f8af317ca176c0ca8495088a0b042c486b90e720acc214812f06ee102420f8733067e1a343a585110e692f96037801b01ee054c3448b1f15e6015402b8bf902062f941608beb151d2f9636586c5079e2f925fcc06f003603dc0a98689163e2bcc16086b917d604bc02a805717f235a25fec12f17f7015402b8da51a7e053c6b34bf99b4e053c6a04bf7833e0aa25f6c50d0e91054e5f6805b000603e407e85c705aa141406c806f003603dc5f18bf701f202dc2c48b1f15e60b0435c87390e5e0acc214812f06ee0cfc20c841f02a610240c18445092a1d0a5fbcbf90e7d2fb65f68bf697f30afc3be4bf795e60b043a185db17df0af43974bed803601bc05b80f717c62c7c57980d905821ae439c873f085e04bc1bb83cf072a193432e8be9889210225f1c05b00ae2f861c281fc963f2bcc00d806f01ee015402b8b1f17c62f845f78be90b862fb25efc18f17bd2fd63df83cf0fc52fce3e483cf0ff12fa65f48bf1831e0b525f7c05500ae17145f6c16901f205aa5f4c05b00063a7402c80570b8e2f9c21d8bef05762fa43ba877d17da1e2a5f7c05b00b2015c39c87430e6a1cfc3a483cf17db0cb470c82ab1b812fae39c83cf0e852fa63bb83cf0f012f9e02a8057087e06440b44be580b2015c6dd82ab1c2d)))) (q (q (ReplayFast.packedGroup 6 0x13542b08c851e652e461e583cf172138662848e188ac701fc2b14e43894214a427e4e3b86d61572718c063042d2d6627d8c88935f26bc28b8515133926be4d7851916b13866286850b1331158e12685629c2f395c10b487b80c60cfc20d834e90db385c70c886d085a21ea70cc42f086a2cfa70bc431085610cc4384dc5807a019a6e0c881086a2d1a1a6c361069936fe1a9849098c7142c2848b5c8733318c1cc456386a60d6c2b14dbb86a60a8a6dac05d045536ce2d084d09b53112c0fa4da7863e00e41924d619ac2152c6ad49e593ca11ca654c5911951369611682049b370e1c01341b381de324a0d3c1b3034e12ea6cbc389004d35ee27389209aeb0f3c5934d738b0215d41dd4d6b87962c7a6b4c4a31a85359e0c181589abf10741cb45958b2a149c2e74d5583ae13526a1c59b09a135061fb831e96070f345814d3f8712161a69bc0eb078934c62eb849699af005c03b8204950b0af45424cc7857a2a7a660c0e1076d32f60e284be9973060c5184cb7852a0a0a659c50f068132be1e78b2e995b0f3c1e48b1a9957163c58f4ca9879a2c7a5efc43517bd030601880c0855b0ac41564ca786aa0dc2644c509191131de1598c768ad714942b54a7189be29c2240c173090102862eb80a0983310f460c40b98b3a02e2259c509096513c615084f08f43141c3d049fd885627f2652c5d31cdd328e2da814300463b1403e8f8b000502ce0bb80b2994303442b64c9f806639aa64ec36308e5326e1f384908cef064c33b4c97834a075a10ace57042932561eb83a299270f8c1de4c91845e0772060c39101810b361668196991f06940ed4c8b8b0a0a22644c2ef09652f366448bcd0a22143c5ac4bcd99122f3428a8b649913141c285850916b5321e21e83a4990b168c25184d09907320c27184ef1201320e48384e51669320659784ef11fd298e26e84e91669104e5978a63165502ce059841298f70dfc1044c7982ee25ca63bc4291d6131d62c382e718e712ac0134c6f8ba231b614f85ac8a6710fc2eb81d08a6314c403f853298d708bc0ec47bb98d21f041e687ba98d30f3c1e587d298cb05740334c638c9e19a423c4c618b9e393c2d44a31946211e262fc64f072518ae165847908c218aa62ec049024d123624684870b8d316e05b812698b30ce4351830498af090415a82ca98ab0124023812098a716941464c51823a05b2626c0490b0215d41e24c4b8b0a15e41e24c478b2216a20e8c51d0b8d073603c804700323e340e881cc988b128c25d44d98b0215d41e044d589b215d426a4c438b423002620c58f0b9d30fe03c8019054530f628d84b88e6f1cdc37642978b3e0a5c3954c3b8a3e171a61cc375072530962cf8293184930de12282ca986b01e403a804908ca30d423147378f8e072c39b4c2f8a6e136239dc29f185e30dc02483bd009638dc6cd8e05076616c42cd859f0fae1cec0e586f0986f01e403a804908ca118c2ce8c35870a0f02619c0471a4d30c60238d2a985f0a7c1fb8c2d0e620fdc61782bf0ee130be39585790baa0b540888ea0985b012c02482829853110418246a98a3e070c354826a984b012c024825b0511305628f84c09803012c5fec4a309ad2fee21d816c97f313e43b44bf185c63e2a209c4131d6d159675a81d6826f100c09b40e7813a039a2b0c5610b8215925f7c35b05d20a8a330c4170cc12fb62d28586940f0e041834677887e125a2b6c2911d5915ae2838449140e15b42b5867709f9281e2248507140e2a3a5efc2b917bd2fae25184b88d5b12ec25c80450d592f7e28c8063062210141a84bdb8b4a0eea5c9c25f019e09c2547c4230892101a3d0c523094213f23cfc2f90602009a0adc00d02b51c1628b82b5037208ec10c46f987d21a8a373c00718260a6c54786e70e561c1437c8735901e139438447058e0a203427388148dcf2a3c0038c1305361b9c382880d09ce20545c987a08dcf2a3c37386f989de138c37f46e7951e01c414d80730f3e1c2437f85d50b3a1bcc29d86e70a4e39bc39a86f88f3f0a6c272880f0f3e2e4e1fb8e76951f0cac0038c13151e166c5c9815309de0b0436d4b9385821d2a547c00718260a6c3958a8f102a1c142768c1d100d2a3e0038a8f09d213bc60e86fc951f0a6c39580070e121cf62758c1d10111ce62cd872b8baa16b2195c00718261dac36f8c1d065513c62ea83ef0b5d0cae275876480a7015402b84f0800f001c195876f00a61c2e60a876a80a70a6c003832b0ede16243958bdb0e1a1ed435280fd00e2016c00e81d70dbe1ce43b18bf90e161a4419d82b90d7613b43b2851b00a61d643b485c7065a10ec3b04739800e1cac038801d03ae0a6c38680fd00aa188435d875900c634dc13b8d4c8e1710ac211875b04ae1d82195c00705361754385832b0b591cd6039806f075a112c2328e3a865701cc038859d0b3602e473f875d0ece0cac3b4853b0a5238ea385c29b0baa19aa30cc5d905a513ce25d858304d508461088d5088bf12e4260849d036e13fc30c8212883f0a6c2ea8bf0881b166c2d640078582001a195c44b089a1f8a0aac071017700740eb40b980e601bc02d80570aee11940f04007800e0a6c02d80570e9e1c2c1588bed01721d0c05d873f04ae1ce42c6842b067e107474c873d02aa27f422280b703c21614136415597da0ac4215858d067e) (q (ReplayFast.packedGroup 6 0x12e2656ccad079e3f0659284e711f93efe696843f0bf2170c28d8fae9f7b01ec1264e238a3612ea696c18f1a5938260fb8e589a5b176477e41e79c1234b40f38e229f770b8c0134fb985363e5a7dbc91b03962de2072c09901c93ed6125822a9f1b3e340014f2d9f663e947964f6b857a29b2085c28502160a3201fc03f007a3dac034403f807e146c25f8d378b063cc2626c5750b0234dc6264be9857e17344e389c317d227227d9c25b17d938a60fb82169bbf377c1648e289ed73dac2c181c31e6131367418c4d004d3a4621d8e909ed7146c01f8f6a824703ac0914f839c6e173471c4e91871a04f47488f0103f93a4621d8f7704120a8c09e8e8296df2dbc7488b749ee7139c4c44d118ace34442af493d8cce04e434b846108ea24ec294893c9da716a43478e4d1f323b4c7b98f829f5b39846918fac9f63168c66b85869f0f070c62241859f0e061201fc03f0a3631140e18a809f5f399c1264fad819609b24dfc2bd137d3b9e1608a449c1b3b9c55b84c91c190cf61af833c9f532b4415e8a7e9f4b169469f403f807e2a027cec4bb0b06129425382711bf3032c0134d2384ba097c0134cab8b1232aa66bc26119ad34461ab836c99af098c0134c6186aa0db201fc1c3007d1d7e3af8df903e234423afc1e903d6348a1afc2bf0582233a11ac23703b104ee22e843b03fa04ec232835d06aa158209cc58f18c100fe01f805502721d7c1718ef300f23ea20c2ca5d058227a209cc03f046a015428d8cd7044a091c7d2844105f6034c74e80030ab612ec2c084a70cf63e7401381391f5a0d7a09cc0270102061409c81669f5b117409e81fc99af335c01f80551f4a3eae17d8fa981a63e9e5c9827104ba009a7d2c03f0a3630a618284a5097508d628d8235044a155425d857b094a30a42e342358a3608d40d382049f4304e4062818502c93e7e2d2838904c6161a7b9c5cf05823dca7cccf990b9d3e76372879d09ce1e8a066c4411c8a009c06683a48cf710fc33d4c5388c611740bc8c529f37070c1154f99857e0af44e48449138d3ace2d28eb29f2f0344139469d8d3a0fe27a9c2bd1ea53e4e1e789c2955f2aec55783cf15653e460c884929baf38741648dd69f13058c2e34a4d949a0b044ec4f87857e0af44e94f85857a1d527c1c9db147a2772053c0a70152161a7bec59b09ad3dee0b984649edb3db46fa81eb1a3d3de664189051666139c59d4f77887607ea7b9cee714a53dc637b84e70fe93dbe37084e70f0d3db60f481f11a19102e2c483cb08153dae0e184be9ed30ddc21284089ecf13b427489049ecb13b44784f6387e61a32204c4090629195e2cb86570b9d3d862cd8f5d8ba60fc42d54a3d8b2e11341bc8a3d0b9d395672a8425084e2d1a72acb7508622d3a5b7c37706f22dba330c6611ca913fe25084fe96d70f345b54ca98b1232a27abc3c71c913bd62138ef49e9f16842c38c73895231ca7a6ced5004d195e32b83b69e9713ac49b4f4989da22f27a3c4df09da24ea5acc58b16b13d161498e749d4f0fdc75346878ba2167c3434f1d816e3c727a1c3e10b612e36224844b17193b9e2248ee69e8314941208e2a9e7f127c27f49b38a5226ca0a7c311093e053a70cc66109f92d665ac82c2935f38644d74f3d92fa06e44754f3b846e1592798c0d104e13cb61c38e609e4f02dc1384c0984820ad46044e5f8cd21abc72f4f25848208f44754f2385363c12790c3870b0d3c7e2f786369e370a4c75644098cba102278cc0db038e09c24d3cad3056a269a72fc5970896397a78bc3f7139d16562258594915f09144574f1586c61532787c2990b613c3618084bc9e1310c45aa4f07834a135a781c33b1f093c061ac82a29dff128c6d94efb846e075a749c4a3097935ae2c88d6a86870d0c2a64e7f8a363112729c51b09812cf673f8b3c96873a4c2d449a39686146428589a296872d0c286899097d30ddc7294b7181de314a59fc3771ca9003e007802506092cf659f842d08462cf259fcb3f084e2dc250dc4a314352d4e1bb8be8935b26b4285850d132d26b65a98519135932b658584e711ed2c0e77d8cad16062c3a77dcb0716520f2c5894ef986b23bca77bc4a10a4613fa58fc589163d313603a8463189938fe2248529065a38fa307c0570c1d08b603f824e83ff08b40ff4ef5862a197472a4ef385c60a8a2b5c32d0ad526764ce850b0a1a141c4cf4ef19de2142c28689a09de326e428c8b669ddf112c1e689e518813bae22080d307da0eaa773c44b15a53b8e1fb8e749dc30cec5b2c629059526de17484b8933b26745b28519136d3b7e171823e933b1444289899c9dbb08bc2af4ed9945a0afc5714ed58b4612ac2c348959daa2eac21488949dab108c217888c9da73b4c560842715b53b4e211842d157d3b3e78685a89d9313b445d4ec7816e055a760c43906fe0e8c35182e300860c1a75fc51b17d53ae675c8879085a225275cc435085e2d5a5a8c3ed0749223e447842d085e21ca412c4351049223e5a88435111d3ac628b833a9d2f0ddc748c375171d158e2b18eec9cbf173c72f84729d1f145417786a69d030ddc3534e7f884a10c42158b489cf70dac24c4e7187ee16ca737c44b0b9d39a621883109ccf3d042b34e659e8a159a353c58d0d4d397e1b085210ab9397601e806c9c9f065424a4e438622105c7214e47988a) (ReplayFast.packedGroup 6 0x9f627084eb17ad02ee05d808083bb07740ec827d1d692dfe14d8128934313b4416499f87d212524cdcec103f926661a98ef2932f147c25c423382f2398a0d6c1ad0466075a4cacbbd16fe0f3c5e549938486264612d828f008209b24bdc23104a50ba617481fd04123be425e495d8a3a0892455c23703b9114e2298dbf03f50f762e983dc8e2716747a147119a46257401343e18e221c4c455899113260f844d084ed09de26644cf89871cfe3afc0df81c705f21e7c691895d818e09b21f0c99313220f844ae873912f5264e1f0829b12ba25ee15f897a932322ac4cd84e709ca26844c3899f053e214e2e88e7087c33f5c4d082930b3e3f744cf860711560f84272899a87c3168c45583e113263f6c4cf8fdd134213b44cc89871d7e146c17682fd13223dc4210842b084a265c4ca85d710a53f7614989c49fb7168c12d87110e2613bc27589a11332261c14981bf0b5a17042dd8beb14363ab4054879e87c3168c7eb89a1052616c41f089869faf22ac27384ef13363f5c4cf4fd984b63f1a7ebc2910b46096c388871309da26644c38ebf1cfe0be473080e9050d199606c83ed074d0ba62c0820903fa0ba4780444f889e04cc76586649fab06241684fd387120f027e8c3f31f213f3e1478eac9f9b0acc19d4fc9851e181a16bc24b0bb20b5a7ccc0451f313f1e14886809efb19a435784730a86173a0a7c58b029d3dc61e58f7d0ccd3cd60268f6c9d9f14444894cb78a0e142c48a4c9d979e14545b34c7b82de04fa1d8c3b101c931a602c82330101318618e847f18c1310e21c8c7a8ef31bdc3c7873b0b3a112c3bc4729857a1ca21bdc09906f60eda612c04b009232da5a8c42b085e1b0a3ffc42d19391fd60978f3481a711040698b508fe30fb435147d38a4204e23e8c6f7089611243e847ad88961e5a3cdc2fd18791dfe21583cf1d9d1d061f68fc88def1bdc3d687ff184a1e6c3bf82bf0e811e6e3d687ff1e2e1e6a3d6c7ad1ee11f0628e85d90496157a3d6c7f50f3613b47e387f10f82310c2518c3d18d21f4c17687ad0cce10c47bec6910ff7193c61c47f58ff61fd427587f08feb1fd47be8fcd0ffd3df6251804b1ef93f3627787fa8feb1fec27287f49f930bf442d4fc789de13b43fd87f11f7f146c7ddc2fd17d51f361d687bb0f9a0f243ff43dd8b3a0f7279fc5091e7d19de2ed8676927b10dc49e4a1d8a3e287242dc43910b5117e286845e9f67176c3354fad806e3a8a758c58b1d613eae1f1832487bb0f742d54fa580860c127c2c0f704be09b253ac23114e9393e1f48e4e9eef060c21784749ccb39942ae4f6b9ed62f642888b669ed7141c2858b689e4301ec03e85369da703cc1444e8399ae3e926f5c0ef17b6161434d4d3f8aee15e405a4d37894a0bec25c4c2998521302628c5a5078130062c18575050d19ee21d867a97c7133c2c341a786ee0e5a055c5a309ad00fe01f80ab0386069a5abc42d1951287625381bd0975081629782048cf72f8c7488026848f3bb400141a78a3608a40d3824685d70e1c175428b8b4a3c82123c2290456091c102423f88960a2a066c1c71f5902ae7df851b01560f1c0668ebf188a011411f81bf01ba0e9430785771802391211fc0cd01560f1c11f8a1d160508fe28d84a30cf61ab4001416982da05a4065823e943b168428d8c45037e3afc02284a3060a1a2c1dd8db309ae0f04296852f02f2118c0eb85b50ac7096c50e40cd81560f1c7df851b0ac6037434483a50afa19ec06687a30f360f343cb4aaf8f2a0f3c3cd4563815634b428d8b570ac62abc65082bf13f12d5e28d8563195a02aa109c1f7042526f62738ab6927b11444de40ab8a3602ac2b1c5d71a5a19ec2da8563000502ae0558d2d127a033628d8fbf01ba183c5ab8ac3007e03340b64b57875216045ab40cd86063eac0df8fad023a03325abcac3075212fc1c18e6095870bec1c083a8927b1dc415f8ca10e611d7e28c850d15851a3e2d08d3e815702ac6968210847f015c01342119ed62aea0b5c977057a261209ec13d16fa10b45a3413d885610c45ab413b9c1e08446f540ab807e3efc3478d37037e071c6968e83027a02ac2c2825f04ce183c0b5823f02d902ae068851b0d1600fc7df8c510d1e34dc0e381bf1a5a3a0c09e860f02d605b4136812d02fa046411f80231d223a340558b3d1d7e12e426c813b1942163c6478ed30b9a1d7c49e423f82de3adc11f8445027604e422d852106da158209ec51b02793a0e7c28770827b1ab4252813c9a6f146c69b84ba847f3adc730838b1eed04f611f82a3027a3a0a7ccc05b1f7531460688c511e0938362da8e0c92af0afc15e89569c1b335c5f64c4d86aa1192559c42b085a2af2347cfbf1a5a00fc28d8faf1f92000c2e3855b0d1e1554723468f9f7a31345f4868b00063f2c7d786670b1e1a44347865f1c9a2acc01184a51d6e3ddc2328fb313aa0afc15e8fc693ab292416089d4989b03440b54ab39f9a071c0df8e61060a3a4425c846315652fa6038824c956706fc54181c71cc2313406583f902d604b46508ab3057a2fa47cc4ab39c1a2aca7e6c4bb0982160c78c83049f93146c7e44fcb80ee093209ec0cb027a05aa7e4c2a3094a1ab27e3c8b509ce27325f6c38517d93f1604f82009f5f01fc126469d8d3a2f6a2fcc5f91f5d3efe7df843f0b86146c6884fc3808a))) (q (q (ReplayFast.packedGroup 6 0x13ac28487a5102a39c440081991fee1e420ccc42f0566054e0c18ee082631b54000813102a6015402c80571b5635246f0814d04d235ba0a9c00100aa015c04182ab1a7104c602a809d81063532000c07300e2016400e8001013a054c0ec81310d0e204c407876f183a1c9c0fb853b034504c60a98131013a05842cf8e4b03320a5c03980710a6a007403881d900e60dc410986ff101a1e243fb87b3048a0d8c6904213898a132468941df8ec207dc3f541a3898a13246f9413182a602740d18687000201c411c809d02a6068c0988153101e0004409851b003a01c40ec807300b21764609876f0e4e0ac40fb83091cca14a475d845e834701c4129829702c1054e04e800100e232141f283310002027464283e50472054c03880590a363afc73f855505da06dc0ef824d052e0a3c12d88130e4e1dbc136850d03ee084c05b81a30c36171c50d865108420e6c1b983970f9d0f960a983e5183a016434388130e121dbc39381f71a2a08ec3c8828f1a2d0f9603980710a6d0d1615282d4866330741274131983a093204ec09d03be04c2184c4c91a11077e60e800082c31cd440a413180e21b9c126409d80020c24198800102c20c24038801d02620d140ef87890ea6132404e43dd885e32e2098c00102c20d1409882bf0e8d0d1603980711ad20d1428d85368263132409843458946166c26b8c97188905861a283dd057a0f74352807300e201bc02d805500b2015c3b481610b82170c2e985d1044e027c3b185370ed61c341008aa71e810f76184875306120b043974161801605821a2c309066305543c8430980aa0164003851f044d05563a782bb0edd039e2648dfa800300040aa80e71ff506763b78fe11ff1039e00580e70ba2058673583f7053e16ca073c6a500e601c40378013001639ac05d83f70612039c0b0829f03390586073800b1cd63d7402f8160861301cc037805b00ae02e47ae85ab0b863f1205cc05b00ae15dc05c8277886e07f20cec05b0aee015c0f0859b1d160586298816082ab00040aa81998b3e002c73583f71e1d05860b081990f6213743db419980b606643fe88111c7e1fb20ccc4dd0fe620142b587e482c320343fb880b0fd215ac3d941558002202438484e1101e054e2d1856d0522096c07d8286826f07247e4409d80b2015c68482ab19d5000604e8001026e200c4078687101a13ac37f4137813a04dc27084dd0e120a5c2cf8fdd0f1a0af43b5413790121d9414b8135857a1e1204ec001013904c6038801d03be01cc02c80571a1233ac09885391fc20aac551413180e200740ef805b1a1e01640988d13098a202a04ec09d0e920b043b4409d81fa01c400e81df00e6016429d809d026213243a382c10ecd04c668484f91a250276038801d03be016c6718d0f128e09dc3a3405f80e601c4617400180b6015400f800b00b2015c0a9865b01fa04c404e8cdb199233746738ce308060b840448ce500023d7c1988ce9068a3fbc6708317060d000620182ab0c8a190c30a8603026e04d402f80011e6d04c632d80fd00e6007c7c6806f00b60154005805900ae039c12b813102aa333c68d819d013e11942e181610331067602c805b1a360154667801f00163d840ccc3090f2634620aac0e704ae166c02d8055003e002c02b82ab199633cc0aa8f6106121e4c678415580ae016c073807300de027c232840f07ca0f02098c073003e3e34037805b00ae04c404f84650b8605843ab41319ec21d5a073c07300de118c1ee8466813b196c6aa80fd0986015402c8057013a335467b8d1d0556039c31b8ee91d9606740988d05029a09a466c40e780b6178c697409d8986016c02c8057076a02746798d1b05560c4c02b805b19e6016468d805519a618dc7748ecb033a04c40cc8d02813b130c02a80571db618dc76580e702aa332c155809d026d039e76d863b1d0a0ed402c805719da027407382c11f450556261807300e2015c7448087011233bc67a81551e2213523c9c3450f253a2604e83b51d123b6a6aac59b00e601c400e85ad0ba214dc6aa465b8b3601cc03880550016016400e8297052616b42e085d10a6e094c6a182270cb5054e0a982911ff720243a7870909d620547f082bf0f21054e3b781530ede20242d1825b050a1c2427588151fee3fe615e87909fef002c7e48c1304853fd62e082269f47016402b8ced19ba347476d8fa3026d3fce392881103ee1daa738c01f00160dac1928e7106413fc61c281e09fdf01cc0388537039e14ea7f6c57904d53fae2858435067532f628f830319793fa603382289fcf141c58f4fe5857210bc19d4fe3892217142ae4fe19826001a7efcf8f09a53f6e31a86588327064c24a4fd788d20dc27c3c6350c6132be1608a608f771eec3ef4b23964632bc5844a7594ea15727a1c52f0abd22ae4558c910abd06be0d7826a84270ac4109403b807601b277cc25d04d53b0612a8eb58a3e3e1a752c51f09753a0e741802694eb0d7453a4e7186160f9c1834e6386fa382e2d28ea49b7f00cc0344c959f1a0b8c00143a380860e8a5e5c0a5015208225e4c4410751295e1be8c9493c7295c16089e2950b0ecc072494d8b1a10cc19d4949950a2b5a4a3c4c9098a382a13ec94304fa25244aa84dd129d250e5e4894d128e138c4a1494d89be13a44a64bc989ce13b42778bc884fb09f45e884e51795) (ReplayFast.packedGroup 6 0x3074601813b084e16240a7831507fe040c27780710dbe093c00084ef041a07dc36c420d80c20cb402d80591cb61514708414f800213bc60e83e501a2014c37182af0db504ee29c80008207000440884ef0e01018603082570b3a018412b86f500c2095c00084ed09ce1f943cc8fbf0fd1018602a805900c2040c60e851d080e08a424681b703ea1c2c09d8643055e1d8435d843b029d07d62108615029f0344307413b8002162416184fb057a1d6c3b48c890ec9040e03881030002103c0a783e5049a04ea0a7c58901a232845f3820d0e7e13e438d8bf514b21df209dc103081e00040a781f5042e04ec15e86ba842f0af438641f580ae1df43bb8775127a102c3bd413b80c2053c30a840f0002162402d805706760c4419f86af02f6101420c813b086e08040fe84450b0a085c03181f518820af42908bf9069a15820fac05500b2353c16481f4842f0af43ac41f5842e3c740ac413b8f56018c09d41df85221a0a09dc7610c2a00042c4831102f6015402c81df0576085c39f81b70275053e081806f00aa01640cb814f0b861b443d5871b0d92077c3f1877d00c6060c6a2414f881e018430a80010b120b0c349814f0d921b1c36285b51c921a9435c414f84a206dc030810300aa016427a814f0f021fe43b181f705761d0c09dc2910275053e03081030c2a103c0008251036e13d402a8059029e060c3ba865b00c6353c0f686e2829f180c1b088450ace15842e2852103ea1fac0ef814f0fc9094603086150206103c0008589067619a412887230e2e0f8438786b70e3a0f3c5ac818308f21c7c1b0884484a3018430a8103081e00042c4831102f60d141cd82510c060d8442285670b8a07d43df87ab0fca2d643f541f58b12016c02b820117c2111437f81f48c07162419d866900b6015c23b8a31088a1bfc7f88bf48737018420786150002162416186930d921b1c72486b900021b1c35a43458f5e1fe43b186cb00c638a2128c1830eea196c718410380c20a6c2ec82d30dce32841f286151f9206dc34680b7081e000411c8251068a040c38b8fd90c061c621a2cca10eb63f64301875c84a332843e48fd90c061f62081c0010b123822030c00100e20d1460e839b04a21bbc37984ef0e021b7c37186d900aa0164120810303ee01846a746f38f1a1dac15d874a8ddf01c460e825100aa01641488ca10dde1edc3698ff30e4a018c6a846ef8522000402c84ef0dc61c0436782410dbe07dc707439b868a30744ce80010dce1a3465080b71fb20e6c1f286030f9613bc37746038b120dd41e5866d0866180a1f2c6430d760ac435b439b80021f7427786f2868b002c00e839b026f1b9c1a2813687370e6c15e83e488171644205470b8a2a142c402420d80aa015c10646ff8dfe0f2c1e787d48dff1ef41e687c28d8f095c362805707960f3c363893d0d951bf61ba83cb07291b6e38580008d9f307436c46cd8e4a3fcc32287b68d6b095c36285b50d4b1ad412d800109da139c36686cf0a36307450d8beb06e60bb420786a68d1b3f3c373465b8ea6196c60e878b03ee1c3a32dc753080e196c0fb878a880f000460984068cb7000438f84ed0db1140e0fb85028c8b016c02a805900ae018c6a98d3b065a04bc3b44643856e0ae41598753068a1c32310cc210d92109c36046158c2a10cc3a246158d8a180e21886c08b670f9c346459d80021fb427786f48a731edc27786ea8a6b0bf452b4509887a0f9c34a44f989f21ebc21187aa89f3109c21687e289eb000436c84ed09ce1c7c73f8720891b00043d884ed0dd5117e1f38c86881f13d461144078f0a13b437143e580021e14274878c873700043b284e90ed50d160008c13183a0cc619886fd09de201a198cbff00010c26196850b1c32101a134c29f0e2506661fb859b053e16c2098c5b5086e171a05dc5790b06134202fc05500b20ee2009c2bd1541000600081310332004c02f859f00e2015402c8fdd0526094c7fa85ac80bf017c009859f033201cc038800b003a093412d8fdd052609ac79a81c903b214dc64240b9891a159a02fc19904d1004e14f801300de01cc03880bb0332016c00d805700be0c242d6859d017203dc233853b066207ac7028d891bfe36b470384c51d110cc637186db05761b7a184c0710ba2094c79a82698dc6068e15e86de80bf166c4e2805e83330a5c373416183d607c40f78de282631dbc0aa87090262304c39e881482630074038816103b2000438481eb102605540cc81310c4220040f781f100160164393850d03ee0ac47e4828f1f9e090c64680dd190a1f3c21581a282c3000438481eb102605540cc805902c2304c39381f7051e37c20b0c70902c220542d184eb17fa20220ccc07300e201bc009805501760a6c04e41558f2206640aa421383ee1dba0cccca102631dbc36a8709102600040f781f103d601c402c801d026207640eb8199190a084c13485db06121c9c0fb8fc9051e0d14707430980e601c4609853684d33074038805900ae093439381f71bd2383c6d7826915e5084e36a881300e201bc02c880104261e440cb8183183a093439381f71b91084e21782b31026084c0d185070a1a205460987268427015c2c687cf04ae0a3c3f7812f1891068e29088130346205418885e71e2a1ee20d1cc131c121c9a0ccc071003a075c3848813000207c402688090b16)) (q (ReplayFast.packedGroup 6 0x17ec10180271c02385416d8bf68f7b066c139417597f605d23dbc0871c351ed65d98e008153161c13680a903f1071628f81c5143a1e7a059c0b318f205841d247b390ce139c40e41c5838a12e23d8c8e309da2ad20e2c653038a13021a6c07106991ebe67d81071b091eae216843511251e963d28dcf0a8a37723d2c54b0a86374a3ccc57907811e4e18b84d883f707ec0fe479195620af453040d78192035c013478d8b421baa3b3c5971cdd114e21b84528e8b00843b342ff87da0bfa36dc5db0e89064e2ed819285330a6436d46cd8b421b323c5c24b12b91e261ec8e628f0b0ebc2ef4781809631a23bec2951fa91dee28e8fb482eb05d47614777808e3eb23bac58d1ad51dce1ae8c528ed714545ac47698a2630223b3c00d1d211d962da8bec8ec310945a9426184c23b523aecb1108962c723adc0411d451d662bb8c8a8eaf0d9c28d852d1c8d1a2606c8688841b060c10647538b3635a45fe8c450e9f08dc64b42ff81ae0bfc1d3440789462ff42688237080d1d2e2c6866c881310a409784088e930bb45f54193887e064a3a3c2b905851d1621e8e4e8e870d74732473f88623dc235ac5d90d691cf639a85250a4e0904576473593663b42397c72f17ae14a45ec472f8a4a149c5ea472585221c4406a8eac8e470ae403184351cae0862390c5191fc91c7e53a85668e3b123c1b64661865a198427e471b84b63cb2095c0d1025513fe29484fe8c1f183c2694555879a311a2a8c5550aa2171a38cc71910660abc4184719856a0ac4424471785720acc4bb41fb827e050c0bb81fa8e1f149479f430f87a2196431a830e8e1b18dc18740c38722030a0a2c19f028a3cda385c0a91b351c0612d85631e991bd632989968de7070c7d346ef9a463e342c346eb87c60f02371cf5313b51b7e5a785191355053e0a78d1303de379a36dc3f70b3e16c231fc5d90a3a18fa36ccd2304e11b4e60284bc8da3128c78646cf93223f22137c25b0522035413746c981de0f7c36381d30d961b241c383c08d970a4430346c985221b2c36446cd89521342365c041006e049a364c027018e15b2363c25b16e11b1612d8fc9051e0b4c16a82a505091b0615b82af109d1af621988628d77170416946b9971a2ea235bc5a3050d1ad612582d28d4b14741b7459d80961672344c3d90d11032e12f80cb0d411a6e15c851910f51a0e15c851900c610d470b465b8a0e3bda321c2fd074e160461e462b8a3e12fa1c9c393057e0b042bc8f2314a5188627689248727168c2ba83930c4228bc4f782fd187a28cc27788c28c43168c31043938b46168450c8575141a0f2c33386910c9e0e4c500462189da230a1c9c37507961624218839305da0bbc51784b90a0a147c6b589610562272206fc1c101be09c230ac58d1ed1183e2c185750509180e2e1816c8bf708bc7998fcf0499104e2098a7114c62cea2cec1a503f112061aa84808a7307dc468450384ca07e227cc1ad1e6608a227acfc9192112361ac84151f1510667438f54882313345f1440f8b46074c269438f846231c2189c5fb0c4e0c4a173c2bd14cd02be025827f0b0e0b9c0578e45071d07e617381f8880f0d7429b4405880a27841608a54880b0afc15e89ca8017278c15f800a87ff255c4ac82c112d10f960c283dd87ba0af409a82bf1f250f7652683cf0737277c1608a52869b335c34d434585ba2f72198c3cf1271094647b83cf11f9085e5d084ed1251083615b842f0c5507d615b83dc83cb07d40f581e51a0107d66f281ef1a19068e0d18cd103d233320d1c1eb03e2352a0b0c17708223b120a7c1e503d6341a09ac2bd02070afc4e44053885610bc410401d80a6058400e805302c233fa030c2bf137d014e0f681ef03ca342a00ec1e919f9004e15e88d080170af44e64001829e00743b381f500a6002c0d18207003a1d4c15a8071049a000428d806107f63afc3da81350eae32ac05082fd0206004a00ec071034607d4103824d0002014c005814f0a3601841fd82b1057a1e2c3c4850d1d7e0bb409a8773041a007405082fd06ee1a9c081c291020507d600581f5183a1c320fac00b03ea09442858c1d07c107d600581a3042e07d4128cc1d0e45085e1578c1d0e1d07d60308053000204d42c483150cba068c0a7800b03ea04bc10b8377057a1dd435e832d17ce2a3c3c041f583ea085e15e820d8f121dcc7df877683eb2cfc15e87748347014c03080010b12304c003868d194203641f281a30e461adc386871707c204bc1bb850b1de9068e0298c130016001c650868d01b218541f2814f00c200042c481f50a1a068c3b386bb1d7e1d64176832d10f507d60298c130016001c650868d01b218541f280b7029e018400085890f92202c1bb8ebf081e0cfc1768d5e834707dc0298c13000e328414a806100b6016402b8e131b620cb409786c0829f00042738053029e304c0d186d90e020184375832d0a16128409a85890a061b7a0d1c6d905621b7a0a7c00109ce002c371814f056a1b3a0a7c00109ce1c0403086eb065a142c09a85891c8504ee0c18c7682070f1c039806f08c637ac37f401d97ca1d4a005c10300020074276800b0dc504de21f81911ec504d61fd81f5180e1882081c01d000213b40d1401d8eca04d4005c00b003a04da029c0010662018460e81030d9a1b4c0688ca100a61bca081c0610002) (ReplayFast.packedGroup 6 0x112c6ef41a9815a0a4414f829b033f067c0c281a909de0d7a0d4c2bd057e13bc45a419f858e0af415f89d082b70254056811f063d041e1458e82815b0694164404d834a00dc023804d01f6041c17a826d015a096c0eb80fd0e2201ec11b86cd01ed01360d2815b009a31ac64782350532067c08681131b3a0b440d480971b1506a61108d7e833f01340b0c56d191d030e5c28d7b1711025e2a28aef033e2bda026c39d009a046408680bb04d901360d68f33009a03442fa8402809b069404a81ad008e073c7998161006e075c038820b073a056c02684cf080602446c88d8d1aca025c01886370bde06a406144cf824a1ebc6be8d631b0e36042a2839108d7284c56782bb14f9100e2018d7d010e34ca201c091010a34d21cec237099e0cbc64b41cf834a045408f82c882b706940ad831d022a047c0e782c984da15b477d80ba839f069463582350ac1056e04a81a5006e011c1ce815b09b230f412181cf1fb2323a0e7c0c51b66155c02f415b834a100c0d68f3303ae08dc0ad41ad8b460cba0adc09508063afc1ce80bb02b600dc12187c10a3a06940e7836706d60134023805f01a6082c0d681d7044e01ec2fe84651e0a0b241f287ae880702540d2803718d6323c5448291194230041dcc5fd187a0ee412142c9880636846ca8da3075e11b41648ad4880717340488d92873b025418f438d81ae0e9a197c25b1eb10bd664780fb0ad90aa61c8803105e908861648d8a830f16d40c3420b9c8a19920c3c587016b0e3405a40c58f1a0e1c6cb40b58716009a058c3cf1241025e6ca83451b190256000831b1d7600dc0d28047065e02d46358c8f1512076411a856104ea0a6403d807f04fa325477984b505f212dc17e879f1f3e335c0c38119021a0a1c0588d3f18ca025c04a80891ab1025e0be80970ac2031476283fb0416038c04a80891a69082e2f98f95012a02246ab8d4f1ebe356a0c3c1a5008e000405a8c8f05323aec11a8c6b0ac209f43cf832f018e061a0cfc4e711e1061e18d82a882bf0f2c1e78924816b02d42d1832f0ada099c7ac40d38b46069426884a90e4902d60008037034a011c0eb8237016a3e646398d4301a502d60af81a503ae08dc19780b481a706940eb82370176057c0ad832f0636011c5ca8bf31e66130c06986051e66069401b8161035a090c75d81d7046e158403f807b065e000418d8047004e0bdc05880d10bea04fc60585fb03f611940c387a509f208847138e211d1236da0c3c5e5033e377c71e8dc308061ae2069c1611d76158418d8047172a2fcc069416185360b420adc1191d99034e35b873f012a024c1058d7c816b02ec03d8047172a0c6c06380b502b6034c3518ec482bf0cbc18d81a5008e2e540eb823700fe01ec79980010f3e18140af873f0232025470e415f9de612d42688d6905fa0be475d831b05da024c0b0809502be0ecc6be415f82320ecc6c540c5818a1d1469f84671f22067c3d2815f031e061a0b0c56117e605843a284671f22067c1ce854b0a8611ac715439d87262e5a0b0c5610bfa05842a180891ac105860cf892b174a287c15f839d032a176c24c85fb02c2126a3d5cad7057e287a39fc093012a374235bc0930f49181606380b0865f069407d832e8bf7126413b8466873b13bc56b8ac50e7e2b3a1afc35f116d0c4e73a8299191d02c675d80b10ada3ccc6bb80911ada04646bc420b87662522058c31301620e7418d8ebb034a011c0e1856d1e66075c6478b95046e1e342b080bb04da3a8408c8d831bb61e941d98b9b125613b45d240b1873a3aec1058291016117c64aa88b3048223ca105c5fb1b7e0e7418d8ebb035a082c08c80b08417372c6a381251b9e082c14d83fe862715b41ce831b1d763ccc64784c30122363c7128a8507660c4a110c2c90bca15146cf8e41076608822f2cae91eca2bda27cc0911b1d0e760d2832f820e3ab413681d7191e08dc05d42a985220492110c2c911d22b642778ad6843f2a0c07d86b682e7126c0b9849084370e7473c4207884e12842918308840710b4412419f96da2f1c5d283c9171105163d58877085e2d520a0c43508622182060cdc1086610c443c40bd80f605c43028fbc816303040588dc504e502c61398d5d0f6e050406080b104da097c63d8db91d5a081c6cc8223043613e470a81451c0102c66bc8d5d005a05046cc80990182067c70d85fb1c022ecc2f985ef016202f20cfc0871ab902c60a68db918f602c413641419af236646ea80c104e602146ae819f1c66080c09040c1818237540a080851ab905d60ba8164828303046ea8273028236fc11080911c3505060608dd50116349a060c0c10281080e05b8ead193e06a404c831b1c5a00c405e85ed0c6a17c41a28e3517661d3c70041a9828e17f20cfc5fd078e038462d40c19af2051c756827304da04046cc80990182357401680bd0bda17c40438e1b1e661ed2060c11b1c6604046cc809904be06a401b8147008e01540ae80271b720b6c6df821f1c2a03047168f991c5e0ecc7aa8e87065d030601880c10bda001415485e5033e38020a0cd2702821efc10141419af2349c0148ead028e366404c87bf017a36e42f685f1000a17940a08e008bcb06b42f28e148f7f05740418d5c84073ab407e80491af236e404d802904da097c13981a9028e02f42f68083011a357470d803d0442))))) (q (q (q (ReplayFast.packedGroup 6 0x5437282530536005400c870700f21bdc1b0839f043e014c37683cf00920f8c37885910ce2112c23940498092011c191812702520bb405b817d073101e6256804a8033011c025801907e60c9200cc04700960c94129829b00960f8c00a86f1009601e417683c70dee0054129839f07da014c37683ab0c9e19a400c86e903d61c0c22587fe83d7176442240198032002418540798096011c19040758b0a1e62025c6e5002b00543d180750096005412981950f2a132c17d4075809600541298049008e1bdc03a83ad0f9a0fe42aa87950d2210ac1ba864f072a02dc14d812680eb00543cb804b002a094c03a86f7155e094c14d8e490d22193c2c98795085601e41ca837303d611145a180930efd07ae02483c50b42139c3ce40798f2a02dc62a817d0efe111427c826c80970054129804b00eb3094398404b84a60b04105401584a6309403a8253053608241f182cf002a170c25686f700f2119416a811104da15e42c1804b089607aa025c04b09ce135c3eb41eb84a60a6c02580471c0a07ac695420984a60a6c10f84ad0412150c1dc8223059f1d34160876c844712b4129829b043e08242a183b90092324c37b83cf04a60a6c1cf86c30096002461a85790b423c2c39b80670f4e3534031832a8413094c14d804b008e380c0f58d28802b132c10f8014839b037432085851791047606e86410b0a0e9200ac4ad00ea012c26784630a86005410481f103d60734166811d1bed0736025804703ca3db4701811103990826129829b002a07ac025808b1b8d005600a8463095a1bdc129807900ea011c232829b19f234ac237839c802b118c2568545099e01e403a8047002a044408e826d027e161423282090fa234aa0e6c253039a01dc004860b059e088c127820f0c25151625684630a86011c129829b1a51150e3e687ba873b118c256807900ea11940be82530092011c1ce829b02410e760be84630a86045c618839d0fbe0e740e6804b008e30cc7b684ef0ab61f6a2a1c2530092011c5bf44638092118c64944f98092312a1dcc2530096012414a87590771118e256807900ea118c1c284cf002a30fc0fd44f185661022267c25305360e7a256c4ad09970a6c12944ad87e60faa1cfc2530092011c0c7839e88070fd41f5c2530092011c0ca812887571f3461c425387560a4412943b980920f8c628421f87da036410f43ab985a094e12982bf0e510e7e0688120873b012402383b519bd0cae3e3871509be070c3e242fb98aa02dc0248047025203441e383df0d7e1e5c2198c470bd21bf2164c4331ee1094e17d82c900ee012c02386e104a63db217dc6e106561e1c02582fb0592011c7b68fcb1d6a13b43c1435f899637ba195c4c31ede0bea189c43d19350bee3b8878f0ba20b2465287790b590bd606c86f885930a4439682c10ea10a2e21e85b284870ac4159883c833f0a2c1218e9b04be16140cf80d90d3e0a6c16483a9008a009c561861285930a2c10283ed078e036474d820b0af213c42c1829b1d5a17142108441073e12e405d89af059232ac179c907166a138459742c985620acc41e881709ce20e2145c0d905361a7c74d857909e208141f681c30d6a025a05dc5830af215fc2c284d71e7602ea121c0d90d19081606c829b1d5a087c3738204843f011c62e420581b21a7c74d8585074e011414d825f0af213c40cf8205004e0bec10f8096844f0114309421f808a1ad40e4420b9d36161406c820b075217142c184b91d36161410586650af213c41108a6c84170a6c06c8ead06563a6c2bc84f10d3e097c2bf8585033e011410f82f714da0a6c06c869f033e3ab474d85850afe15e412f832b008a082c10f82f70386088646884ed14cd082e06c869f008a0a6c756832b1d3615e412f857f0b0a067c105821f05ee0bec533421f804e1ddc024875507da049a105c0d90d3e067c02284ac840b0bfc38882f70415067e12e8e9a81c30bf41f585ab0b82170c44840d388820eaa062c5750aee0fac33740c38bf2157a057c4a7034a12ea01ac0351cd502b604a8606812f025c7b38c811659025e59d8c8109d6241a04ac037009a39aa02fc27f01de061c057404d812a069402f804d015a04346478113018e076403d80d1027e01c40238037004e0b6c1338fc701b231ac13a823505160c4c2fe80c5012e387c0488dd8812f025c0698dcc812f1cbc16882210a8a025c06183cb1bad034e5ee863b1d0a02440428f391a7903160e1827c812b02b40d2809500be323c089804d01c230040688a8918d600dc1dc405f815a0a2c04a81a5006e011c06880c50486067c28e805f00de01ec64b80d3063e155c102821e80bf00dc0628243033e1474056809501a20a2c02f831f06ce1e047c7821f8bfa089a02fc0ad006e03141218113033e099c038805f043e325a0cfc04d01c206b40568113051604341898f3305a2067a062c0ad012a044c145810d17d63afc0e185c1142e0b640628ebf0626067a145c1150159088639e87351dca08ec56b416187962e7a083c5a5078213642be8585020d02b60568160839f17cc1b282f2835308ec12289ba82b7162c2c68b82823f147405040c5809a03840d640ad815a069404a8119009a038401b8047023e0a4414d829f1e66075c75e807100fe0314105815b03523afc1b58465030a073c20284ed06bd073e7a983e5026a) (q (ReplayFast.packedGroup 6 0xcfc7268655083a1d9c37e837518720dec1db80e31d0e0d12055c0ab015a13b45b58b76815b24641e6891a81572e441e583cf0c41012612d804901b23ca2024c0c3015a034c12d827f015610442908ca1070e1ec4000866702721a4410582bd07160cac02440ab800202ac255818a81a716d422e85a707f20e1c2da820b198502b606180ad077609fc222852100f214b421e85d702720f1c06980b30d6e119c7c081730006153c24143bb815a111406183870fa609fe2d184d504fe1342056c25b0b4602b414882fb84da03fc143427f83a600040c5c4a90c2502b603c825b0b46000413f852d0a5e020414880ed03160a24056812884ff01e426a81d5052209fc17d40498c82012453343a3903613b44284387860e13b458a83cb16110c1e47c83cb11ed0bee2eb80011fc60da4040818b024a00d4094427f80020bec07683690101030e3c480c284a30adc38c40c3818609fc22287d304a109fe13f85a700020c1c0e9869d070e184a183c5a708aa1a72128c6cd00021b1c0e9861281eb175c2e284870ab9030e00083c704fe0944061837d04b60c1c07a877308721a8c3b283a3019e16ca183c37d0b460eea061c27f04a20f1c03c86cd0002096c0618307019e16cc2078026860f0df418383a681870df406f83a30b8a170c061427f8b4600042fd40f5899a2fcc07a827f0eca309a1d1c3a3074909462d38b2309da09422b7c5c50b86157a22ac5810155111e30d83a885f7175c2ae85c51fc6041469842c98a5a135203ccfd90b4e09f422a84e9059213b42d380971256111c2ed84ed09d2000414a83f3032a19d430782fb105a237c48a89350566145421a837900f224841e58e8e80f3237c33a882d0566162403c86da888f169c22a84e90bca13b44958097059216240008ca1105a111c49086e901b224d446f844d0c91111e1ba84e909da3284416843307960adc7478914828702940a142c98b4e025c2b7845509da13a42c4893f12560b2449083ed01b2237c3518649088e24d2324c3ed0d46245449a85150c910b261648454895f0af446f42c9879a164421784ed09d216242d482c90d2212bc7e688de8adf115427684e9194220b222ac5a704fa169c2b786dd08a91b9607981068dbb025c07780010f1a16040d980ab08b2115c0ea808089e31464391445588aa15bc14a8fb288ab115436e449b816e15b222ac94309de249c37284ef194215bc2d38589012e1b0c2ed8001052a06541f9890f0a22183c17d893106f2113427888da85f710dc24d849508aa0bea307c1d50c1e0b42376c5a305091ba62da83f306fe1be442d82610db30bdc06b460f8b4608c430746d783a602aa2b7cca10add14fe22585890a7d1b2605a85548a7f3df429f833a8adf1b245e686c30dae2a74159842f0db23f3c05b8cab0ade0f1c1028b808daf1b0c21784ef0dae236c1598ca91fb2249a2a4c0e9024d14fe2a4853f1ddd1b9627786e191da0af446d46dd953a1b6615e8ae88657096c2b68291065609aa36bc4ef0a0e2512364cbbf09de24e2361c89709de209a35ccb8109de247210fc3870af9086610c86b910c1050610f81408d7f219c15c89888d7b0d8c5ef46b384421aca35cc219085e2c1a35bc37f1335088635b82c104411ade4f884ed1171082e3ae8449089a2c4a024c04904151ace4fc82c114d91a362ed87a88283050457c467b853619ca0f5c1eb10c210cc2148b0480c301844ea46718576238a329c2910ca519b62738b2a8ca70364756464986f213c2320c84b085e2992319c633086a10bc57d463390ca10b442f42658376009a0cbc3e9032d034e22080dd023a034c6438045140d089e59283cd162d01260248a49056a25aa02fc265044d0026004805e820f002408341878012061a05ac00901690e36004838c833f00240cf461b80121d6a054c0090151035e00480d6838b00240e2434d80120d32309c0090e49182e004871e8c0b002437945fb80121b222fcc0090db117ce00486f48bd3002438545b3801231ca2bec0091e9d15c600486ee8aab0024380454b80123b5a0fcc00903f1140e0048502871f00241c7454580123ec22a1c0090ca514ae0048c708a2f002438844f9801219ea267c0091f39132e0048e0c82d300240b440cd80120332256c0090e3511be0048d2288c700247d344038012335a1f5c00918e90ee6004879e87570024324439f80121b721cec0091d290e660048e7c865700242b8430b80123982040c00901010bee0048e50804f002401342cf80123912129c591079618ca111c2b1163d087e219843110bd0866219842b10c9082e758896a8413164c58f41eb884a1af203cc445081101de0db81f70a55012e27684df1201012615882af12f1011e0ca8ab68033002406d8df8802f175c71d400984a6002414e80090806005c1fb82531d32002439d87ad0ded005e0048e7704a5005616e82f08013005438382530536002410283eb0dee005437683cf0096094c102829b073e0fac37b8b51008e0c941b080488013006400a825300ee0f1c14d839f009612b410f83e30dee2d4437686f10d660dd42c88009002e093c029c1c30a3e13ca00bc253003208e400a824b0a361b5c37484f30572146403181b7043218cc30d400984a60a6c1cf80150d66162400c8009002e1bec274870304961b5c0e482b90a2e1a7c05b866c8033) (ReplayFast.packedGroup 6 0x2c4271840f127502c6058893e860713bc2738bc3079e2e12054c025001209dc024800101520a2617e80c3037e071c16786648217111c47840c3800212f436984a504f102a6004802506560c0c36580a909de139c5e18b850522163c27384ef0092070c13b8f6d018609545cf8fcf06ea112c05b83950c9a195466082828187071c0df825b0002169414480f30b3a16f413740a980921b2c012800904ee000405480090d963f642c78ca1052201240e18303004a09dc13a810b050612e42b685050b8203e407f82d504aa09446eb80c3088f138c47743d987b22542061c93f1242030c49543d989c6252a085c5830aea042c191430380121b2c0128277009200040548009060600941908276845f076411782248607002401283030d950cae19584ef09ce2e142158bc286070694181432b8656138c49d842b123d0cae49f842b12410c0e30481d884ef169c641890509ce2cca0d6c2b1114d057e5b684ef015b057c0564009809200240d682f9000214ac36541ad809206b425184bd0b46089a0d6c27706420022026c04d097900260248eb5009200942d38001001216f42e086cb06560c0c03f824f037e071c29585630ada0b3c58183f90522168c0d686c501f2375c1d4c8e309de2ae2181c5a306050cae02480090d9616f42664303990a2ff40ea85368013012462284a30972169c7ec8ca1001109de024813f004a0dc209fc357190902a617c852a804b0124000802501520714011832a8153012428d8025015202842eb836b1cce04fc126414187b60c9209fc0490a3600943678fcf1f9206fc063826e804b02a4024851b0002009421e8d37028204fc50e80d70c0904fe05485d70092146c09f8e670ace00040128d370c3609320a0c00d060605042fd413f8152169c024803f06c2146c0128d37087a000409f827705da12e42c084a701ae0ea213bc5890f66077c5ef8f731151077e47a84e715f9068e598850d1311050669b8001097216042bd8575088d04fe1b4851b1a6e00042d18ebf1cfe128c02284d703a60b3c2b840e386763fac28683e0804b009402481c3004a012428d806d898212ec614858300861a82012c04901c6129461e80250022146c35685a7007e01b405485d707b20ccc01181410d1616240ef88450abe0da475d853b00f61ccc09f825104ee115427381a313122bf4031886683bf012407184a5187a0bb4012851b0d5a02a42eb85a7007e0f6419981410d16162414882830e663ebc73283610c46094413b845509ce262457e8bdf10cd038e02480e30aaa3e9425a81de8aab012405483d901c6155400085571ca5155628d85d7094e0ccc2ba858305190f660008ebf1cfe01141ec802305ca0b8c001855487b3128c07140e98f261582054c04901d202a2137c00107b103a628d8001052209bc0e381bf01d230f417c851684df0a4425d826f01d10f661dc854309710e3617e8eea8667076411a8edc850b0bf41f6838c81d3000460080e90a85089e04a8bfc8253199c655869118be268a076c8390a3221d2071c51b187a177425d40a981c6169c024803f050a02a41138e6301da163c09442278b1e0f1c1ec81298b521a5c32084610252139c5928b170666219a094c81d11f20ccc47e40ed81da139c11340ed91f20f3447e40a985220124000812901d202a42a181c704dd02a675680490a3612ec2d380e3050a188409481c304b630f400780ed01de32b400080fb01f200ac05482810cda3db46eb88e28cdb32b47d784650bfe3e0a324c8a9103a1a0c47a4641937a238a094c5a70092038c142851b0c4200fc6008c3d0976003c14181d9012a39b4094462187f2096c340461b9f923f3c067830a850b038c024861b05090e3669b800109721604253838c8c370a542ec8f131f9d0a1614a8fc9037e0a14141460f833e0fe222ac8f51202240c22a88fa8bf7000426084bb0606150a051c0a304e1167618584a50959155e074830a8a5706fc309433388963dda142c23515060a1213cc4a701ad077611781dc81c7169c024803f0a363afc73f8fd90013011425185a30002002469b84d70806074c0718027059e035c65183328013011425185a30002003c182868b07f22c0c5fe80950056286c739800904f2049a266c4a3000212b2254c2b5056e20da22ac50b065a390a03cc3ed0d461b6442d4049809201e421cc43909be13b446e82bd11dd10e637084e715ce0af454d43b7879e0edc4ca441189be13b47a3840f879e247a1ddcae709ce23b2128c71904a20acc15c89688393009400881c8876f139c48e4387832a3d8a10bc217076e0c4c4478ca8842f137c2768f47042e2d5c4884313862624e203cc38700f10ede49384e717310e1e14a85d90d6a0e1a1c5cc4306b207ea1c3c28f1f923f3c1bdc2d5132603e414142178b4e137c10b431389ce2ef2025c04b0cda23fa142c5d90d76157a024c28500f2012400083130aae14bc3be852a862701e402487c103fb168c0fe42858b46012403c863f03fb096c1478fc913260a120fdc37f087202960fd80a503f909fe21584311219082e29684d08317175c18940e3859e1512024c07901c60122026c04d0641038e148825b0b460004197828501da0754071818b012a03ec0ef418b852205fc074825b00020c84192859d01fe077a071c3670101034e3fd86ae818710ac2258589062a))) (q (q (ReplayFast.packedGroup 6 0x112c4d341398012163c09c42038212011c021800101563afc73f830105f22a040df8fa1004d08060ef82b10445042669680468143063c77e4047808e010c0508fbf02520f9c08440a1808e108402180a10eae3afc43685d7192a083a050c0470b4e088427680a08253223c27680e384062434217881e814302845a0843510f90286219843110e5011e0948251008e04a4050800100861d5c071852f010104e62c485a919561a4418383d51ea5038e0238129014200240fc80430eae3afc17c82a31cfe0bb47df851b002e133423285c30c2208041ee80e2814300240fc80430a3639fc0df8fbf00f63ef40eb80a109aa148400483dd001232ac09c8307135a112c7a943d58c9e0cec61c89a28253011c0218e7f1d7e0c0417c829b07a9038e2c48cab0252199c4d1837706ea1a445c580e311050f560df80010a2d082615a84a909da205a0c6c0d90fe1062e15c82b70a5613b44bf4047808e02aa084c0d9021102ae004833d09da1012023c29b033e1764169818d05160024023800103163ccc164839d017a02ac10483a3096a0ac427688368413011c13b89af041109de004881909da210a023c19f008e0ae41598173914a13b44b84047935e011c021858900020cec348827706d6063405085610b8a14b42978f5706d617640b98080831b176400480010536062c79982c9073a063416a427784ee0a2e14d861884ef011c2c980090536062c799800105920e7405e8b1f01570f1c05585a109b2135a023c19f008d088e00488b509da272a023c04503be082c15c804700121624111876b0d0607dc4e54223836e151a105c0091d92280a0c5c0090a910426351836b0516062c22f83d5021215dc2c0820a8443111c219840e843316845fe41df8012258c27688a2834700041be82ff0f1a02ec075857c808f00247a48a0e808b002451b84ed1191010e0228277008a169c2b18045008e010c27384410c820aec4684043808e139c2b98045008608842c48218808f01140d180430446088422080470c820aec53440478b12010c3d981df1312175c28d82c5008e0a6c16c84f3047206dc39141a3808a010c1108589088215cc0d184e7043219c446842199152146c14d84f3036e14e432441a3808a3f0422085930ae6077c3d98633008600242c489890d7e068c48087210c5215b41e382050c82060c79541a3843227cc0d186bf164a2c2c2c983cf163d010e000804b038628747528e530b0612943508043018e009a2eec5190a1626c22cec0230a2d15ce022890309ce2cc22b8c521181d15b62c485a901c61a422b1c03f0095155e2158b1e8883002445c84e713e50116022800900c10e0e0df82ce823b110406e8ac3023a0e941c1830a875307ec35142238446261c285898a8447143428c8afe83d707ac43b8427111507ae21a8429169901160cf82211d6a01140f58b0d09de23da0f5c04503d600241d48223057e27da111c4ef00120ea415f88b883d7002411184ef03d619ec45c8593120622a447e88d1079e10ac1588fe683d7088c27785470b1206dc02281eb0c91151e00484908447002402289f70b2626342a385570cf626342a38d75164e10ac1118a6a8aaf00244fb859310d214fc15c8b1f0e6635d22aac555055e0ad44ba455593060ac452d4549817609aa2a3c547166e14344c645478a0e144c4c5453f886610c443b40458012011403041f99cfe06fc75f80010946168405d820b192a161c1c481f88a570ae415b88a6899b157c79984d4808b0024266804513d60b0452f44cd9d6a0882129c29b0a2d011600482210a3639fc2ec81bf099a3afc17685a7007e01145fe85730b8e10841298f71195d094e4fa895b0a1a094a266cf331e86075a022c221094616841058e7f1d7e011400480bb192a183225ac2b30562205a129c58913d6256c4f6883f0866094c3a344978862243a248c0bb1e150f862ec83e105a50886004822087c30b540c4839c822f044408b82d4845f2a24117416d896a139c5c2403d807a01040b643d9856a0abc45284ef12e90c1e3af83e10a162602085c10b09de139c57740498092139c2718cb712a101260248bd30a162d8214ac42f0a7d04fe21686ab0ecd0126283851116bd00960128b7b085a2d12012c42b1e1100263298025027e09dc00480490d960a4465083f303863f641838505052a0f6427784e7170a151c5cf840b16c10f66298845507b238e2183c13f00921b2c0e381bf004a09dc000826f0046184a0f5c1eb09de22a429c890283d72cdc53581f7131904fe02485a304b60024012829103d617042e2826d190a2ff420382370a6e04fc24b8111092107ae02486cb038e06fc14885a3001207ac1f9826f044e031c2a441eb8092128c25c82ed0b461b2c0df825b0002071c0c38ca11d6a3f6426684ef03d623dc454881d11f60c1c28982b91d01133602480251fb2128c25c82ed0b461b2c0df825b0002071c0c38ca103d62c347b88b1887b30f642928ee4896b247c271892088ab1154271891f079624a222ac921079624aa14ac5c1052a19aa229c3db0c2e114c15140fb9d2603ec18b8c450b8a17042038496888f242421a8820881f10c440f439591ca239c20588e881f731142e285c1080e1252004c2911d5a1b2c004809501f60a0a054c51f1f350026012800904ee012405483c706060bf419143038606) (ReplayFast.packedGroup 6 0x6fc16780d7078e038c27783ba819f0094277803d019e09fc48d842d1211033e00480b10176009427782ad007a164c2c4833b0d2204ec0688271037e16a405682191df63bfa058c0430162030e14283ed01b2171434a40b1804a13bc02282ad007a164c0f5403d808600f400082fd0a12306406180cf07020c2a01ec045008607340b0803d02d902ae50e80cb077217ca01ec43f03220344316803d04150096022802504ee002402280ab004a010c10480b1071a0e1c5198a09085a036a058c0ab028a04ea012c02501f602ac0228bcd0406164c0588e9d04022d5c11040b1840602c42ab8240809302ec791402581f6164c0558045008600240008049023a081401280bb01b63cc45b6821784321d3c77f4205815601140f5411d87da04720f5c32b06062c7a0b0c0d105363c8c0c7869f04ba097c0e3826f0b820b5207dc59301560114021858901f605841db818d03d62f3419d8691001216a410b86890b7e068a0b0c24d01f702ac0a2813b0b120124022827901560dcc217833b0d22164c18185a8815702ac0228277015601140218009041203ec0b0415f862616842038fd081571ccc055804502be0024399804301f605b20e6c733021e01140b6c2bf0215057e0b0816d008a057a0b6c04307e608140e641618b1e010c1f98001009205840688191087e0474316803d02da082e75a806882db01141c9816d08160e520b0c0450b1201240a2810f02c209e40b685a9086628a20e6c0450b4e0a6c339810f04f9037606e81cd1792071c1c140db80923ad458f8045001216242b485930416290c4b289d10ae23bfa01ec301007a036c36941938cee0c5c0c94395922a139c5b04373927e139c5e14145808a010c17e80c3037e071c00082cf1832051400480d707ae082c1e38049163d035e17e83a70cde129406b4049808a012475a899c844324542768b5a840324ac2768b9a83af0de42268408821f0114021800902760dcc75a899d0e6603ec08784ef04420e540eb88bd0576234a0ebc775117e0aec46a410f8012010c022813b06e603ec3998eb50b1e08044ce83cb163d03ee05d85a11dfe086411b81d7034a09ac138810f01f50f2e3d583cb08d50dce09d83078e6602aa120cb8109da24820afc5a7057e179209dc045008600242c4800110da0c1c75a899d079e04ec27780bb02be168477f82190a4208dc0eb8021037e02bc2488e930b7a0bb41f5826b04e20dcc05b81131f560d84161833b0ca21a141cb854d115a0904473415f808a0c1c0af813b09de3ad44ce886d0777162416180090d26311c72488be8277010c1838eb5079e01144ce886d0012162400083bb0b423bfc10c80bb046e075c01081bf015e124474985bd05da0fac1388373070a02dc1a082c308e219441cb8a7d16f621fc567813b16e50f3e0e386d087770024022820b16da0c1c75a899d10da2c7a183c86d008a00241db84ef09d224e44a286b9118a0f3c18343b790da011413b859301620e8e1d18b1e8163080c05883cf09da2e02101c203177d0e8e0228bcc84f309e427184ef10510e4e5cf84e712550e1e51983cf14250d5e4d088968663108c43842018a7e0802189ceff043208dc0ef43078b263f9a156c5071d9d09e641684e7113508260048209119509de0048a3909da232a12cc927079a24e210bc21709da24fc1e6892a84a313bc27483310d7109360228942842f2efc1e68b9a82c3115427381611709082e2c88593143d08262738a3e840713b449f4201968a10d443f41df86ae14da0c5c3d70d3105ce17e8e5281db00040764045808a010c00080ed008a02ac09bc29b0d6903b60e281c30252031c138404784b20ab2022c04501da010c00081290012011c791800b0012139c19e41298b06097412f8109877230f2076c047008a34b421c40458086011c02285d706d60424422851b002e03b42ff41098156011c022804301db175c1b58387032a171424c8743002d011609b8047008603b41e38109033e05cc022818b041101160cf817301b226bc09483c70086162400082c3042e0afc27d837d0d320bfc17682f7008a06dc23141738776137c27688ee808b26bc0048589008a077c13b820b09661c8c1dd823b11890426000851b0f3634dc13c864281db04dc02180ed0f360bf42c0866481db042402381290b1e32ac07684e702e615b44898519116105ce40f850b105504de2d3813700120f9409b825110da011c0048cab060e0afc19e84e70bba281209bc173008e010c00081370a360a6c10041378822169c1db813682e7010c0b9829b040503b607685dd0ada2d7a101c51b0002080627981c7037e1674137417390da26bc0848caa827325cc13641379e8e0c4a084c20105820e8c15c8172808f011c02181091f7e02aa023c047008604dc1018e7f00863afc17c80470272000459e87450615088e1118a0108622832111c42d085627ea101c109015504e60238139026e010a0fcc26b04e6036c2374019803209c20b4c01908de09b209cc10900120f7400480470212010c000820301563afc73f81f905da0c0417c81bf0b1e009c3a285a90d2e118409c80091cfe000475f82f9037e00640fc851b0946088c73f81bf1d7e0be41808757094600040408a810a5e15bc2b0816906c205f426884790725088e799824d150214bc26684d30c060e4c0be84750892)) (q (ReplayFast.packedGroup 6 0x2b2214ac12f0ec10a2e16088de84f308e413c42878bea042a130c2ef072d01e61bf826100f1037e0af80de82b7096c05d40e18846056a062c0c501c10a162cb829480933284024427f870a114a02fc26700bd03361bc80cc84f30a6c346411f8496047a13bc0f3050d01161d486a310b60b8c022425d980212ea115c51f045500662c184a5094e0062098c5d70261035606a85f0836b150c0da8186836306c42a1807103b106a6417891700c622ca06ac1a915ee06a412e40c7818e035401342719e962eea12fcc631939097611e898484b3072c546425184a22234213887884a310d42148b4e8153092c28e81c3015218bc260424f804a0612126c1db191e3be2121ca1504862882084c1bf0211090e1e48a34815b02b44a0892d0792248a084c5430211090611e84f084530c7c1a983708443227c2178bc48417082c42e82b314b9087e74b8396843708e46da4213913a10d45b1420f8b1616e2106c9a5168e018c440420b856e0abc42b420986c608320fac36303e908062188a7a826b04d41cd416982d226140b48200840b10d40318214814b2f2c78080a483f307e416082bf149507e64e082bd13ad025e04b81f917a1080e37182c11ea6293a100c2b7107907e6287851516d107160e28b75085222020f0ca4d057a0afc4e141c184261c9a0bac3ef074a170c2d7416985720ad442e40978a22143c5ae4077885e2d2201ac6ff0f9e20041e487e080570a6c015819b006a00ae0158ca1012d00ae04b829b00ee00ac0e18f96805700ac74c86b2825707e40dd81c102d101de04b818f05360b440038097053604ac03b801101a23e5c09085e102e904ae04b8f230af20a6c39586b2812f1ccc14d817f012d0446121871710ad025e04b8fd90055025e0158e9904023de414d81e1012e080401586b3094612440208267037e070c5db812a812f080414d809704e6044414d809703c302ec13640978402080c14d80970223323c7b681e0812f0a6c015826b0b0a15e404b84f30b82044416c4203853600ac06380d50a92099c101800703861aca101c5a10b663c1c0954111822203e41e0420180563a642ec802b0402169436242018406176414d82d5033e00ac102845b04010816102826d0b0a15e4508420581f204441de420385160a6c125800707c10806221820f0d6507ee35081c30b063a920f0c9071202138c482412b8d1e087c013402b8056034414d87bd0056107c095802b0cf6183a095c02b0536063c095402b833e00aa0d6cedf0005062654182d2827313242628e06824f0a747f6872a80570a6c015819b006900ae0d6802b053609ac7e485831c4615e463780bb009500ae0d6802b05361764136857918de3bf40c4819507f2049a015c29b035a176406381fb0312065408880f90c3a2c0c01582d3054a0a0c09c8fe1073a0804101804b0a36083c185868b0732110c19b81e0840706b414d82831fc217641698249027215642a5839f0ab6110c0f0868b0d6508062ec829b05a60a0c7f082c9073907ee14d86010359049e756812680ff01fc12786ba835b045c0d68b37120613bc59c41279f0a049a0ebc2b303ad07ae79982d2835b00940d64035806a09ca0f4cb9d089a2ec20e6c917065a24da0d6c733035907162198425111906b614d811716060fe459d8b1b165214942258e391c6e068e790835d08c906462648e0682f72f3c5ec84eb12a505b652282c11551045e2ea829b1cee1cac2bc811704d905861ba85b70e95057e2168427086a22120adc429084e21c202cc05900aa08a20a2cc9f1a1904e630f813881f7070c07d413b82fa126208ec42d14dd043e0e18c1d0d5209ac17c830108dd02ae0e182fd0155042e1148da5045503ee60e851f0976160c78c84ce8197307406581c481bf0cc443740ab972602ac315858301bd012e02582f280f3095c03c40e385ca086a06ec0230e89036e2c4815a81af10d434d40cf8a161982066c4270611030e218876a815730742f94077819a07e2022c1fb054601f44b9838a804b01dc055802500870a6c029403d83d23872012c0ab00ee009402280430186058401e40c3808601dc055802509de058425a881b05722292055c077004a011402180c30a3e000475a81c30216130415b8301015609e2061c025008a155427783d9035a233a058c60903bd01de02285a704fa002403b80b10186012403b80b109da009402285a70bca0abc46f40c389da009402283570566237a058c077008a00940048a9d055e0acc5748049112d01de27784e9004a01140048077009223b415788da80ef13bc27486c30566236a01ec03d10aa0ac441d403d85660ae44ba40258012009427184ef007a231c004803d00ee010c0618045004a13bc05882ad021e057c45e88bb081622fa03bc0c30086009427184ef01620ab401e80090b1222f446188c7119210ac75a810f0622228c05d816102f622d445b80771e61030e05880c3008502c601e802509de13a400488c4807b00f40678593004a13bc2748045179a02c406b8b1e816302c401e80db019e009427784e904b1036e02280430012169c34485bf034609f206bc939085a243a058c03d004a011406782510161033e01e8306816300f401280b109de13a402284970d7102c601e8593074500f6067804301623eec2e2853505fa3a4c01284ef055a00f400083cf01ba) (ReplayFast.packedGroup 6 0x11441de8101092900c61f1831e805f009401d4029853600ba010c4c70321006e011801b004200dc129802906360e241348e0b049d00a60148037005f008c00d80210a2d00a61f18028805b2e2427289228053025410c8269022603ac7e984d90af230f4350853105360954012803b01aa1cbc073401584623f7a008c0250e5d00160088dc7002a0404686809d1ae200a40178147005a00146ff82e10022371c041870d1a9a17bc0ae814c805f00b40088dc7002a00146ff809d1ae2040468681051c06020c6a68f550c5e18ec6fe83fd072200941e9402d8022371c00a8171075a00b470183af1c0a00cc0188015002200bc6e34033805a380c1d78e050022371c00a84851c0200be0478150805b00446e38105002b00446e38d89005a00541d9811b1c0500560028dff1b123d5404e80151ae100b66c480051bfe02746b8802d1a1a36241d683b507663814701802f062900c66268e00805f00442408dc6805b10640724011848e00b400880851a9a022c0a2402d9c0600bc32c809d1ae200b41658dfd072211b41d783d0805f0b2c6fe8167005b00bc7038e05005a05f404e8093010a02447008d4d1bea01541c78179024900be1528223005e37f47028c7f012638041aa8a8106321a94241836c805f00b47018085012235346fa802f0c6218d41a2402f800a37fc16f809d1ae20aa425885f71bc900b6702824706aa00b41b6847f048d00b61238011863a088a002c0111b8e001412340159d0e0392002c0111b8e01a40024011813a35c40088dfd0062001463f80151a9a00b41a9848f0e3a0dc418e80331c0e00bc1a2403386a6154c2a78f89013100be68686270bd6023402782a11be900b67008005011e0d1a00ac357000900460958d4d011200141a98317010d001600a8d4d002200cc03380051c0a380c04e8d71005a36b404d80151a9a051c1a6812b1bf900460028e05005a36b400a8d4d1c0631fc6868201011a022c7008df51b8e0d4c008814702c60ce42ad8fd680230ebc04e8d710c5e00946fe839104361e12002c00500223c02002c02f1bfa0d6404e8d71005a36b404d80151a9a380c0338147017e17b40028eed07f604ca0a8c1011a1900be00a812b1a9900b60168e01002a35340a8815d005d054600a8d4d005a38042fe8200805b00546a68353005a02660338011054500b600a8d4d005a38141a98e0302ba371c151846d013a35c416d82e31bfa0e441d7830e805b10540bb848d00463ada00ac3370576027400a8dfd02de022200ace03020236241d9809d1ae20e4400a82dd013a35c40be8c7d01320ecc1ad85df072200b431b863b06ca17bc1fe82f1017e0f44216834902a23a7a1adc3b11d0e1e121abc083068d059e31a8784829b17246d6412b8c5e016c171812b1501021e034871d1b8d01a61a98c7f029a022c686831d18c20dbc1b68e05010e353401980690a6617f20a6c17d044636b41a9809d063a31841b68e05090e05346a6803302ce019a0b7c2e300720c6462c4087810a371c0b7805b010e37d41c785cd1c0d053604e8d7108d2053419c8e03091e0cda19cc09d1ae2026c1d7844f07f60ce46fe834d8f0a3c7c05f434782363432044c0891c010cde0428dc6862b023c70042cb81163aec68642bb8106343204ec0d10bea0274686810d1b8e0a960428d4c854317dc0f2424781263802111c08b1a1900be0498dc6802b177c01783470029086e7ed83d28403023c68640af815e3bea09ec58b0a1e0c5208ec13d040221b4650811d044504f6012813d083e21b2109c29d0e71047615d811c84032acc1528ac0823b04741008a72823b10ac08e421183863a920fac183056e13dc23882cb0436359a0cac51103e900ee552803b057a2bc2036c1c300d9032e12385c6815300ac06580a880772a9401d82c1148100ee6508fc90076070c13e803b02b30a3c35a403b9f9206dc7e780b7129e0a3c1098b63154a227415989b50076018c60d824117ae17640318519068213c423882391d5e05620c2c2a11dc504662eb8119030a3aac030c02b00c1061601281190056084208cc325004a124c086833702323ab413681950af23a9c0c243378336043408c8272861b112c4f2876682eb0364186817486630a7c74541878b3631ba071c25b0b46128c343829304aa181c64c85ad037e071c50d85c1030e12e40718f1a865700ac3c8430d8b0a3a82184c9a9047624d2183c3070a36175c2ae835b17de30f40988bf0860f146c181cdbb133226da0e7c51505de32240db863f0f821e2c3bd83610a4207cc02e8f3f0c8e0d42069c06b182d01961ba842b08960f243b380d30cae1abc32789fd0062019418681ce85e7163473441df83722332009c02b0026238a0e0c1c1102501067568041037e0764256404d83be0132167c2cf16010b9647982bd11c10b3e435898f04ef08ec27841bd837a0b3c60c40e186020be407083b883b312942d2840304ee009a070c0f301c20d340ec41bd8a3e129c0de84be859f160465e82ce81c3169407042d99f7a3ebc23341d38432074c18f8da70dca0ee2169c4a10c950ad635a899285073c4c1414263905e0acc470415f8c7236a2070c2631da5037e2c5850f01bd034e069876681bf1664293844b1e0501de0af80df01c201da00acf8700290abe2da86c880f316d403c42ad80f601f429d42a58862)))) (q (q (ReplayFast.packedGroup 6 0x6dc0fa407185ce00ac55a406785f22faa02dc05b00ce294c1098a95053a236414b89c9008f0934023406780ce040a037ca1d00db0a1c0fd406780ce002454c406794ca0a4c0338ee315260a4c2cf89c5152e137454a406791b22994149859f138a2a5c12282c50ec6043c13480e309ca2a5202dc0251531015614f8174807f146c3a94039857a2bda00fc05512cd005624f820e801f146c098801507d20fd41ef806f0a36003c2ba84b9003e009472a8b6f05da0f1c01f806d02d23bc4033401f80de00aa007c01507d201bc28d807309723a3401c8071060a007c25d800f0d5a000c28140398a3601cc00a83e900de1ab425d868b07be00e402d80030b0e099c090851b09723a342eb806d04b602e405e80f680e701bc00a857b00560fa428d85d700da02e42e385ff01e901c67e184ba802b0cc4012851b00e212e417685d7002a016c24a843d00de10fc249836100da2c3c4358b01131e16345ef407180b601bc01c85d7002a146c2ba84a70b56128c6b9832b093a124c1818333004a00ec4838b2116722c0419689470a42189406683af03cd00e6037801500b6146c2eb80710976394c2bd85830aea00e4306843d133d01c60cd806f802a016c73d40678d4e3ea200ac0150002146c2eb806f00e2146c2eb807d00e6019c75a8e6480cf3e04001805b00e20b5c033407380e2146c2eb855f1d6a0ab2038c01500e20b6428d85d70abe159c1ae847b019501c62eb805b1df901be7bf8398802b146c2eb8001002a115c7328f810a36000c241401588ae116428d85d709461684037839f0a5e00542af406f88b2146c2eb839880cf11ec2eb8c3b1f79016e28d85d700b612242e383070005016e28d85d700ce121423e860b0ace157402d80030aa1019e033811880d315d463640678a3604c42eb83690916032a02bc1e306bd01560ef8a3a80a300640df801707720c8a027c3c90b1a36a4049823e808f072c00240418b3e3c3a01bc59f0b62096c2cf82fa80630934002402180422dec0188b7d09de246a018c91b00422dec0188ac909ca084c5bc4021806e00845bb891b00622b2410984e116f100860188ac90bb2146c01b8297141a084c7db88ab004100de0128b7c80630af453d4021853a001200ec019002e05fc00080408033005c00d8e531c4639fc28d83010032008400e81e504ba03cc0d8401d8042006400d8e23094e39fc72980170062007411a827b01d100c600c8269004a006c73f803b1c4615ec2c0801703ba00c40388073102614ec294814e8063006c73f8e230b0215ec0ee80211ca60c042ba85830a8603cc14640218032006c71184a70aea160c2c08e530602146c73f801703b6007401b85d90496001c010854300fa0d9c1cc80a30789008601b80170032006c71184a71cfe076c00e85830496001c0ff82490bb2394c28d830105f200842ba802504d200c473280810f2608cc07881b4806f005c00c801b1c46129c73f81db003a0794729830105f200842c18f3107c603b45f48fbd0a86031c1668122806306747118e530602150c2ba858101d60efa00cc3e304d2009400d80171ca60c0417c8021003222cc71187090a86129c192879306ce35cc0788233075613e4317822a80430dac4ff8324803300941348917003605cc49184310b1a388c4a98e7f0076127401087090572006441740218a52245c285864b03ee238200dc02504d23dac00d803112a6255448b88b3009e00ec01b84c10b8a14d44918021039a1e8420b88e105620bca010c02504d200c448b80370982171429a8923086216342e084bd094a254c4aa804f0076148c00d88b304fe25041b18769004223ca01bc269004a00c44a98955009e00ec29184a1003622cc48b800105da0c0417e82f91246163401b8047105e255406b83290c2e1af44a04047870a00944a980dd0876150c17484cb025a233402388e0806f245c21882ed12a6255429184a1116624dc01b81cd06ee081c067805d03521e84222812d0cf219fc33e865109ee106c1cb834b016e25040b2819302fa315c479404f84d200940188953122e255400080170b423bfc74986d1188a128c10c823705f216f40278385126e0c4c2b58141128100c6018801706263eaa027c5450ac900c60188269002100c600b804f0a6200c2027c01b002e095411683c309ea053a018c03103e207b468340319a4a07bc6f6401b84d2009400b8a1d182a3a9428f82ed06020bf4251803b045e006c01880fb1fd100de7b5895312aa245c0e685230fce13f2018c05d1ed607cc10e801d12a6255448b89230cb610c433e841b069e0d4419481cd06c6185c4a0401b8a3e287408540178002005c00d803106020be408985f88063005c00d81130da5008625e85831e15006e13480250062086401d8005003614c40104031802e01441f18031063200dc0e98548806f005c0288031035e03840ed4031897a3a4c25381d903b5006e00b8e531c460c0418d858309b200040518542802f025410c8017003601c4039853a803700c400d80370211005e018801b006e042401883e30a36005c027855d1d7630f42c084d91c1603f2027c3e300e601bc02d80570b76170c04f83bd036603f2018c09504d2013c01882f900360c2a018c26900620254027c6c70dce00ce012815480630f8c00d80370a8612e42e085c500620c2c17582291eea) (q (ReplayFast.packedGroup 6 0xc020808f0132018400c8f61002e01a408e806f0b160afc4be8f3d0172006c2788abe80df23044af89dd144608ec758818316c901a603b8a248033023c00b801900de2b7200cc01900d2006404782bf09c2289a00cc019011f00dc04c40418132005c411888710b20afc420868709d6222a001c09900c2005c0018931110e2d2c0208a2500ee02cc5d6407784260afc56e404192620a5c3438add175e091402084c31e8a02fc1e3820880831a1c5d7893109ca2eb2001c041000601dc04784e1176901de27584dd126501a62708ade800702640308003053e3292001c09900c2000c01484428007147442680031eea3b7c6a04041813201842cd8f61008218f428e8443109a000c7978eec808302640308f6100ee084c048804110de242c55f8b4d1692060c0344041813201847b0858b014e02ac411808f125e06541e38041012902ae04c80a709d6026403082bf053228aa053c21311d613ac5704099802e00940488bb10b16026457180ab112a2d3c28a83110802029c0cf8b7504e2073c5dc40a7804a2d3c00b8bb10b1624dc44689ab0372029c34140ab804a02645718279004a0264571801717620184055811f04e102ae0128017176224dc4d581b90b1622342788b4e814f2a440fb8bb88133009415e8a9080df0afc512401b817a032200bc0170a3e070c0374017804a024400b806101321fbc4d5888d126e2eec0558513047a07145ba858d05861394328803b079e2d3c27881b700363a4c17682f9043e11bc793409980c2005c78b80a705320262053c061014e23ac272819915bd029e03082bd057e0a644e3409994560afc5704097857e3d4204ac2bf1181006646082bf11d5005e012803f002e00240158ed8802f009401f8937001e225444689ab012202ac5ba858d0dbe005c2ec8ae30476031200bc025007e22340558b750b1a003c5d589ab169e1c840318443112a146c04c8a91171e0af400c801715c639740d0866281231b0404a82b311ae29440488a91052e02c41098259138d024604a82b311ae02442768a8a812b1b04048882310b2221c04a84ed1119025641182970162084c42081cb111102463608091004a070c04a82b310b2049c446409594a2049c5484091812220d4159896e81230ac415c884e80f70b0432989e880e306e413b4069986e13dc04d406180120182026c1f305a5012e50e81c303f612ec25280c6807f045c343804d0096174428d803f115617fc14f8139001501362e8851b001e0a7c4298d108097174403482108027004c0258aca8027293402680131599012e0258090809b012c56784e511cd012e0268ad100962b3427388e6809b012c56688e70d0e02cc4ec404b830e0094568401380120a44000c001002607542518c3d009a3212009c5a317f9000617c80010602100c2d184a3010e181c113817f096e09bc053826c8013096c148826b009601040db8ca1002600ac329800915762c3c2c682cf194200244358653161e00ac55d82b7036e070c0388b3901862c02025c04b0522025a025c07b0522096c13685a30b3e169414880130056045406c8f6d07f2012c12a81c30825012e2d1859f009501ee2d285a30b3e3284148802b012a0a0453b807b01960fe47bc804b801e012a065c0d9032e048202ac32102360c7a014c05501b225b2006c00d005103261848ae0818b2eac0a98ae2817f2eb47b08ba6817b3c94457897c8173166c75340b3839600c614f803081630a741098030815702ac1c6828904ae1c9c36a87ef0f72070432240a58b1a172a051c21505e614042f38342813f143427f409d8a0e0cea04dc58b196502661e48e5e812f0cbc07f8eac80b3096c7e4828f13263aca013c37d0cca1a2401382f706fa0bfc2e283a100b2118a013c09700020bdc1be82ff013206ac01380eb0dd5026674e83d7013203ac0648d3f0166324a04cc00105ee0df417f8264812f16d42df81ad14ad024e1e48e368103084c7604065856610bc22580650a220d8c04081811d3d02060c083ad08d2026422e83fb00ca14f465382b30a220d8c04085270b2e112c217809318ce3dec1ac80971961026615980650a220d8c040852708d20eb42cb844b085e024c29e8cbb030211dc1b8866906a6197c65a87f5012f0b8419a85e2810314f4217844b0b2e0eb423487671e061ac423084770102051c6538cbf06ba11940bb8c4f0292052c61585f5183d024e29e85251e06020465381a3197d020666280b1197501e62c581d680cb01e4049806501020b040c28a0507ee3aa2040c09300f20a640fc40798566020403c809700ca00ec04d8099168d026e159842f0896165c1e4809b0cd21abc23985cf0a82013a04dc64f129a30e42828748812f0acc04082bd00562b1a03cc2b3010210bc29e8b5d012e162c06f82c103ae00ec5058b4f009e2d1c03c8b0081330acc2178741013204bc51e852501022d9a04cc2a700122d3a032c2b3085e149c2ca80df0d5e197c3fa808100ca02645a78b5d0e822d1a04cc527085e0acc06f85950d5e019432f87f51e2e026415e8abc813303140c68b4a80cb0b040324093857a00ac5564037852600da048cacf09d6239a047c08f0516232a047c02512aa0a5c25788f0811b089c622408b85fa06f2044c43104c1021e25586d6810b10940d3408380460292040c3cd050901f60e3810880e7) (ReplayFast.packedGroup 6 0x3e4300401b800604dc02c800700560f8c00681c9003616142bf857900be1ddc1938003004200aa00dc003026e0164003802b003600861b383e08037000c015826d07c618040868003064a00aa008c0110036033c15980b08037328408340178536000a009c7330005004606b80270076004400c80c3036e000c078827d002300ec2c6804b01ae10c40018011002e031400982051cb2033c0db8fb8802f000c0e18fc9020d004611c804b0076163406b84310622105c001802b0022005c05882c100360262009c013004d005e0628017004d0046013804b0a3e3ad40e1802f002201341124017805e027c009c1f70161000e0018013007202c200ac4eb0031004e00a801301b1005603e801381ea009c08a80c1009616342928013002a03fc053809d0d0a0afc055801701260914030854d09ca0d84020802e802f012c2c6811501fe030404e86290a4a1a140728597027e3c0c02d8445020a09140308c37008e153200ac0e30027009c0258003022a030407f80a508e20b0415e80cb012e020c00981f303ee0aac084849b02ae01742758c110031004e17984170a4a1634387865b003200bc75a80bf01aa028a004c06508620242001c009002e006406d80130152038c08a80c101fe025400182ef0169000e025833f083a0d04054851d057e02ac24d80850006016c03980148027004c07a40178a3a00ca009c113004e00240098019002e06dc061811501fd005e365824e8027147403640038202175c00181d0801f138401740098096041408a80c101fa002400c80db001e004c06c80bf05de06e400a4013822a004c15e80948027012c08a80fd0182002406d81050032046c1a084db057a018c382400f81be031c00980710089002608a80fd020a012c0078009018e004c022810b004208ec07d818301a601ac7de8c1b059a3032004c115020a012c08f800f01fa03cc065800901c2013c148801d002d047e00780fd0b1a046c07dc0c1067618a415e8f2b012a060c02d40f384ea093a025c04b01e501f615e80b480db28740e180fb00d9012e03e8121023e02d2019c03300950486089811f8a16009a08dc2bd016504662728eb5005d005600a8026822b32841274113857a0362083c099058202c2031c0b300c602d2001c437000504062da800281e33f242484081807e0202077c42b02c1013e215804e819b0f2418640a38862028a060c10101820bd407840b981c60afc055408780f20b04049404187c603bc6d38087020d009e05c8027057a0332012c02500810066012801880f7009403d4111804a090a085c025041900e60128038803f009400f402d804a00b2084c02502d5041601282e4820700941314101804a094207fc025041503f6012816881ef009408840d5804a0352060c025018103d60128fa881e7009477840f1804a3ae2076c025100103ae01287e081d300943e740e7804a2882072c025150d038e0128a5c81c3009457240df804a2d1a06ec025141503660128ac681af00945b440cf804a2282066c02515e9032e01289e8819300944a040c7804a2692062c025137502fe0128984817b009451a40b9804a2aa205ac02514f102ce01289768163009455540ab804a274a054c02514fd029e012876e813700944b34099804a291a04bc02510b902560128856812700944704091804a245a047c0251259022e01288b2810700944794079804a233203bc025108d01960128922808b0094440403b804a2e22013c0251552009c5c380831dcd009e012803b008a2f1403e8065113e00ac55480770006204c013808b174601e400c4083804a00ec0228bc500fa2aa403b800300ca227c09782b30056204c2c6861503ae11145d183db1f921b3c7e781bb0bd22f6a022c02500ca020c55484690089020e0128aa900760b040ac8a4480fb00947b580250152097a03bc03b026e009455480650b6a00ec02285db086e30ec0bd4045804a2f64015803b008a0b040e18fc9148901960128ca105363c8c4a98a4502b6010201dc02502da00ec03281fc80770094032801912a6138401d4065804a003414d89530056204c032803b008213945228bd900fa3f22032c025053600ac000816c808b009444f82b30442006404d84710b162f140328ba300ee2e1c01383d713722d9c02280630d7a000c176812f1d8e062a03bc0250442227c1598019027a19745e2806517460a54001838507c600947058ee680df06fc3098023804601f40e440699f923f3c2ec837a808f0d8409d401b851e000200cca9f00363f6400c401b998e2bac0238a3b1f9e0a3c00d81e900062a7c6508899028604bc6de873308b9006e034801b008e28ea00dccc715d63f3c1478fc900ee006c2ed81890505006e6638aeb1f9e3f241478b9d003601bc44c4077998e2bac3678fc9051e3f3c12d801b1132202403b84370dda069405a8083055d01de6638aeb1f920a3c7e78b9d00df2a7c5e0806517a2176415a828280d3011c7ec8a3a808f0b0454f404184ea011c01d401b953e328400cc2c11475005e0128ad88007006400180171eb50066015801904d2006400d8f6100060fc44e78adf0ba63aac47580b313b9006e001801908ba006c5698adb089600a414f83f70126004a00dcf170031000e0018ca1012d0066012800315220b046508a2c802f3284001c06101323c5c04c80290122))) (q (q (ReplayFast.packedGroup 4 0x24c05a80a90b1a025412084e5036e03c40174011801e009c29280a90b1a004c004804b08d20044342833b01ee003c00a809309d6005c00c4011801202cc0078093047a012c008854c802f024c001829b19423ee4055821700490056234800f0026009c29280a901ca004406640138182000c33d811c8013005404380150122019400780090026000c0258fc91f9e070c05b80191fb2023c1ba84dd011200bc20e833f0092040a00ac00f002e3ad400a4017805e005c00c84dd001d005e02180028027003c2c680db02320192008c05b06c602d2007c0030022176402580170026006c0108273016e003c03280c9015a03bc047400f800600ac09b8fc9000e09ac09480190176003a010c011002e004c001802b026e00840038023006606fc0e385168067004400b8013006a006c08e80030bb204dc02580db0066022c064808f02be0ac404940338022005c0098021003600cc0738039017900ce00185d9004207ac09b8007006500e60088003002e004c01a80db0bb2047409b804b02be028407b4035800604dc01080070bb207ac00d8111015a00ce01282c907c10086001813700d2000c015813700363f3c05b806f0006176402580e901da00d407780ea8037000c015800d07c6006c028801d1fc1006e001802b07c6006c34f8f0b00ea) (ReplayFast.packedGroup 3 0x40018ee3001500264f38000800f08f411d82c680071014270833c8003001c15e80010006194c05c40078006000403d80e28007067c000c007000600ac147800d000200bc004801301ee003c29e804b09ca00b400e808f009e1ccc064400d8006001c7e4825b051e0024007801913261374376802e800f0024009800f000e036c006809b00ee01e400f824101b900361608010800f005401780030012003c29e802b000e02ec14d800d0e6609ac0df830b0772019c2e0807f05aa0dc402a4015801e139400882c100f1004e001829b1f72063c06880a10c0617dc16840118006004402d85db0142000c00780090166)) (q (ReplayFast.packedGroup 2 0x20425185c11eda02bc2684007800200140038003007e0cf4005800904aa25ec0e180570061002619e8005049a3db2002c00100520784001803f067a002409a8061021e1c4c00683f704aa080c12683c9007a0012006c0010b3610342e0808c800f000c0298001000600fc19e825507fe001c68f400380c2) (ReplayFast.packedGroup 0 0x20a7c0008117000200dc000833d00060014003859b081a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25102 : (runProg 6 (evenMask 217) (s25102,get4 s25102 0) p25102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h31 h35 h36 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25102 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5457 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2306,Z6016,Z2306,Z2306⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z5019,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1387,(R Z5551 u93 93),Z1387,Z1387⟩,⟨Z2487,Z6428,Z2487,Z2487⟩,Z3820⟩,⟨⟨(R u76 Z577 76),(R (R Z5133 u36 36) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1754,(R (R Z5661 u36 36) u102 102),Z1754,Z1754⟩,⟨(R Z2743 u61 61),(R Z6796 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u8 Z773 8),(R Z5243 u117 117),(R u8 Z773 8),(R u8 Z773 8)⟩,⟨(R u121 Z2117 121),Z5776,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7194,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4911 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5479,Z1114,Z1114⟩,⟨Z2348,Z6084,Z2348,Z2348⟩,⟨Z3594,Z7718,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z405 1),Z5054,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1439 76),(R (R Z5577 u93 93) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2518 57),Z6524,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨(R u76 Z593 76),(R Z5154 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5685 u36 36),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2825,Z6834,Z2825,Z2825⟩,Z4236⟩,⟨⟨(R u1 Z828 1),(R Z5266 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z7289,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4504 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4958,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,Z5501,Z1197,Z1197⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,Z7845,Z3663,Z3663⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5094 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5601 u102 102),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6688,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4080 u102 102)⟩,⟨⟨(R Z649 u93 93),(R Z5176 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1923 u117 117),(R Z5711 u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2881,Z6928,Z2881,Z2881⟩,Z4342⟩,⟨⟨(R u90 Z907 90),(R (R Z5420 u93 93) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2239 u99 99),Z5841,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3201 126),Z7384,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z4992 u36 36),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u121 Z1276 121),(R (R Z5523 u36 36) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2450 u127 127),(R Z6312 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3738⟩,⟨⟨Z493,(R (R Z5113 u84 84) u93 93),Z493,Z493⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5629,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u52 Z2670 52),Z6756,(R u52 Z2670 52),(R u52 Z2670 52)⟩,(R Z4138 u84 84)⟩,⟨⟨Z683,Z5215,Z683,Z683⟩,⟨Z2030,(R Z5744 u102 102),Z2030,Z2030⟩,⟨(R Z2927 u116 116),Z7030,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4392 u93 93)⟩,⟨⟨Z971,Z5437,Z971,Z971⟩,⟨Z2276,Z5894,Z2276,Z2276⟩,⟨Z3323,Z7489,Z3323,Z3323⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z5461 u102 102),Z1077,Z1077⟩,⟨(R Z2318 u61 61),Z6036,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3501,Z7619,Z3501,Z3501⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z5031,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1391,(R Z5559 u93 93),Z1391,Z1391⟩,⟨Z2493,Z6448,Z2493,Z2493⟩,Z3830⟩,⟨⟨(R u76 Z581 76),(R (R Z5138 u84 84) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1762,(R Z5666 u36 36),Z1762,Z1762⟩,⟨(R u62 Z2777 62),Z6806,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u76 Z790 76),(R Z5253 u36 36),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u121 Z2125 121),Z5786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4916 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),(R Z5484 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 Z2358 62),Z6112,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3615,Z7727,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5061 u36 36) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1459 31),(R (R Z5582 u93 93) u117 117),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u121 Z2547 121),(R Z6556 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3879⟩,⟨⟨(R u76 Z597 76),(R Z5160 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1871,(R Z5691 u36 36),Z1871,Z1871⟩,⟨(R u63 Z2836 63),(R Z6844 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4314 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5289,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2187 u122 122),Z5820,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7306,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4516 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4966 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,(R (R Z5509 u36 36) u93 93),Z1217,Z1217⟩,⟨(R u63 Z2404 63),(R Z6253 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3675⟩,⟨⟨(R u76 Z470 76),(R (R Z5098 u84 84) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u31 Z1614 31),Z5610,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u52 (R u35 Z2623 35) 52),Z6714,(R u52 (R u35 Z2623 35) 52),(R u52 (R u35 Z2623 35) 52)⟩,Z4092⟩,⟨⟨Z653,(R Z5181 u84 84),Z653,Z653⟩,⟨Z1943,(R Z5725 u102 102),Z1943,Z1943⟩,⟨(R u52 Z2890 52),Z6959,(R u52 Z2890 52),(R u52 Z2890 52)⟩,(R Z4356 u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5424 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2243,Z5854,Z2243,Z2243⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7423,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z4999 u36 36),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u90 Z1328 90),(R (R Z5527 u36 36) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2454,Z6332,Z2454,Z2454⟩,Z3759⟩,⟨⟨(R u76 Z522 76),(R Z5118 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1704 65),Z5640,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2677 52),Z6763,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R Z702 u94 94),(R Z5222 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2064,(R Z5750 u102 102),Z2064,Z2064⟩,⟨(R u57 Z2939 57),Z7064,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u52 Z977 52),Z5441,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u76 Z2281 76),Z5942,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3337,Z7501,Z3337,Z3337⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4712 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5469 u117 117),Z1088,Z1088⟩,⟨Z2325,Z6048,Z2325,Z2325⟩,⟨Z3521,Z7637,Z3521,Z3521⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5037,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5564 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2501,Z6472,Z2501,Z2501⟩,Z3859⟩,⟨⟨(R u76 Z585 76),(R (R Z5143 u84 84) u102 102),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R u35 (R Z1788 u3 3) 35) u36 36) u39 39),(R Z5672 u36 36),(R (R (R u35 (R Z1788 u3 3) 35) u36 36) u39 39),(R (R (R u35 (R Z1788 u3 3) 35) u36 36) u39 39)⟩,⟨(R u62 Z2786 62),Z6815,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4210 u102 102)⟩,⟨⟨(R u76 Z797 76),(R Z5258 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z7244,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4923 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R Z5490 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3632,(R Z7755 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5069 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R Z5589 u36 36),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u52 Z2576 52),Z6653,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3885⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5166 u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5698 u36 36) u117 117),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6901,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4322 u36 36)⟩,⟨⟨(R u65 Z853 65),(R Z5303 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2196,Z5826,Z2196,Z2196⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7333 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4532 u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4973 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1232 u72 72),(R Z5513 u93 93),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2428,Z6276,Z2428,Z2428⟩,Z3710⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R (R Z5103 u36 36) u84 84) u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5615,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6720,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4108 u117 117)⟩,⟨⟨Z669,(R (R Z5187 u84 84) u117 117),Z669,Z669⟩,⟨Z1950,(R Z5732 u102 102),Z1950,Z1950⟩,⟨Z2908,(R Z6972 u28 28),Z2908,Z2908⟩,(R Z4370 u93 93)⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5428 u93 93),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5860,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3301 126),Z7440,(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4590⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5005 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5534 u93 93) u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2472,Z6356,Z2472,Z2472⟩,Z3778⟩,⟨⟨Z532,(R Z5124 u84 84),Z532,Z532⟩,⟨(R Z1734 u36 36),Z5645,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2722,Z6771,Z2722,Z2722⟩,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5229 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5761,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7097 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4422 u36 36)⟩,⟨⟨(R u52 Z989 52),(R Z5448 u36 36),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2285,Z5972,Z2285,Z2285⟩,⟨Z3422,(R Z7568 u28 28),Z3422,Z3422⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4906 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5474,Z1102,Z1102⟩,⟨Z2344,Z6060,Z2344,Z2344⟩,⟨Z3527,Z7674,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),(R Z5570 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2505,(R Z6496 u28 28),Z2505,Z2505⟩,Z3866⟩,⟨⟨(R u76 Z589 76),(R Z5148 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1857,(R Z5677 u36 36),Z1857,Z1857⟩,⟨(R u62 Z2792 62),Z6821,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4220⟩,⟨⟨Z811,(R Z5262 u102 102),Z811,Z811⟩,⟨Z2162,Z5802,Z2162,Z2162⟩,⟨(R u57 Z3032 57),(R Z7252 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4484 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4932,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨(R u126 Z2380 126),Z6216,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3645,(R Z7765 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z447,(R (R Z5090 u36 36) u84 84),Z447,Z447⟩,⟨(R u62 Z1520 62),(R Z5595 u36 36),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6672,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z4064⟩,⟨⟨Z626,(R Z5172 u84 84),Z626,Z626⟩,⟨(R Z1919 u102 102),(R (R Z5703 u36 36) u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2876 u127 127),Z6919,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4332⟩,⟨⟨Z877,(R Z5308 u117 117),Z877,Z877⟩,⟨Z2222,(R Z5833 u117 117),Z2222,Z2222⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7357 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4983,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5517 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2434,Z6296,Z2434,Z2434⟩,Z3725⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5108 u84 84) u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1658 u94 94),Z5623,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6745,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4124 u84 84)⟩,⟨⟨Z678,Z5209,Z678,Z678⟩,⟨(R u71 Z2018 71),(R (R Z5739 u102 102) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,Z6988,Z2920,Z2920⟩,(R (R Z4380 u93 93) u102 102)⟩,⟨⟨(R Z966 u84 84),Z5433,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u76 Z2272 76),(R Z5869 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3305 126),(R Z7452 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5010 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,(R (R Z5540 u93 93) u102 102),Z1369,Z1369⟩,⟨(R Z2480 u64 64),Z6404,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3805⟩,⟨⟨(R u76 Z573 76),(R (R Z5129 u36 36) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1741,(R (R Z5653 u36 36) u102 102),Z1741,Z1741⟩,⟨Z2735,(R Z6783 u28 28),Z2735,Z2735⟩,(R Z4164 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5235 u36 36),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2095 57),Z5769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4434⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5452 u36 36),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2289,Z5988,Z2289,Z2289⟩,⟨Z3428,Z7585,Z3428,Z3428⟩,(R Z4660 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4676,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5458 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2310,Z6020,Z2310,Z2310⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),Z5021,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R Z1388 u95 95),(R Z5552 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2488,Z6432,Z2488,Z2488⟩,Z3823⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5134 u36 36) u84 84) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1758,(R Z5663 u36 36),Z1758,Z1758⟩,⟨(R Z2744 u61 61),Z6800,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4178 u84 84)⟩,⟨⟨Z774,Z5244,Z774,Z774⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7197,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4913 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5481,Z1115,Z1115⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3596,Z7719,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z415 65),(R Z5058 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 Z1449 31),(R Z5578 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3876⟩,⟨⟨(R u76 Z594 76),(R Z5155 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5687 u36 36),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2826,Z6836,Z2826,Z2826⟩,(R Z4240 u117 117)⟩,⟨⟨(R u1 Z830 1),(R Z5273 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z2183 u122 122),(R Z5812 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3059 121),Z7291,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4506 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4960,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1199 8),(R Z5503 u117 117),(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R Z2396 u102 102),Z6244,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3666⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5095 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u31 (R (R Z1574 u15 15) u23 23) 31),(R (R Z5604 u102 102) u117 117),(R u31 (R (R Z1574 u15 15) u23 23) 31),(R u31 (R (R Z1574 u15 15) u23 23) 31)⟩,⟨Z2613,Z6692,Z2613,Z2613⟩,Z4082⟩,⟨⟨(R Z650 u93 93),(R Z5178 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1928,(R (R Z5713 u102 102) u117 117),Z1928,Z1928⟩,⟨(R u52 Z2884 52),Z6931,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4344⟩,⟨⟨(R u90 Z908 90),(R Z5421 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2240 u99 99),Z5844,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3202 126),Z7388,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4564⟩⟩,⟨⟨⟨Z267,(R Z4994 u36 36),Z267,Z267⟩,⟨(R u121 Z1277 121),(R (R Z5524 u36 36) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2451 u127 127),Z6320,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3739⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5115 u36 36) u84 84),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2671 52),Z6758,(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4140 u84 84)⟩,⟨⟨Z693,Z5216,Z693,Z693⟩,⟨Z2044,(R Z5745 u102 102),Z2044,Z2044⟩,⟨Z2928,Z7038,Z2928,Z2928⟩,(R Z4396 u93 93)⟩,⟨⟨Z973,Z5438,Z973,Z973⟩,⟨(R u76 Z2277 76),Z5898,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3324,Z7490,Z3324,Z3324⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4696 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z5462 u102 102),Z1079,Z1079⟩,⟨(R Z2319 u61 61),Z6040,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z5033,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R Z1392 u95 95),(R Z5560 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2495,Z6452,Z2495,Z2495⟩,Z3833⟩,⟨⟨(R u76 Z582 76),(R (R Z5140 u84 84) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1763 u102 102),(R Z5667 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2780 62),Z6807,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4196⟩,⟨⟨(R u76 Z791 76),(R (R Z5254 u36 36) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u121 Z2126 121),(R Z5792 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4917 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),Z5485,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u62 Z2360 62),Z6149,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3618,Z7731,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5062 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1461 31),(R Z5584 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2548 121),(R Z6560 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3880⟩,⟨⟨(R u76 Z598 76),(R Z5162 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1876,(R Z5693 u36 36),Z1876,Z1876⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6845 u28 28),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2188 u122 122),Z5821,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7320,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4967 u36 36) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,(R (R Z5510 u93 93) u102 102),Z1223,Z1223⟩,⟨(R u63 Z2407 63),(R Z6256 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3677⟩,⟨⟨(R u90 Z472 90),(R Z5099 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5611,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u35 Z2632 35),Z6715,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z4096⟩,⟨⟨Z654,(R (R Z5183 u84 84) u117 117),Z654,Z654⟩,⟨Z1945,(R Z5726 u102 102),Z1945,Z1945⟩,⟨(R u52 Z2897 52),Z6960,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4360⟩,⟨⟨Z926,(R Z5425 u93 93),Z926,Z926⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7429,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩,Z4580⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R Z5000 u36 36),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5529 u36 36) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2459,Z6336,Z2459,Z2459⟩,Z3760⟩,⟨⟨(R u76 Z523 76),(R Z5119 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1706 u99 99),Z5641,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2679 52),Z6766,(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R (R Z4148 u84 84) u102 102)⟩,⟨⟨(R Z703 u94 94),(R (R Z5223 u36 36) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2073,Z5755,Z2073,Z2073⟩,⟨(R u57 Z2940 57),Z7067,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4412 u93 93)⟩,⟨⟨(R u52 Z980 52),(R Z5444 u36 36),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2282,Z5956,Z2282,Z2282⟩,⟨Z3359,(R Z7502 u28 28),Z3359,Z3359⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4716 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z5470,Z1098,Z1098⟩,⟨Z2334,Z6052,Z2334,Z2334⟩,⟨Z3522,(R Z7646 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5039,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u90 Z1424 90),(R Z5566 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2502,Z6476,Z2502,Z2502⟩,Z3860⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R u35 (R Z1790 u3 3) 35) u36 36) u39 39),(R Z5673 u36 36),(R (R (R u35 (R Z1790 u3 3) 35) u36 36) u39 39),(R (R (R u35 (R Z1790 u3 3) 35) u36 36) u39 39)⟩,⟨(R u62 Z2787 62),Z6817,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4212 u102 102)⟩,⟨⟨Z800,(R Z5259 u102 102),Z800,Z800⟩,⟨Z2157,(R Z5798 u117 117),Z2157,Z2157⟩,⟨(R u57 Z3022 57),Z7245,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4472 u36 36) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4924,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z5491,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2367 62),Z6192,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3633,(R Z7759 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z431 65),(R Z5071 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R Z5591 u36 36),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2585,Z6656,Z2585,Z2585⟩,(R Z4050 u84 84)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5167 u84 84),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5699 u36 36),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6902,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4324 u36 36)⟩,⟨⟨(R u65 Z856 65),Z5304,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u35 Z2198 35),(R Z5828 u117 117),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7337,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z4536 u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4975 u93 93) u117 117),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5514 u93 93),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2429,Z6281,Z2429,Z2429⟩,Z3713⟩,⟨⟨(R u76 Z479 76),(R (R Z5105 u84 84) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5617,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2661 u116 116),Z6725,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4112⟩,⟨⟨Z675,(R (R Z5188 u84 84) u117 117),Z675,Z675⟩,⟨(R u71 Z2007 71),(R (R Z5734 u102 102) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2912,Z6976,Z2912,Z2912⟩,(R Z4372 u93 93)⟩,⟨⟨Z958,(R Z5429 u93 93),Z958,Z958⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5863 u117 117),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3302 126),Z7443,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4594⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5006 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5535 u93 93) u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2475 u64 64),Z6380,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3780⟩,⟨⟨Z535,(R Z5125 u84 84),Z535,Z535⟩,⟨(R Z1735 u36 36),(R Z5647 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2723,Z6773,Z2723,Z2723⟩,(R Z4156 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5231 u93 93) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z7107,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4424 u36 36)⟩,⟨⟨Z1023,(R Z5449 u36 36),Z1023,Z1023⟩,⟨(R u76 Z2286 76),Z5976,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3424,Z7577,Z3424,Z3424⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4907 u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5476,Z1103,Z1103⟩,⟨Z2345,(R Z6061 u28 28),Z2345,Z2345⟩,⟨Z3530,(R Z7692 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z392 1),Z5048,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5572 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2506,Z6512,Z2506,Z2506⟩,Z3868⟩,⟨⟨(R u76 Z590 76),(R Z5150 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1859,(R Z5678 u36 36),Z1859,Z1859⟩,⟨(R u126 Z2809 126),Z6823,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4224⟩,⟨⟨(R u1 Z814 1),(R Z5263 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2169,Z5804,Z2169,Z2169⟩,⟨(R u121 Z3046 121),(R Z7254 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4486 u36 36)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4934,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z5497,Z1193,Z1193⟩,⟨(R u126 Z2384 126),Z6224,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,(R Z7767 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z458,(R (R Z5091 u84 84) u102 102),Z458,Z458⟩,⟨(R u31 Z1554 31),(R Z5596 u36 36),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6677,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4068 u93 93)⟩,⟨⟨Z629,(R Z5173 u84 84),Z629,Z629⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5705 u36 36),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4334⟩,⟨⟨(R u90 Z895 90),Z5310,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2236 u99 99),Z5835,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3195 126),(R Z7358 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4988,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5518 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2438,Z6300,Z2438,Z2438⟩,Z3729⟩,⟨⟨(R u90 Z483 90),(R (R Z5109 u84 84) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨(R Z2665 u99 99),Z6748,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4132 u84 84)⟩,⟨⟨Z679,(R Z5210 u36 36),Z679,Z679⟩,⟨(R u71 Z2019 71),(R Z5740 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2924,Z6991,Z2924,Z2924⟩,(R Z4384 u93 93)⟩,⟨⟨(R Z967 u84 84),Z5434,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2273,Z5874,Z2273,Z2273⟩,⟨(R u126 Z3306 126),Z7479,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4610⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5014,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R Z5544 u93 93),Z1375,Z1375⟩,⟨Z2482,Z6408,Z2482,Z2482⟩,Z3806⟩,⟨⟨(R u76 Z574 76),(R (R Z5130 u36 36) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1746,(R (R Z5656 u36 36) u102 102),Z1746,Z1746⟩,⟨Z2738,Z6789,Z2738,Z2738⟩,(R Z4166 u84 84)⟩,⟨⟨(R Z754 u95 95),(R Z5236 u102 102),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u57 Z2099 57),Z5771,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2958 121),(R Z7133 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4436⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5454 u102 102),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2295,(R Z5992 u28 28),Z2295,Z2295⟩,⟨Z3430,Z7587,Z3430,Z3430⟩,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4680 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5459 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2313,Z6028,Z2313,Z2313⟩,⟨Z3456,(R Z7594 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z5029,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R Z1389 u95 95),(R Z5556 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2489,Z6436,Z2489,Z2489⟩,Z3827⟩,⟨⟨(R u76 Z579 76),(R (R Z5135 u36 36) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1760 u102 102),(R Z5664 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2772,Z6803,Z2772,Z2772⟩,(R Z4180 u84 84)⟩,⟨⟨(R u76 Z785 76),Z5245,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u121 Z2121 121),Z5780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4914 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),Z5482,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u62 Z2354 62),Z6100,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3609,Z7723,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5059 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1450 31),(R Z5579 u93 93),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3877⟩,⟨⟨(R u76 Z595 76),(R Z5158 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5688 u36 36),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u63 Z2827 63),Z6838,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4244⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2185 u122 122),Z5814,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3060 121),(R Z7297 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4508 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4961,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,(R Z5504 u117 117),Z1200,Z1200⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,Z3668⟩,⟨⟨(R u76 Z467 76),(R Z5096 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1606,(R Z5605 u102 102),Z1606,Z1606⟩,⟨(R u52 (R u35 Z2619 35) 52),Z6705,(R u52 (R u35 Z2619 35) 52),(R u52 (R u35 Z2619 35) 52)⟩,Z4084⟩,⟨⟨(R Z651 u93 93),(R (R Z5179 u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1931,(R Z5714 u102 102),Z1931,Z1931⟩,⟨(R u52 Z2885 52),Z6934,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4348⟩,⟨⟨Z909,(R Z5422 u93 93),Z909,Z909⟩,⟨(R Z2241 u99 99),(R Z5848 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3207 126),Z7394,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4566⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4995 u36 36),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u90 Z1316 90),(R (R Z5525 u36 36) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2452 u127 127),Z6328,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3752⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5116 u84 84) u102 102),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2673 52),Z6759,(R u52 Z2673 52),(R u52 Z2673 52)⟩,(R (R Z4142 u36 36) u84 84)⟩,⟨⟨(R Z699 u94 94),Z5219,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2061,(R (R Z5747 u102 102) u117 117),Z2061,Z2061⟩,⟨(R Z2929 u116 116),Z7042,(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4400 u93 93)⟩,⟨⟨(R u52 Z974 52),(R Z5439 u117 117),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u76 Z2278 76),Z5906,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3325,(R Z7491 u28 28),Z3325,Z3325⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4700,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨(R Z2320 u61 61),Z6041,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z5034,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1393 u95 95),(R Z5561 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2497,(R Z6453 u28 28),Z2497,Z2497⟩,Z3854⟩,⟨⟨(R u76 Z583 76),(R (R Z5141 u84 84) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u35 Z1779 35),(R Z5669 u36 36),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u62 Z2781 62),(R Z6808 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4200 u93 93)⟩,⟨⟨Z794,(R Z5255 u36 36),Z794,Z794⟩,⟨(R u121 Z2128 121),Z5793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7240,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4918 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),Z5486,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2362 62),Z6172,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3619,(R Z7743 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z427 65),(R Z5063 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),(R (R Z5587 u36 36) u102 102),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,Z3881⟩,⟨⟨Z599,(R Z5163 u84 84),Z599,Z599⟩,⟨Z1879,(R Z5695 u36 36),Z1879,Z1879⟩,⟨Z2857,Z6870,Z2857,Z2857⟩,Z4318⟩,⟨⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7322 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4526 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z4968 u93 93) u102 102),Z141,Z141⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5511 u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u63 Z2413 63),Z6272,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3707⟩,⟨⟨Z473,(R Z5100 u84 84),Z473,Z473⟩,⟨Z1649,Z5612,Z1649,Z1649⟩,⟨Z2652,Z6718,Z2652,Z2652⟩,Z4100⟩,⟨⟨Z657,(R Z5184 u84 84),Z657,Z657⟩,⟨Z1948,(R Z5729 u102 102),Z1948,Z1948⟩,⟨(R Z2902 u64 64),(R Z6961 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4362⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5426 u93 93),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2248,(R Z5857 u117 117),Z2248,Z2248⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7434 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,Z4582⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5002 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5530 u36 36) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2461,Z6340,Z2461,Z2461⟩,Z3762⟩,⟨⟨(R u76 Z525 76),(R Z5121 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1712,(R Z5643 u117 117),Z1712,Z1712⟩,⟨(R u52 Z2681 52),Z6767,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z704 u94 94),(R (R Z5224 u93 93) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5758,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u57 Z2945 57),Z7077,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4414 u93 93)⟩,⟨⟨(R u52 Z983 52),(R Z5445 u36 36),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u76 Z2283 76),Z5964,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3412,Z7521,Z3412,Z3412⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z5471,Z1100,Z1100⟩,⟨Z2336,Z6056,Z2336,Z2336⟩,⟨Z3524,(R Z7647 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z5040,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u76 Z1426 76),(R Z5567 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2503,Z6484,Z2503,Z2503⟩,Z3861⟩,⟨⟨(R u76 Z587 76),(R (R Z5145 u84 84) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R Z5674 u36 36),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨(R u62 Z2789 62),Z6818,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4214⟩,⟨⟨(R u76 Z803 76),(R Z5260 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2159,Z5799,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7247,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4474 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4929,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z5492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2368 62),(R Z6196 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3642,(R Z7762 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z436,(R (R Z5088 u84 84) u93 93),Z436,Z436⟩,⟨(R u62 Z1515 62),(R Z5592 u36 36),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2596,Z6661,Z2596,Z2596⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5169 u84 84),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5700 u36 36),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R Z2874 u117 117),Z6906,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4328 u102 102)⟩,⟨⟨Z859,Z5305,Z859,Z859⟩,⟨(R u35 Z2207 35),Z5829,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7339,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4976 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5515 u93 93),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2431,Z6284,Z2431,Z2431⟩,Z3716⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5106 u84 84) u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5618,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6728,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4116⟩,⟨⟨Z676,(R Z5190 u84 84),Z676,Z676⟩,⟨(R u71 Z2012 71),(R Z5735 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2913,Z6978,Z2913,Z2913⟩,(R (R Z4374 u36 36) u93 93)⟩,⟨⟨Z961,(R Z5431 u36 36),Z961,Z961⟩,⟨Z2269,(R Z5864 u117 117),Z2269,Z2269⟩,⟨(R u126 Z3303 126),(R Z7448 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4596⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5007 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5537 u93 93) u102 102),Z1341,Z1341⟩,⟨(R Z2477 u64 64),Z6384,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3801⟩,⟨⟨Z538,(R (R (R Z5127 u36 36) u84 84) u102 102),Z538,Z538⟩,⟨(R Z1736 u36 36),(R Z5648 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2729,Z6774,Z2729,Z2729⟩,(R Z4160 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5232 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2086 57),Z5766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7114,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4428 u102 102)⟩,⟨⟨Z1028,(R (R Z5450 u36 36) u117 117),Z1028,Z1028⟩,⟨(R u76 Z2287 76),Z5980,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4909 u36 36) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z5477 u117 117),Z1105,Z1105⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨Z3531,(R Z7693 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),(R Z5574 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2507,Z6516,Z2507,Z2507⟩,Z3873⟩,⟨⟨(R u76 Z591 76),(R Z5151 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1862,(R Z5680 u36 36),Z1862,Z1862⟩,⟨(R u126 Z2813 126),Z6826,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4228⟩,⟨⟨(R u1 Z817 1),(R (R Z5264 u102 102) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2171,Z5805,Z2171,Z2171⟩,⟨(R u121 Z3047 121),(R Z7256 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4494 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4935,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,(R Z5499 u117 117),Z1195,Z1195⟩,⟨(R u126 Z2386 126),Z6232,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z7833,Z3649,Z3649⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5092 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5598 u102 102),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6680,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4072⟩,⟨⟨Z632,(R (R Z5174 u84 84) u117 117),Z632,Z632⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5709 u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2878,Z6921,Z2878,Z2878⟩,Z4336⟩,⟨⟨Z897,(R Z5418 u93 93),Z897,Z897⟩,⟨(R Z2237 u99 99),Z5838,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3197 126),(R Z7359 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4556⟩⟩,⟨⟨⟨Z247,Z4989,Z247,Z247⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5519 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2448 u127 127),Z6304,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3733⟩,⟨⟨(R u90 Z485 90),(R (R Z5110 u84 84) u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5626,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u52 Z2667 52),Z6752,(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z680,(R Z5211 u102 102),Z680,Z680⟩,⟨(R u71 Z2023 71),(R Z5741 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2925 u116 116),(R Z6996 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4388 u93 93)⟩,⟨⟨(R Z968 u84 84),Z5435,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2274,Z5878,Z2274,Z2274⟩,⟨(R Z3315 u127 127),Z7482,(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4612⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5015,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5548 u93 93),Z1376,Z1376⟩,⟨Z2484,(R Z6409 u28 28),Z2484,Z2484⟩,Z3808⟩,⟨⟨(R u76 Z575 76),(R (R Z5131 u36 36) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1752,(R (R Z5658 u36 36) u102 102),Z1752,Z1752⟩,⟨(R Z2740 u61 61),Z6793,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4168 u84 84)⟩,⟨⟨Z758,Z5239,Z758,Z758⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),Z7191,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4440⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5455 u102 102),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2297,Z6008,Z2297,Z2297⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4684,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,(R (R Z5460 u102 102) u117 117),Z1076,Z1076⟩,⟨(R Z2316 u61 61),Z6032,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3458,(R Z7596 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z5030,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R Z1390 u95 95),(R Z5557 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2491,Z6440,Z2491,Z2491⟩,Z3829⟩,⟨⟨(R u76 Z580 76),(R (R Z5136 u36 36) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1761 u102 102),(R Z5665 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2774 62),Z6805,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4182 u84 84)⟩,⟨⟨Z787,(R (R Z5247 u36 36) u102 102),Z787,Z787⟩,⟨(R u121 Z2123 121),(R Z5784 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7201,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4915 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),Z5483,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2356 62),Z6108,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3613,Z7724,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z421 65),(R Z5060 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1458 31),(R (R Z5581 u93 93) u117 117),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u121 Z2542 121),(R Z6552 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3878⟩,⟨⟨(R u76 Z596 76),(R Z5159 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1870 u116 116),(R Z5690 u36 36),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u63 Z2830 63),(R Z6843 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4248⟩,⟨⟨(R u65 Z843 65),Z5277,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2186 u122 122),Z5817,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,Z7303,Z3071,Z3071⟩,(R Z4514 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1212,Z5506,Z1212,Z1212⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,Z3671⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5097 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u31 Z1609 31),(R Z5606 u102 102),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u52 Z2620 52),Z6708,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4088⟩,⟨⟨Z652,(R Z5180 u84 84),Z652,Z652⟩,⟨Z1937,(R Z5715 u102 102),Z1937,Z1937⟩,⟨Z2888,Z6941,Z2888,Z2888⟩,Z4352⟩,⟨⟨(R u90 Z910 90),(R Z5423 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2242,Z5850,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7413 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,Z4570⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z4997 u36 36),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1322 90),(R (R Z5526 u36 36) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2453 u127 127),Z6329,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3756⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5117 u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2675 52),Z6761,(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4144 u36 36) u84 84)⟩,⟨⟨(R Z701 u94 94),Z5220,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z2062,(R (R Z5748 u102 102) u117 117),Z2062,Z2062⟩,⟨(R Z2930 u116 116),(R Z7058 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4404 u93 93)⟩,⟨⟨Z976,Z5440,Z976,Z976⟩,⟨Z2279,Z5910,Z2279,Z2279⟩,⟨Z3335,Z7500,Z3335,Z3335⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1086,Z5467,Z1086,Z1086⟩,⟨Z2322,Z6044,Z2322,Z2322⟩,⟨Z3519,(R Z7633 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z5036,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u90 Z1421 90),(R (R Z5562 u93 93) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2498,(R Z6456 u28 28),Z2498,Z2498⟩,Z3858⟩,⟨⟨(R u76 Z584 76),(R (R Z5142 u84 84) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R u35 (R Z1787 u3 3) 35) u36 36) u39 39),(R Z5670 u36 36),(R (R (R u35 (R Z1787 u3 3) 35) u36 36) u39 39),(R (R (R u35 (R Z1787 u3 3) 35) u36 36) u39 39)⟩,⟨(R u62 Z2783 62),Z6812,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4204⟩,⟨⟨(R u76 Z796 76),(R Z5256 u36 36),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7243,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4919 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z5488,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2364 62),Z6176,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3620,(R Z7754 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z428 65),(R Z5065 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),(R Z5588 u36 36),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u52 Z2572 52),Z6608,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3882⟩,⟨⟨Z609,(R Z5165 u84 84),Z609,Z609⟩,⟨Z1888,(R Z5696 u36 36),Z1888,Z1888⟩,⟨Z2858,Z6871,Z2858,Z2858⟩,Z4320⟩,⟨⟨(R u65 Z851 65),(R Z5299 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z2194 35),Z5825,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R Z3120 u122 122),Z7332,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R Z4971 u93 93),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5512 u93 93),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6273,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3708⟩,⟨⟨(R u90 Z476 90),(R (R Z5102 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1652,Z5614,Z1652,Z1652⟩,⟨Z2657,Z6719,Z2657,Z2657⟩,Z4104⟩,⟨⟨Z663,(R Z5185 u84 84),Z663,Z663⟩,⟨Z1949,(R Z5730 u102 102),Z1949,Z1949⟩,⟨Z2907,Z6971,Z2907,Z2907⟩,Z4364⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5427 u93 93) u117 117),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2254,(R Z5858 u117 117),Z2254,Z2254⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7439,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4584⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5004 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5532 u93 93) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2463,Z6348,Z2463,Z2463⟩,Z3763⟩,⟨⟨(R u76 Z529 76),(R Z5122 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨(R u52 Z2684 52),Z6768,(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z4152 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5227 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5759,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u57 Z2947 57),Z7095,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u52 Z986 52),(R Z5447 u36 36),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u76 Z2284 76),Z5968,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3413,(R Z7530 u28 28),Z3413,Z3413⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4904 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5473,Z1101,Z1101⟩,⟨Z2342,Z6057,Z2342,Z2342⟩,⟨Z3525,(R Z7648 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z387,Z5044,Z387,Z387⟩,⟨Z1427,(R Z5569 u93 93),Z1427,Z1427⟩,⟨Z2504,Z6492,Z2504,Z2504⟩,Z3863⟩,⟨⟨(R u76 Z588 76),(R (R Z5146 u84 84) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1855,(R Z5675 u36 36),Z1855,Z1855⟩,⟨(R u62 Z2790 62),(R Z6819 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4216⟩,⟨⟨(R Z808 u72 72),(R Z5261 u102 102),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z2161,Z5800,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7251 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4478 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4931,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R Z5495 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2377 126),Z6212,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3644,(R Z7763 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z440,(R Z5089 u84 84),Z440,Z440⟩,⟨(R u62 Z1516 62),(R Z5593 u36 36),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2605,Z6664,Z2605,Z2605⟩,Z4056⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5170 u84 84),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1908,(R (R Z5702 u36 36) u117 117),Z1908,Z1908⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6907 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4330⟩,⟨⟨Z864,(R Z5307 u117 117),Z864,Z864⟩,⟨Z2212,(R Z5832 u117 117),Z2212,Z2212⟩,⟨(R u62 Z3193 62),Z7348,(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4544 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5516 u93 93),Z1235,Z1235⟩,⟨Z2432,Z6292,Z2432,Z2432⟩,Z3722⟩,⟨⟨(R u76 Z481 76),(R (R Z5107 u84 84) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5622,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6742,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z4122 u84 84)⟩,⟨⟨Z677,(R Z5208 u93 93),Z677,Z677⟩,⟨(R u71 Z2013 71),(R Z5736 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,Z6986,Z2914,Z2914⟩,(R (R Z4376 u36 36) u93 93)⟩,⟨⟨(R Z964 u84 84),(R Z5432 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2270,Z5866,Z2270,Z2270⟩,⟨(R u126 Z3304 126),(R Z7449 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4602⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5009 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u31 Z1358 31),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2478 u64 64),Z6392,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3803⟩,⟨⟨Z545,(R (R Z5128 u36 36) u84 84),Z545,Z545⟩,⟨Z1740,Z5650,Z1740,Z1740⟩,⟨Z2731,Z6776,Z2731,Z2731⟩,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5233 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7123,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4432⟩,⟨⟨Z1032,(R Z5451 u36 36),Z1032,Z1032⟩,⟨(R u76 Z2288 76),Z5984,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3427,Z7584,Z3427,Z3427⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4910 u84 84) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5478,Z1108,Z1108⟩,⟨Z2347,Z6081,Z2347,Z2347⟩,⟨Z3534,(R Z7696 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z404 1),(R Z5052 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5575 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2512 57),Z6520,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3874⟩,⟨⟨(R u76 Z592 76),(R Z5152 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5682 u36 36),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4232⟩,⟨⟨(R u1 Z823 1),(R Z5265 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2173,Z5808,Z2173,Z2173⟩,⟨(R u121 Z3048 121),Z7286,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4496 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4954 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1196 8),Z5500,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u126 Z2390 126),Z6236,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,Z7841,Z3651,Z3651⟩⟩,⟨⟨(R Z462 u12 12),(R Z5093 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5600 u102 102),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2611 u122 122),Z6685,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4074 u36 36)⟩,⟨⟨(R Z646 u93 93),(R Z5175 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5710 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u52 Z2879 52),(R Z6922 u28 28),(R u52 Z2879 52),(R u52 Z2879 52)⟩,Z4340⟩,⟨⟨(R u90 Z899 90),(R (R Z5419 u36 36) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2238,Z5840,Z2238,Z2238⟩,⟨(R u126 Z3198 126),(R Z7361 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4560⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z4991 u36 36) u102 102),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5522 u36 36) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2449,Z6308,Z2449,Z2449⟩,Z3735⟩,⟨⟨(R u90 Z486 90),(R (R Z5112 u84 84) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2668 52),(R Z6754 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z682,Z5214,Z682,Z682⟩,⟨(R Z2024 u99 99),(R (R Z5743 u102 102) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2926 u116 116),(R Z6997 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4390 u93 93)⟩,⟨⟨Z969,Z5436,Z969,Z969⟩,⟨(R u76 Z2275 76),Z5890,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3317,Z7483,Z3317,Z3317⟩,Z4614⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5018,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R Z5549 u93 93),Z1381,Z1381⟩,⟨Z2485,(R Z6412 u28 28),Z2485,Z2485⟩,Z3809⟩,⟨⟨(R u76 Z576 76),(R (R Z5132 u36 36) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1753,(R (R (R Z5659 u36 36) u102 102) u117 117),Z1753,Z1753⟩,⟨(R Z2741 u61 61),Z6795,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u8 Z772 8),Z5241,(R u8 Z772 8),(R u8 Z772 8)⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),(R Z7192 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4442⟩,⟨⟨(R Z1072 u117 117),(R Z5456 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2304,Z6012,Z2304,Z2304⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25102 ok25102)
