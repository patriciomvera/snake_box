import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s28868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 8043681221830785957916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 8559964864919107715080) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407277777095) (lf 6494001601647080685604) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 15436144742) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 15101190349) (lf 5682272791614206427148) (lf 15101190349) (lf 15101190349)) (node (lf 16040911055) (lf 7969903263730184568880) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 981901273039798279) (lf 5570224147) (lf 5570224147)) (node (lf 11584825526706189451290) (lf 9150539925943575281722) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454554312) (lf 101165404733460) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 7449862207)) (node (node (lf 120957017759884) (lf 119860189937736) (lf 120957017759884) (lf 120957017759884)) (node (lf 97926090784102505085681668) (lf 8486484175180238897236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269275294) (lf 7453232285785140805654) (lf 123160269275294) (lf 123160269275294)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 1333122667527831560) (lf 9150539909450900865052) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12175202411205714526218) (lf 828752500516749320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121032807) (lf 7453340379872779288612) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046280383705464964) (lf 819749699509993516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 7379535399074901999670) (lf 3288702993) (lf 3288702993)) (node (lf 5839151171) (lf 6125039685380314759180) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 7453367415764194721854) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 1026943867054456843) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228341791) (lf 8265060189303468556360) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 891802890870751252) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 9150593986731289870426) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 6272613645666841002010) (lf 123709890961569) (lf 123709890961569)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 7527091331768779194412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601103884) (lf 7969786148149640167432) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136904835915977) (lf 1044936279760633894) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 954863185889493046) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 8043735279319965663286) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708356) (lf 7010555458514021908492) (lf 118761551708356) (lf 118761551708356)) (lf 974935)) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542881) (lf 8486484168583169130568) (lf 17248542881) (lf 17248542881)) (node (lf 6510321741) (lf 999895880608120852) (lf 6510321741) (lf 6510321741)) (lf 3227925)) (node (node (lf 10805813393) (lf 6715389547731715719196) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 999895882152001584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 828759098794573850) (lf 1892579) (lf 1892579)) (lf 3391829))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 7822320301741961707564) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 8191264170624869285896) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 909828291207708714) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 1026922978950807610) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 8560289126291302236172) (lf 48934106603593) (lf 48934106603593)) (lf 141303956185305)) (node (node (lf 18143888236565) (lf 119858981978166) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 972888576092618772) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 1351717) (lf 8264961085922410414108) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 855758700151996424) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474179749) (lf 7453232291282698944544) (lf 128108474179749) (lf 128108474179749)) (lf 3211615)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 9150485866255372320796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 7969687068957837836296) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143526599) (lf 8560036937906308562980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1008900880974135340) (lf 11879702699) (lf 11879702699)) (node (lf 15101173905) (lf 7969669056758351577100) (lf 15101173905) (lf 15101173905)) (node (lf 7449944113) (lf 8191327243009885143088) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8265123232001670463546) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354476007624) (lf 972862187813158932) (lf 136354476007624) (lf 136354476007624)) (lf 17249018081)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 9150593983432754987092) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457348696) (lf 891813891356016662) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 32438613270563) (lf 1116978477548617756) (lf 32438613270563) (lf 32438613270563)) (node (lf 13758980291) (lf 6272640657369000624136) (lf 13758980291) (lf 13758980291)) (node (lf 8121032807) (lf 7453250308979743342630) (lf 8121032807) (lf 8121032807))) (node (node (lf 253969) (lf 981879282806915083) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 8412553067204515938358) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 7305631306099873546252) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8560262132181328658494) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238822162438) (lf 1035953267949748324) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819325111) (lf 954873077937373256) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 792724797103849492) (lf 120410684874907) (lf 120410684874907)) (lf 3195149)) (node (node (lf 14966579351) (lf 15435874390) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 9150612004428334268512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821409) (lf 7453205266386399789082) (lf 17248821409) (lf 17248821409)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 100064886702087) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 909828288926007304) (lf 13758980237) (lf 13758980237)) (node (lf 128108541542600) (lf 7969876236634862157862) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433735) (lf 981884783653765174) (lf 1433735) (lf 1433735)) (node (lf 1458340) (lf 9150539923744552026166) (lf 1458340) (lf 1458340)) (node (lf 48934106587159) (lf 891813890684928012) (lf 48934106587159) (lf 48934106587159)) (lf 7986667575)) (node (node (lf 120407060603027) (lf 109962706092076) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248428193) (lf 9150593976835685220424) (lf 17248428193) (lf 17248428193)) (node (lf 6241755165) (lf 891817184522125332) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 1071978764957499486) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859747) (lf 7453340374375221149722) (lf 1859747) (lf 1859747)) (lf 3359063))) (node (node (node (lf 900799099506311300) (lf 14227767307) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 8412616112101741101100) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 8781623031379431981064) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 8560262121186212380714) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187981) (lf 954873077803057159) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 8265042167208377647162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 765694402843820052) (lf 66526426882121) (lf 66526426882121)) (lf 1153058410315055288)) (node (node (lf 18143888187405) (lf 109963645616186) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 6510338127) (lf 1044953867785797652) (lf 6510338127) (lf 6510338127)) (lf 3227943)) (node (node (lf 15369281699) (lf 7379535384781250838556) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 972852292208459784) (lf 57730333745161) (lf 57730333745161)) (node (lf 1044961022799544484) (lf 7305703374689027883040) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 8265060165114212745244) (lf 3288653833) (lf 3288653833)) (node (lf 14564270217) (lf 6493974564656153624584) (lf 14564270217) (lf 14564270217)) (node (lf 8781695141208057757862) (lf 7010555471708161441828) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479126669) (lf 918820095219302428) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 113263389507728) (lf 6493947545257412608012) (lf 113263389507728) (lf 113263389507728)) (node (lf 202317388120112) (lf 999903583229689918) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 945853788618670227) (lf 126453166162006) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 102816283967642) (lf 8412724206189379584058) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909905947) (lf 747685501624123412) (lf 52232909905947) (lf 52232909905947)) (lf 3195139)) (node (node (lf 6375596059) (lf 123158993305676) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1035947767908483158) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401323098144) (lf 7305793441184017317910) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211583))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 9150566931048665137180) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 7969741112153366380552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738633) (lf 8191147093527231856678) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385031) (lf 1116987273641295883) (lf 385031) (lf 385031)) (node (lf 1499315) (lf 8043681236124437119030) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 8191327254005001420868) (lf 958565) (lf 958565))) (node (node (lf 100065692762246) (lf 94568469331996) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911309487) (lf 8486457146985404858440) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 972868784883023892) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 53328528793629) (lf 126458467762266) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172896167501956) (lf 999876090942701580) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806339) (lf 6493992588950267789338) (lf 6778806339) (lf 6778806339)) (lf 3490121))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 7822257251347178405932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480325) (lf 7453340364479616499720) (lf 15906480325) (lf 15906480325)) (node (lf 16040878251) (lf 8191264187117543702566) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695919) (lf 1035927979182309430) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 8265123229802647207990) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 7453340366678639755276) (lf 52232641372183) (lf 52232641372183)) (lf 136356019617974)) (node (node (lf 120409073901723) (lf 119858310889516) (lf 120409073901723) (lf 120409073901723)) (node (lf 140750240481440) (lf 8043735291414593568844) (lf 140750240481440) (lf 140750240481440)) (node (lf 14832853149) (lf 891820483057057812) (lf 14832853149) (lf 14832853149)) (lf 3162395)) (node (node (lf 6644129827) (lf 8412490002516081475612) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 7453115184498247565320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 107598678076773038304280644) (lf 8191246166121964421146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841))) (node (node (node (lf 1138699) (lf 704523) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 8043699245025388494892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 747674506507747340) (lf 1958095) (lf 1958095)) (node (lf 1941677) (lf 1044936280431722544) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 1035937874786959432) (lf 11879587985) (lf 11879587985)) (node (lf 2039993) (lf 8043699252721969889338) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 972859988789870612) (lf 66526963769417) (lf 66526963769417)) (lf 893021)) (node (node (lf 85837127663781805736280076) (lf 119859250413626) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 7453178242589612261398) (lf 6376087631) (lf 6376087631)) (lf 3195179)) (node (node (lf 15369281669) (lf 8043618171436002656284) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 5682272789415183171592) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616135) (lf 909828290536620064) (lf 61029942616135) (lf 61029942616135)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 8043735265026314502172) (lf 7046832165) (lf 7046832165)) (node (lf 1663051) (lf 8560009900915381501960) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8560081973902582349860) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 1008892087766876188) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091))) (node (node (lf 10182981046450943836164) (lf 1026940571136852058) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 891800691847462932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3547567)) (node (node (lf 10805829787) (lf 14227783764) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 1117015860944044118) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821471) (lf 8560181045397803286550) (lf 17248821471) (lf 17248821471)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 8486529180390187106332) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551661581) (lf 7453250292487068925960) (lf 59928551661581) (lf 59928551661581)) (node (lf 860233) (lf 891813892429758502) (lf 860233) (lf 860233))) (node (node (lf 1187975) (lf 900819985864507399) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 7822338321638029361206) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 7453232280287582666764) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 8560262136579375169606) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308705) (lf 1026930672914841672) (lf 12819308705) (lf 12819308705)) (node (lf 6241869909) (lf 909820588183601172) (lf 6241869909) (lf 6241869909)) (lf 3326223)) (node (node (lf 10625756950164884652048) (lf 136354475212896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 999887086058979360) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 7453232287984164061210) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 8412553061706957799468) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7453376393276635529224) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723052202) (lf 8560289140584953397286) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 102263910219834) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 8412724203990356328502) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 8191246158425383026700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693419988264583256)) (node (node (lf 8043618172539944263818) (lf 136350985551916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 909835981346619412) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 15235063971) (lf 7379517370382741323804) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 693629111150739464) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 6494001599448057430048) (lf 128108474425541) (lf 128108474425541)) (lf 3391835))) (node (node (node (lf 614411) (lf 15033171979) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 891789696731086860) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7969876242132420296752) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1026932874555457612) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 954865381355978810) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 738675003700232212) (lf 123709622493385) (lf 123709622493385)) (lf 2105581)) (node (node (lf 87971467575436) (lf 136351925076026) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530505183301) (lf 1026937269984608340) (lf 55530505183301) (lf 55530505183301)) (node (lf 123160269373646) (lf 7969714098252183502870) (lf 123160269373646) (lf 123160269373646)) (lf 3326251)) (node (node (lf 3691372583) (lf 9150422815860589019164) (lf 3691372583) (lf 3691372583)) (node (lf 14564270279) (lf 7305586267904576503816) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 8560181050895361425440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 8265042150715703230492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 5903651732698609958920) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 828753601907441700) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8486457131592242069548) (lf 4228243495) (lf 4228243495)) (node (lf 15101190345) (lf 5903633720499123699724) (lf 15101190345) (lf 15101190345)) (node (lf 16040911023) (lf 8191264192615101841456) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 981901276328181844) (lf 5570256915) (lf 5570256915)) (node (lf 11584834533905444192282) (lf 981886979388653626) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123159866671304) (lf 855768595756695572) (lf 123159866671304) (lf 123159866671304)) (lf 210014640652382)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 9150566961834990714964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177917086) (lf 8560036930209727168534) (lf 122610177917086) (lf 122610177917086)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 7453223270889304653832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047274569) (lf 8560262117887677497380) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046286980976582794) (lf 837764098019508268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401425) (lf 7822257256844736544822) (lf 401425) (lf 401425)) (node (lf 5839151123) (lf 6272613637970259607564) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 8191237178713918963774) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 1026943869671735392) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 8412634141893413404744) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 909817289648668692) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 12819095707) (lf 14630469718) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8486529214475047567450) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101304993) (lf 828750302701420570) (lf 15101304993) (lf 15101304993)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7822239236948668891180) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 8191147077034557440008) (lf 13758980293) (lf 13758980293)) (node (lf 136904835899593) (lf 1071957877524906022) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433739) (lf 100064618528822) (lf 1433739) (lf 1433739)) (node (lf 12416606373) (lf 8265096208204882935862) (lf 12416606373) (lf 12416606373)) (node (lf 120960574963908) (lf 7453277316283856453644) (lf 120960574963908) (lf 120960574963908)) (lf 974903)) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416589985) (lf 9150566955237920948296) (lf 12416589985) (lf 12416589985)) (node (lf 6510321693) (lf 1044931877552914452) (lf 6510321693) (lf 6510321693)) (lf 3277077)) (node (node (lf 15100813469) (lf 6862963500321660567580) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 122058139672670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 7453277323980437848090) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 13691314252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 900814489246040108) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8781559980984648679432) (lf 7449731147) (lf 7449731147)) (node (lf 893005) (lf 1044936280029069354) (lf 893005) (lf 893005))) (node (node (lf 9731940489) (lf 1035930178205564986) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 7527172404258653405242) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 693636807732150292) (lf 66526426882133) (lf 66526426882133)) (lf 136904835801273)) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 8412697194487219961932) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 999910174259494932) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 6778363941) (lf 8412535038512355262492) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 882780298318872584) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497435301) (lf 8560036935707285307424) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 7822338307344378200092) (lf 3288653861) (lf 3288653861)) (node (lf 119310502109321) (lf 8191047997842755108872) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 6494019616045590200356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1026915279752052780) (lf 11879702695) (lf 11879702695)) (node (lf 15101141137) (lf 6051225687487578062860) (lf 15101141137) (lf 15101141137)) (node (lf 202317522370664) (lf 8560262124484747264048) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 8412697184591615311930) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117015867454554312) (lf 999883785980035092) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2105593)) (node (node (lf 6375612447) (lf 116561923440716) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 8486529211176512684116) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517664) (lf 909828289865531414) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 8265123215508996046876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 6494001586253917896712) (lf 14698520779) (lf 14698520779)) (node (lf 8121032805) (lf 828759099599880230) (lf 8121032805) (lf 8121032805))) (node (node (lf 385041) (lf 1008900880973791243) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 7527172402059630149686) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 7453205258689818394636) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7969885260326791331908) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 1117018059967332363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325103) (lf 8043735289215570313288) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 101166210138132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244301)) (node (node (lf 14966841503) (lf 16643981398) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 9150621013826612281444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 7969714100451206758426) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 8412535047308448284716) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849541) (lf 972878683709308936) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355080093896) (lf 8191237165519779430438) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 1008906381418037302) (lf 1695879) (lf 1695879)) (node (lf 1507492) (lf 1008906378532274230) (lf 1507492) (lf 1507492)) (node (lf 52232775721031) (lf 909828289194442764) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 120409073885339) (lf 112161729380396) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465954111648) (lf 8486529204579442917448) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305051) (lf 909831583300042772) (lf 15101305051) (lf 15101305051)) (lf 3227927)) (node (node (lf 2885984291) (lf 774704903586414620) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 6124949611188743929864) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1876069) (lf 7305793443383040573466) (lf 1876069) (lf 1876069)) (lf 3408215))) (node (node (node (lf 109960357789828) (lf 14228217940) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 8486403088396713525292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695947) (lf 8560289124092278980616) (lf 1695947) (lf 1695947)) (node (lf 7315497005) (lf 882806693846089776) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 954873081494143048) (lf 10805715081) (lf 10805715081)) (node (lf 1515703) (lf 8412616119798322495546) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 792716001010696212) (lf 53332287332425) (lf 53332287332425)) (lf 1121531562716496056)) (node (node (lf 33537319477261) (lf 112162668904506) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 8486511192379956658252) (lf 14161633475) (lf 14161633475)) (node (lf 6510338079) (lf 1044957166320730132) (lf 6510338079) (lf 6510338079)) (lf 3457321)) (node (node (lf 11611185285) (lf 7527109337371195686940) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098123534404) (lf 999873890375335944) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1062975421309026468) (lf 7453277327278972731424) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 8412634117704157593628) (lf 7046832167) (lf 7046832167)) (node (lf 15638012041) (lf 7305631303900850290696) (lf 15638012041) (lf 15638012041)) (node (lf 9076843046387410583718) (lf 7453277329477995986980) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552868493) (lf 954848892238331932) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 123159128408208) (lf 828747003226963980) (lf 123159128408208) (lf 123159128408208)) (node (lf 958547) (lf 909834889216999492) (lf 958547) (lf 958547))) (node (node (lf 46731190509587) (lf 1008926172627337306) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124077) (lf 8486511182484352008250) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 765699900402040852) (lf 52232909840411) (lf 52232909840411)) (lf 3227907)) (node (node (lf 4228112407) (lf 125358016593996) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 1117012562409111638) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321437) (lf 7969876227838769135638) (lf 15101321437) (lf 15101321437)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 8412724189696705167388) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 8191102041038283653128) (lf 1679437) (lf 1679437)) (node (lf 8121032805) (lf 8560081975002093977638) (lf 8121032805) (lf 8121032805))) (node (node (lf 647199) (lf 1116987274916986924) (lf 647199) (lf 647199)) (node (lf 1532083) (lf 8265042165009354391606) (lf 1532083) (lf 1532083)) (node (lf 48933972254741) (lf 7453223273088327909388) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 8560262135479863541828) (lf 958549) (lf 958549))) (node (node (lf 100066162565254) (lf 100066027552796) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911309471) (lf 9150539933640156676168) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 999890383049900052) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 53328528777233) (lf 136354072559706) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 122053643190292) (lf 1630279) (lf 1630279)) (node (lf 6778806307) (lf 7453223280784909303834) (lf 6778806307) (lf 6778806307)) (lf 3162443))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 837764094462738476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758931085) (lf 7969849198544423469064) (lf 13758931085) (lf 13758931085)) (node (lf 16040681643) (lf 8560199068592405823526) (lf 16040681643) (lf 16040681643))) (node (node (lf 7600842271574581133446) (lf 1116992771199516683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 8412697182392592056374) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65427317907479) (lf 7305793435686459179020) (lf 65427317907479) (lf 65427317907479)) (lf 2039929)) (node (node (lf 120409073868947) (lf 123156845821996) (lf 120409073868947) (lf 120409073868947)) (node (lf 140749837828256) (lf 8265096220299510841420) (lf 140749837828256) (lf 140749837828256)) (node (lf 15101305045) (lf 972885277557686292) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 7969624018563054534664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076773038304280612) (lf 8560199061995336056858) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227993))) (node (node (node (lf 106507) (lf 14630838362) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 765688905285664780) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 7453340386469849055280) (lf 15906676941) (lf 15906676941))) (node (node (lf 1319057) (lf 954875280517398604) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565960) (lf 999881586956746772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 892989)) (node (node (lf 85837127663780156267462668) (lf 123157785346106) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734143692867) (lf 9150621000632472748108) (lf 46734143692867) (lf 46734143692867)) (node (lf 105784551419033653416149022) (lf 8191048005539336503318) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 1026915284114751620) (lf 8264979100320919928860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 5903633718300100444168) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029942616103) (lf 7305766425083811184672) (lf 61029942616103) (lf 61029942616103)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 8265096193911231774748) (lf 7046733833) (lf 7046733833)) (node (lf 50033081294923) (lf 6125057697579801018376) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274597) (lf 882806693040783396) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552966797) (lf 1026906486276390940) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1071965575314260038) (lf 811059) (lf 811059))) (node (node (lf 1243039678052057092) (lf 1117012562409111559) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638576148527) (lf 7822338331533634011208) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955624935450) (lf 909815090625380372) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3383707)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853765) (lf 1117018059967332438) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321377) (lf 8560262110191096102934) (lf 15101321377) (lf 15101321377)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 9150611967044938924060) (lf 11745452195) (lf 11745452195)) (node (lf 12249124504285601153092) (lf 7969759126551875895304) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8121032777) (lf 909828290939273254) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 900819985864507403) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 8043699250522946633782) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 8560036924712169029644) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 8560289158177139441734) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 116558702215196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248542905) (lf 1117002666804428872) (lf 17248542905) (lf 17248542905)) (node (lf 6241869901) (lf 891809487940616212) (lf 6241869901) (lf 6241869901)) (lf 3424531)) (node (node (lf 1297089471455674384) (lf 126459138850916) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 47834057990211) (lf 101166210785318) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876195) (lf 6494019610548032061466) (lf 1876195) (lf 1876195)) (lf 3391821))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8486340038001930223660) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 7969885227341442498568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129757540335786) (lf 828759099868315690) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473613) (lf 981886982677020730) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 8486511180285328752694) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038389123694614) (lf 8560181039900245147660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1693419988130267224)) (node (node (lf 8043618171440365453450) (lf 102266795671606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 981896874993303628) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 972886377069330452) (lf 14832803997) (lf 14832803997)) (lf 3326235)) (node (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 747672307484491784) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 828753601639006240) (lf 125909316706469) (lf 125909316706469)) (lf 3440987))) (node (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 909804095509004300) (lf 16040714439) (lf 16040714439)) (node (lf 909415) (lf 8191237171017337569328) (lf 909415) (lf 909415))) (node (node (lf 1812111379) (lf 1117004865827602443) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 8043735281518988918842) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930389) (lf 747682203089190932) (lf 136904298930389) (lf 136904298930389)) (lf 2105565)) (node (node (lf 120957017759898) (lf 112163608428616) (lf 120957017759898) (lf 120957017759898)) (node (lf 55531042054213) (lf 1117009263874195540) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 7453223278585886048278) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391789)) (node (node (lf 6912663591) (lf 7527172387765978988572) (lf 6912663591) (lf 6912663591)) (node (lf 15638012103) (lf 7453160220494521352200) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777123) (lf 8191264183819008819232) (lf 131407277777123) (lf 131407277777123)) (lf 3424615))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 8412616103305648078876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012101) (lf 6272586614173472079880) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 7453232293481722200100) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42333143932933) (lf 15436177510) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 15101173961) (lf 7305586270103599759372) (lf 15101173961) (lf 15101173961)) (node (lf 131407076245678) (lf 8560199074089963962416) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 82814444134824463330082835) (lf 1008922874092453972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015911276715) (lf 1008908577555529786) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007636) (lf 891797393312530452) (lf 136354476007636) (lf 136354476007636)) (lf 210014640652350)) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 8412724220483030745172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 7453250300183650320406) (lf 1843297) (lf 1843297)) (lf 3522871))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 25841543503907) (lf 1008892084881113116) (lf 25841543503907) (lf 25841543503907)) (node (lf 13893214411) (lf 7969732104954111623176) (lf 13893214411) (lf 13893214411)) (node (lf 860263) (lf 6494019617145101828134) (lf 860263) (lf 860263))) (node (node (lf 7527046286980775231620) (lf 918828887084204043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 8043618185729653817398) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 828750301761896460) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7969885257028256448574) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 1035951068926492768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309023) (lf 8486421118188385828936) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 972867685371379732) (lf 122610245066907) (lf 122610245066907)) (lf 3326217)) (node (node (lf 14966579355) (lf 15033172054) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 9150612001129799385178) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821465) (lf 7010483408616565243930) (lf 17248821465) (lf 17248821465)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 1105931) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 819749695953223724) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738507) (lf 8560081958509419560968) (lf 14832738507) (lf 14832738507)) (node (lf 1117020816129425608) (lf 7453340380972290916390) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 100064886964278) (lf 1695883) (lf 1695883)) (node (lf 12349489316) (lf 8412670160794827784246) (lf 12349489316) (lf 12349489316)) (node (lf 120960776315076) (lf 8560081960708442816524) (lf 120960776315076) (lf 120960776315076)) (lf 7986798679)) (node (node (lf 120407194837147) (lf 136349911810076) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248493745) (lf 8412724213885960978504) (lf 17248493745) (lf 17248493745)) (node (lf 6241820749) (lf 108863999754260) (lf 6241820749) (lf 6241820749)) (lf 3326229)) (node (node (lf 15100813457) (lf 7379472334386467536924) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 999907976779907142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 909828290133966874) (lf 15504007331) (lf 15504007331)) (lf 3473749))) (node (node (node (lf 79174032212100) (lf 13691347020) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 8043681230626878980140) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 8191327221019652587528) (lf 6375989319) (lf 6375989319)) (node (lf 892973) (lf 7453340383171314171946) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 1116994970222805003) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 7822320309438543102010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 720658405899026452) (lf 53332287348809) (lf 53332287348809)) (lf 1153058410315186392)) (node (node (lf 33537319477275) (lf 125356540198966) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 1044946171204288532) (lf 6510338139) (lf 6510338139)) (lf 3244321)) (node (node (lf 11611185315) (lf 8486322014807327686684) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 891787497707831304) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062977070778040516) (lf 7453250305681208459296) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 918820091662532636) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 8559982879317617229832) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394310) (lf 7453250307880231714852) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 819740903416971292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1116987273641639980) (lf 12819243183) (lf 12819243183)) (node (lf 123159128408264) (lf 6125012663782550487052) (lf 123159128408264) (lf 123159128408264)) (node (lf 1657385143260479536) (lf 8560289146082511536176) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013756563) (lf 119855827861590) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 8486484160886587736122) (lf 104466155454618) (lf 104466155454618)) (node (lf 1794139) (lf 1044919782924828692) (lf 1794139) (lf 1794139)) (lf 2105569)) (node (node (lf 2080595991) (lf 13690912844) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348640) (lf 972878684648833046) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702001000833034) (lf 8412697168098940895260) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698537163) (lf 828753600028393480) (lf 14698537163) (lf 14698537163)) (node (lf 7047258185) (lf 7453277330577507614758) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 7822320307239519846454) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 7969714092754625363980) (lf 14698569875) (lf 14698569875)) (node (lf 135255098540210) (lf 8191246189211708604484) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 819742003734659206) (lf 1117018061242564708) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325087) (lf 8265096218100487585864) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 891803990382395412) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 123159932829786) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 909801899371872264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859683) (lf 8560009910810986151962) (lf 1859683) (lf 1859683)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9150404810258172526636) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 999900281473581064) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080077512) (lf 7969885243834116915238) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433759) (lf 1026920777309929483) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 1026920777310191670) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1044936278015803404) (lf 52232775720983) (lf 52232775720983)) (lf 16712130743)) (node (node (lf 102815008776339) (lf 116559775957036) (lf 102815008776339) (lf 102815008776339)) (node (lf 140750240546992) (lf 9150611991234194735176) (lf 140750240546992) (lf 140750240546992)) (node (lf 14832853205) (lf 972881979022753812) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 2886000675) (lf 8043555121041219354652) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 6493884492663606050824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162520133) (lf 8560172040397571784730) (lf 59930162520133) (lf 59930162520133)) (lf 3424599))) (node (node (node (lf 109960827576454) (lf 704519) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 9150485875051465343020) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695943) (lf 675616911396077580) (lf 1695943) (lf 1695943)) (node (lf 1941733) (lf 909828291610361904) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 981894675969933323) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 9150485882748046737466) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 891795194289242132) (lf 66526963769429) (lf 66526963769429)) (lf 1153058409375531192)) (node (node (lf 51129505521677) (lf 116560715481146) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 52232909938767) (lf 5903651740395191353366) (lf 52232909938767) (lf 52232909938767)) (lf 3522857)) (node (node (lf 15369347237) (lf 7822257242551085383708) (lf 15369347237) (lf 15369347237)) (node (lf 12101532535098123534344) (lf 1044909887320129544) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1062977070777794724) (lf 8560081971703559094304) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 8486421093999130017820) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 7453205256490795139080) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 7969786163542802956324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 981870489734168604) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 123159128375440) (lf 7010456379322219577356) (lf 123159128375440) (lf 123159128375440)) (node (lf 974947) (lf 972885284000301124) (lf 974947) (lf 974947))) (node (node (lf 46731190509573) (lf 1026940568519524359) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094124061) (lf 9150593969139103825978) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 101165807435796) (lf 50033349713947) (lf 50033349713947)) (lf 3260675)) (node (node (lf 6375596055) (lf 126457528238156) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 1026943867054456918) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321433) (lf 8560172038198548529174) (lf 15101321433) (lf 15101321433)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 8486511165991677591580) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 8560036922513145774088) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032777) (lf 855785095410728998) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723245044590002182) (lf 837769590141796363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 8412616117599299239990) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632900) (lf 6494001588452941152268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 8560289157077627813956) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 102265050841116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 981894675970048072) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810525) (lf 1044926379994693652) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 1297054836638056464) (lf 125359358771296) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 43435608825923) (lf 765696606900404250) (lf 43435608825923) (lf 43435608825923)) (node (lf 6913024067) (lf 6272640667264605274138) (lf 6913024067) (lf 6913024067)) (lf 3195211))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 8043618180232095678508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832738445) (lf 7969876220142187741192) (lf 14832738445) (lf 14832738445)) (node (lf 130857723248842) (lf 8191327237512327004198) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 1116992772475125814) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8486484158687564480566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 7453367388276404027404) (lf 65426780905495) (lf 65426780905495)) (lf 13872496543863466164312)) (node (node (lf 6862900449933387776138) (lf 125355869110316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 8412670172889455689804) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 999906875724562452) (lf 15101305037) (lf 15101305037)) (lf 3244315)) (node (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8559919828922833928200) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 8191327230915257237530) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277145))) (node (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 101164465160204) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 7305793455477668479024) (lf 15906676909) (lf 15906676909))) (node (node (lf 1450129) (lf 981896878281670732) (lf 1450129) (lf 1450129)) (node (lf 34638710399003) (lf 8412634134196832010298) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691900403601495457864) (lf 1044917583901540372) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 761917)) (node (node (lf 88521223397517) (lf 125356808634426) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 981901273039814740) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195727) (lf 7305631311597431685142) (lf 123710025195727) (lf 123710025195727)) (lf 3260715)) (node (node (lf 1368103) (lf 8412553052910864777244) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 828744803935240200) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273252903) (lf 7453340377673756033056) (lf 57731273252903) (lf 57731273252903)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 8412670146501176623132) (lf 7046832137) (lf 7046832137)) (node (lf 50032947060803) (lf 6272631650169745866760) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 909828290805055524) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6346382602072256233604) (lf 1116978477548142603) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8486529189186280128556) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7969687071156861091852) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 999917876880851032) (lf 679987) (lf 679987))) (node (node (lf 1243039678521843716) (lf 1117012562409111563) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4228341815) (lf 918844280918343752) (lf 4228341815) (lf 4228341815)) (node (lf 12765561280206010400794) (lf 972865486348091412) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178761)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 8412724223781565628506) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490593) (lf 6051252716781923729434) (lf 141302345490593) (lf 141302345490593)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 12550791339) (lf 6863008545114027376684) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285601153036) (lf 828759097586614280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835916005) (lf 972878685722574886) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 900819990360948790) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217476) (lf 7453250294686092181516) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147447) (lf 8560289168072744091736) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 10469687324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819243169) (lf 8265123239698251857992) (lf 12819243169) (lf 12819243169)) (node (lf 6241869853) (lf 909823886718533652) (lf 6241869853) (lf 6241869853)) (lf 3178773)) (node (node (lf 1297089471455658000) (lf 136354743648356) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 56630151012419) (lf 909818392046288934) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789635) (lf 828755800259641370) (lf 15369789635) (lf 15369789635)) (lf 3457357))) (node (node (node (lf 1368199) (lf 12482723851) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 9150422824656682041388) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 8191246156226359771144) (lf 1695823) (lf 1695823)) (node (lf 130857051963562) (lf 7453277332776530870314) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 2214731785) (lf 1008908580441292858) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 8560199054298754662412) (lf 1777753) (lf 1777753)) (lf 136905775456473)) (node (node (lf 8043618172539877081226) (lf 109963377180726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 1008918473160179788) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 999907975236206612) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 765686706262409224) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132933) (lf 7231871362397781671968) (lf 130307766132933) (lf 130307766132933)) (lf 3490139))) (node (node (node (lf 1269899) (lf 15301927012) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 972854491231715340) (lf 16040845519) (lf 16040845519)) (node (lf 909391) (lf 7453376415266868084784) (lf 909391) (lf 909391))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051498) (lf 8265096210403906191418) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762026697) (lf 765696601867108372) (lf 136903762026697) (lf 136903762026697)) (lf 1941725)) (node (node (lf 990879889489084556) (lf 116561655005256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 8265123246295321624660) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269373598) (lf 828753600967917590) (lf 123160269373598) (lf 123160269373598)) (lf 3440941)) (node (node (lf 88859811120685952352403462) (lf 7822320292945868685340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 7969669054559328321544) (lf 13490512009) (lf 13490512009)) (node (lf 128108608643271) (lf 8560262115688654241824) (lf 128108608643271) (lf 128108608643271)) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 8486403079600620503068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 7453178234893030866952) (lf 13490495625) (lf 13490495625)) (node (lf 135805324288167) (lf 7969741127546529169444) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 16644104312) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 981879282807259180) (lf 7449600047) (lf 7449600047)) (node (lf 13758963857) (lf 7453160222693544607756) (lf 13758963857) (lf 13758963857)) (node (lf 7449976937) (lf 8781560002974881234992) (lf 7449976937) (lf 7449976937))) (node (node (lf 10403111059) (lf 1026937272601968724) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1026922976333447226) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 909811792090447892) (lf 136354006204616) (lf 136354006204616)) (lf 210014640521278)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 8486511196778003169364) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018337) (lf 7453277321781414592534) (lf 53332690018337) (lf 53332690018337)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 1026906483659030556) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221763) (lf 8560027915313891016712) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 828755801064947750) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139275) (lf 954857684640038923) (lf 139275) (lf 139275)) (node (lf 11879686289) (lf 8264979114614571089974) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 7010483400919983849484) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 8560199081786545356862) (lf 1859795) (lf 1859795))) (node (node (lf 10256777031044682629126) (lf 1117015862219309152) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732412989545260630046) (lf 9150503904843137646664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 999889283538255892) (lf 122610245001371) (lf 122610245001371)) (lf 3178765)) (node (node (lf 12819095703) (lf 15301640278) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 8486529217773582450784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101272225) (lf 7305631313796454940698) (lf 15101272225) (lf 15101272225)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 85771235328007) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480331) (lf 891813890416492552) (lf 15906480331) (lf 15906480331)) (node (lf 136355080093924) (lf 7453367402570055188518) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302663) (lf 981884780365135879) (lf 1302663) (lf 1302663)) (node (lf 1507506) (lf 8486457137089800208438) (lf 1507506) (lf 1507506)) (node (lf 48934106587207) (lf 882806691430170636) (lf 48934106587207) (lf 48934106587207)) (lf 7986798647)) (node (node (lf 102814874558611) (lf 102266124582956) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248493729) (lf 8486511190180933402696) (lf 17248493729) (lf 17248493729)) (node (lf 6241820701) (lf 111063023042580) (lf 6241820701) (lf 6241820701)) (lf 3162391)) (node (node (lf 1008894837821505680) (lf 7527046286976412385308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113812943986883) (lf 999910175803162698) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859779) (lf 999900282681540634) (lf 1859779) (lf 1859779)) (lf 3490133))) (node (node (node (lf 900799099506311300) (lf 14228185172) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 8265042159511796252716) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8560262102494514708488) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 8560199070791429079082) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 1116994971498381370) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 8043681238323460374586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 738672804676943892) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315186360)) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 6510338135) (lf 999917870841004052) (lf 6510338135) (lf 6510338135)) (lf 3277089)) (node (node (lf 125905692565667) (lf 9150404801462079504412) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 909801896485748744) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070778040484) (lf 7231916398394055458848) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 8043699236229295472668) (lf 7046750245) (lf 7046750245)) (node (lf 15638143177) (lf 6125039683181291503624) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 828759099465662500) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 837755301926486044) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 1008919579920498832) (lf 6272586616372495335436) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 202317522370608) (lf 909831590682116158) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 14161240211) (lf 126452897726550) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 9150566947541339553850) (lf 104466155389082) (lf 104466155389082)) (node (lf 52233044189211) (lf 738678302235164692) (lf 52233044189211) (lf 52233044189211)) (lf 3162371)) (node (node (lf 4228112411) (lf 119860458373196) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1026940568519524438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315872) (lf 999900282413105174) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 8486484144393913319452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 7453232278088559411208) (lf 14698504387) (lf 14698504387)) (node (lf 860261) (lf 7969786164642314584102) (lf 860261) (lf 860261))) (node (node (lf 253963) (lf 1035922479140667399) (lf 253963) (lf 253963)) (node (lf 3959840787) (lf 900819986804178998) (lf 3959840787) (lf 3959840787)) (node (lf 981901281160872082) (lf 6493992581253686394892) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 991349) (lf 8560181070686570725444) (lf 991349) (lf 991349))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292335) (lf 8412670170690432434248) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 909818389160312852) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 999873891919446024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 6272631660065350516762) (lf 6913040483) (lf 6913040483)) (lf 3457353))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 7527109346167288709164) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738501) (lf 1044936277747367944) (lf 14832738501) (lf 14832738501)) (node (lf 16040960171) (lf 7969903258232626429990) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695903) (lf 1026920779927552054) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 1116992771199778870) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 7231979437793722482700) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943)) (node (node (lf 120407194820755) (lf 11543429164) (lf 120407194820755) (lf 120407194820755)) (node (lf 140750240546976) (lf 9150620998433449492552) (lf 140750240546976) (lf 140750240546976)) (node (lf 14832853197) (lf 1044939574134423572) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 3422871587) (lf 8264916049926136627228) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 7305541231908302716936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139018789) (lf 7969885237237047148570) (lf 57731139018789) (lf 57731139018789)) (lf 3490135))) (node (node (node (lf 109960827576452) (lf 1106006) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827023) (lf 738667307118788620) (lf 1827023) (lf 1827023)) (node (lf 1941709) (lf 972878686393663536) (lf 1941709) (lf 1941709))) (node (node (lf 1187977) (lf 1026930675532202056) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 7822338323837052616762) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 909809593067159572) (lf 66526426865737) (lf 66526426865737)) (lf 958557)) (node (node (lf 33537050976269) (lf 12482953274) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087639) (lf 828747003898052630) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 125905692565637) (lf 837755298369716252) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123517960) (lf 1071931485487005704) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892455) (lf 891813892027105312) (lf 1892455) (lf 1892455)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 9150503880653881835548) (lf 3288637449) (lf 3288637449)) (node (lf 8560262138234951729288) (lf 7969714090555602108424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870067985174806694) (lf 8191147092427720228900) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 981870490002604060) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 123158994157712) (lf 7231817308207136849932) (lf 123158994157712) (lf 123158994157712)) (node (lf 974931) (lf 972886383511928902) (lf 974931) (lf 974931))) (node (node (lf 1243008891726479364) (lf 1026940568519524363) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4094009373) (lf 8486529196882861523002) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625001034) (lf 855771894291628052) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3482023)) (node (node (lf 6375858207) (lf 136353133035596) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 1035951066443415638) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025179297) (lf 8191246163922941165590) (lf 123710025179297) (lf 123710025179297)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 9150593952646429409308) (lf 12550774955) (lf 12550774955)) (node (lf 51132458688525) (lf 6494019600652427411464) (lf 51132458688525) (lf 51132458688525)) (node (lf 991337) (lf 882806693175001126) (lf 991337) (lf 991337))) (node (node (lf 1187979) (lf 837769595577647158) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 9150485880549023481910) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632852) (lf 828753600296828940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991351) (lf 8191327255104513048646) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 109961632350236) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 1008916274136924232) (lf 12819308721) (lf 12819308721)) (node (lf 6510321755) (lf 891806189405683732) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 10625756950164884652048) (lf 126458870415456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 999883787524096026) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024035) (lf 828753601236353050) (lf 6913024035) (lf 6913024035)) (lf 3244363))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 8264979109117012951084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906480269) (lf 8191237149027105013768) (lf 15906480269) (lf 15906480269)) (node (lf 130857723248810) (lf 8560262118987189125158) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1140957193) (lf 954865384912748602) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730988573316399126) (lf 9150566945342316298294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 7969885229540465754124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693419988264583272)) (node (node (lf 8043492070650799079562) (lf 126455380754476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 8486457149184428113996) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 1044942872669356052) (lf 15101304989) (lf 15101304989)) (lf 3277083)) (node (node (lf 12013838499) (lf 6863008536317934354460) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 675614712372822024) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304034852) (lf 7453223284083444187168) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359067))) (node (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8486421102795223040044) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 855760899175251980) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 7453367408067613327408) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1008918476045942860) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 8486421110491804434490) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900407449987481672) (lf 1071939182068416532) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 1711431637323710524)) (node (node (lf 121506840682637) (lf 126456320278586) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 1008922871206690900) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195679) (lf 7453205264187376533526) (lf 123710025195679) (lf 123710025195679)) (lf 3309867)) (node (node (lf 3691307043) (lf 8486340029205837201436) (lf 3691307043) (lf 3691307043)) (node (lf 110514274869385) (lf 7231799291609604079624) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214782563847118798918) (lf 8560172043696106668064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 1333122667527847972) (lf 8486457122796149047324) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 99739700883462732043010058) (lf 6493992579054663139336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274597) (lf 1044936279626416164) (lf 7047274597) (lf 7047274597))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 401453) (lf 9150611975841031946284) (lf 401453) (lf 401453)) (node (lf 6107619411) (lf 6051252709085342334988) (lf 6107619411) (lf 6107619411)) (node (lf 13651122103079349665842) (lf 1044953873154637912) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 1117012563684425818) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 8043699260418551283784) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287405265141786) (lf 999887084514967572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211529)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 8486511200076538052698) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 6125039693076896153626) (lf 15101305049) (lf 15101305049)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 12550758563) (lf 7379517379178834346028) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 7453277314084833198088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608659657) (lf 999900283486847014) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 8412634131997808754742) (lf 12550824099) (lf 12550824099)) (node (lf 120960776315090) (lf 828759097855049740) (lf 120960776315090) (lf 120960776315090)) (lf 974951)) (node (node (lf 85232590957989897477251082) (lf 119857237147676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248542897) (lf 8412697192288196706376) (lf 17248542897) (lf 17248542897)) (node (lf 6510321749) (lf 972874282441244692) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 15100813471) (lf 136354877866086) (lf 15100813471) (lf 15100813471)) (node (lf 56630687883331) (lf 999890384593862694) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 7453250302382673575962) (lf 15369789603) (lf 15369789603)) (lf 3490125))) (node (node (node (lf 1630343) (lf 12483387450) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8560181037701221892104) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 8560081977201117233194) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 8560262104693537964044) (lf 53332287348821) (lf 53332287348821)) (lf 136905775325369)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1026932871938097228) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1044943972181000212) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 15235080355) (lf 8043600157037493141532) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 792708304429285384) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 7305658338692754096160) (lf 130307766132901) (lf 130307766132901)) (lf 3162463))) (node (node (node (lf 1400971) (lf 15301959780) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 13893214409) (lf 999876089398591500) (lf 13893214409) (lf 13893214409)) (node (lf 909359) (lf 7969885249331675054128) (lf 909359) (lf 909359))) (node (node (lf 3422740499) (lf 116557561380948) (lf 3422740499) (lf 3422740499)) (node (lf 11584834534455804051482) (lf 8486457139288823463994) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930377) (lf 792718200033984532) (lf 136904298930377) (lf 136904298930377)) (lf 17181802716)) (node (node (lf 120956816408716) (lf 13422477384) (lf 120956816408716) (lf 120956816408716)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926708908190) (lf 7305658333195195957270) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457325)) (node (node (lf 127005875298467) (lf 900805693153017884) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906183) (lf 8191029983444245594120) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726957799) (lf 6272640672762163413028) (lf 135805726957799) (lf 135805726957799)) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p28868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe40e680fd01ae00c411787730ee2205441387130ed21cc400781fd016a0d541de85ef08ba39f41e9c05f07a540f6141818f00ea40d481dc2f9039a40e61178fdd8ee2209c3c88fdca06f067c2c15035842230e2819ce45206339cc817c21118a13f2e7e590299b72409e60382111b853f2e8148075031e409c0c7807505063f2c72e8d8705f2073407e8141205b3ee41174fcb850608440c7807518722fec17c8fdd01fa3f2c0a0502b8ce209b2814d0291b720b446b8502980ea063c81290279c5a38a46c08cb904f20be407e8247028208b47dccfb90ead40961688d8704222fea3cac7e50f29408e736821118914086547901f8ace2a1a3dcc7970f711d464128750a03b03e4092501b80fa0694802501981e20a2c15450178336034a80ac1d303e5404e02c804500d140463118f288e6b1cd405a500f80863c22806c04300b23e1a805c0451e113c860228f20a013010c7904fd380aa3f4a803c0f508da034a802c0f508de034a801c12d002a03aa037c04700dd1d0e4008742a0030c744b44fff8f4a1c727fec43309213fee7dd81ba9ff31abc3c24ff78f4e1ed641387b49feb01fc14480d29fe703c40e34f65816a3d940934ff1817e03441544fef90761c0a7f6c22f001604ea7f5c03101191ce639c80b49fd316140dd4fe784860aa27f2c051024d3f8e05d80cd05513f861c785ea9fbf06bc1a8472f8e5e02d2407c82d101e1a7a7eec2f9064d3f6e028803507ce018a7ecc76103691e4e40087929faf098c1544fd5851a3e627e9c0fd031a01dc17c82d102763f0c7e8cf670ea93d6e00780b51eb61c427e7c7e50eed3f360c780751f991e7e40a879e8f5b1e5c3d64fcd864e04ec7e5c7950fca1d627e4c73101693f1e019805101ba0584031873f022d3f16390872a9f8703f40924fc18a6e127c2b08518901301744044fbf9f4a087c3b5881e9f4b1abc7d24fbd90761e2641687889f773d9c3b24fb990021dd27dbc2eb05c53ed61158fb381123ec63bb87e50e593ebe03d80e704c63df27d6c1e105913eae14582009f531b5c7d3c6f7103220b4415476b90161daa404c28b10113e9635b86d69f4720ec3ecc82d0fb13e867b387729037207440d47378e6e02d27cfc7cf0fde21023e0c82d0f813e760e183509f371b042b387069f33068c19a4f978c3a3b7a7cac2ab063a0bfa39fc73f104e1c7a7c9c47101a53e4623e857e9eeb038c7ba4f4f80b6069c7a7476f904a1dba7c7c64d0c1d3e360d585829f17069c16c81329f131d94390c8150e4104ce02d81329f0f038c032478790721e1a7c2c0cf06691ca641387289dc71a7c37b8ee310193e0e41b87069f031abc79d88378dee3b8c41b4f7f9d961fc27bec04901393dee41387709ef3070c1a94f77830a058c05a808b0e5e20943934f7580f6010c04e47338e6602d27b9c0b507861ccc3d4c8150f513dc61ad84d107893dbe07e8f629edb01147824f6b81023da623580d29ec73d8c05a4f67902a1d2a7b2c74b102a1cca7b1c7350e9a04923a3c8250e8d3d2e05a8f4b0e393d8640087569ebf06340924f5d904e1d4a3d2c8250f493d6e41387309eb31d840db4f5781c206d405a8f4b0ec1056603e81589eab06d408b8f538ec63d46413873e9e9f0b640964f4d81ce0aa20aec07d020e05727a5c8250e5d3d2605d8f47817a0cd27a2c05d052e20260e9820080d7016403547178e2e20227a1c6b70e0a3b3436a4f41808e3bc2075c0eb00c93b4603e815c8f0b1adc76847198726156425e41df8e321e120eec1dd03be1ab279fc1f505a53cf632086e48e37205c38d88371e771adc3834f3985620b1a798c6f70b1a3cc44154f378d9a1c2c17786e89e6b075402481f29e671b0c383478190721e02798c82d0fcd1b6635786d89e5f153c37f481190221a7a3e1c81d0f853cb63ee87ef0f191f5e41c87d68f9320e43e44f2b85260902794c7030d1620dc41c88028fd31b5424bc589103620743f4448d891a02fc24b4f278bca1bf425e4f258d66138424d84b49e47005401483a883af075c0ea83109e43016407680649deb0d9c77a4f1f817602fc2bf4f1d88f206a42bd4f1b817e033c0e343cb80be0f2a78cc7ab0e9b20043a645fd879a17f430286ac9e2f0acc1624f158cc21ac42eb8f138dee1fd440e882e9e23017c23983ca80cf0164079841100cd3c3e23e80d29e1b067c2bd46ed8e161bb2375c6cb0dd53c2e075819b038d3c260758f0780b20192205c0eb00b2102c03347df904a1f7a782c059082601a2781c4ff0dd93c0633b86fe9dff166c77ec46f09293bee32686490d961ab277cc05901da01a277bc059081a01a277ac08108e610c22d4c5a90b461bfa777c5990b261bfa2bec08106c23bba2bcc57d019e15e2775c46d1dd53bce0cf859b08de15fa778c05901de101c0334eef888611ac2184eed88da0ff41e54eeb87fa1252774c1f103d200b2773c55d0dfd3b9637b87d71dc720e44144ee183b6090276fc6af0dae174c76ec8190fe720b43f94edb84a23b6637b877f101620c276bc6771dab155437f448b8a6e1462241c4830916034a769c6af0d6e184c30b86190cf23b4636b8ecf8e0a3b3640b8ecb907220da764c10f02ad3b1e35386a30c26183414c82009d8b1abc35e86d89d87129c254802c9d8314dc2b08ebf893e145a21dc6630a8210ea36ac6af0da9) (ReplayFast.packedGroup 6 0x49e02981268253014c094412b80a604aa092c0530249107e03c841e811701cc04544b78d6612da117c077045d108e03c84228daf1abc36b46db8d5e1b6a25ac6b3096908b603b822c8baf1ac42eb45d18d6217422e9c6b10ba51fee40e8810820b207408247f5903a1fea3e6c81d0f991e0e40e87828fdf20743fa47d3905a20a23ddc82d0f751dee416877a8e27205438947b3902a1f4a3a0c8150e811cbe412872e8e1f20943874799904a1eca3c7c7990f1d1db63cc876c8ebf1e643af47ed8fde1fb23eec7ef0fb91f3e3f787ce8f8f1fbc3e347bf8fde1efa3d8c7ef0f611d763f7875c8ff3202c3fe47bd90161ef23d7c80b0f5d1c5641c87148f4720e43fc47978f2e1e8a3f1c8010fc51f5640087d48ecf20043b34711904e1c423cec8270f391bde41a86f6905720cc37b482990561bda409c8290ded203641886f68e7720bc37b469f90261a7a38ac80d0d3d041639d8104801f1c5400747138e26003a388c711001d1c3e387800e9ddb0be40c7827f064d3bae07e80531ebd3b860c290389d9301747d54d8580fe3caa6bbc05f1dd935c60778eea8fcb03cc77f4431810210c2052c07b0149028603d80a084030174100420980ba0822102c05d0409080e02e8202840f0174103424180fe09023bbc07f1dc10f3602f83cc826b016c09a406d80b201b204fc07b013d027603d809c814701ec051412f80b604ba034c05900d11dc603e8ec882af01f40ab415580fa05520adc07d02b50f3e02f83ce87a3017c1e8476986ce3c423acc0451df11d5e0778f6c8817011c205412d85363e4a05ac0b5025a39147398dc91cca09dc03a81cd0eae37d4070875919a2091c0b1822b0eee1f943968089005e00c401d877118a11d667398d85205d1d5e73281cd1b9201d473982771a961d5c66880db048e00dc0b38fb48eaf40c4075c05b01d504b605a87690eae04b46e18e2d1cba330c03a818f05060be40e6822f0eee1f943ac8d771f7640ea096c12d1fda35c481a81cd04223f0e13c8c151f862f426b8c07504f238a46178de119720be406f81630062091c6b8412da06e04b47f6d0251b7104b60cd827900b6063c17c8fed025a09e40e680f71de208445f3816717a13fb603b8cb91a5e091c07d8167045a3ee409d4757816a1d5c6e18e2d1cba01d40c782f90506073411787770fca1d647f6903b9bd640e469e413180b604c281cc07501f6058409d4fed80b6066c096801501ee3fb23abc7690eae40de81a8e28a067171c016502d88a612423bfc80b0efd1d5e3b48757205a40948198279039a03ec778816104223052819c21117cd40b613c8c2f1b72378406f818f05f234bc814c161204f1d4c0da47578ed202d43ab81cd033609e402d812d002a03dc7f690258422301a801c4570b513fb6072807b1de2057c7f64757816a36e40cd805b025a03dc00a82f9031e01dc13c900302be04ec3ab88010eea0a7c116500381ca01ec7f6c09f013a07f40e34ed58e1a3b523b4c0b50ed2370c7168e5d00ea063c17c8283039a08bc3bb87e50eb236146618d771f7637ac0b18ef101f634f27ddc05b033604b26bbc07501ee04ec0b38d3c8ed302d43b48d771f763f2e022820b1c193eee02d80649aef016c6bb8d851f76082c6d9804500cb03bc0324fc381b6091c0b18f869f7709e40e68fbb00b6082c09680bb00ca3ecc0228ef101f6348a7ddc0f71de23ece7d9816302c231ea7d9ccab02ce346a7c3c07705f208bc3bb87e50e5a3bc400180889de301dc0c782f9205a04ea3b4c2791c5236e403b818f05f235dc6f080e11b0a32e41238163045a1ddc3f2872d0eb21da23a9c0770ece1d8c40088270eea1d4c7f64d858086016c7c34d7780b6066c8014d719f6608b20fec70d1dad02d605a81fd1c8a39cc6e48e6504ee01d40e6874b1bea03848068cd1048e058c11587770fca1cb4044802f00761dc67788ea08e97082c398d00b1c4103ae02180ea83fb07f46e18e2d1cba361c03a818f05f20a0c0e682d1207107f680681fd0e6236fc6c28cbd01b6082c706900b1bca058c0c781411f7606d2398c27900ee07343988d71190e063c17c80db048e08bc3bb87e50e5a1d643a58d7702c61da6044800302751d2e805820b1af51cc60e6807700aa09e40c982d10e62326c123822b0ee620543a5901d1a0d1cc61688193039a01dc13c82f9207107f613c8e291b72360465c8077031e0be407e8247045a1ddc3f287590276059c6974141831e01541688fc2816b40cc0fe87691c5a38a46178db91b0201dc17c818f01fa3f2c0a0813b016a0ef67ee8de0816b057c28680df00a201dc13c80e51efa1dc44138731077a02d4728845d206d0ef63b888270e620ef27bec07700f608bc11681cb04863df47024fcb81fa063c06f82f900ee09e43aa87530eae205441388010e821d8c3ba822f045a00140e582431c0a3f2c6f081b51fbb05846974fcb809201ec072809d1a5e057c08b4769a04a1da2779c07502be04ec07d8cee8ed3409c1418075031e40ec81a8e5c83fb40cc7e5850d03fa40947168e29185e36e465c827900ee0be406f818f0062091c11687710eee209c3f287310e5a02240b18de1077a3bcc72843bd81be014413c8571016907f6814903300ea063c0fe8e2d1c5232e413c82f9048e3f7411641fd831e01d402a8283207a30fc72e8d871986)) (q (ReplayFast.packedGroup 6 0x391272ec18f030a37d2722c2a51b723eca714cf67028136e60af8f751b0330540b08be69a5f0194152834319963dd462443bd85021cca002c065000a0cdc71d4005877a38a46dc8e45000a36e47148e45077a34bc07d8e771b010ef66dc83bd1cba019219fc33f0dfd39f62ac86fe800b000c00288249cef0be413f87510ede39b4005822e9cdb0be40c7813a9cbb0d0c71d4e53a0120192716c32d01a5384e14681ab200937ae0d585fc9b871a146c3c5c10cb534f60c2902699bb0d5c1e041098ce209ba032c065021239b2096c1a700b604b2661c12f00520f2a61fc1b7011630be3948762821301940848e60902b0d941d6469f88fa32e22fec29b1e1d15b623c83d0877716ec32d41d18e821caa084c0651b8a07440e682770212091c0328c2f02c63c44659803b18923d04749410980ca1a7c66540b588f20f2a032c0b51cee01947168dc31cba330c19c8deb0ada30fc0848d3c876b1d4409e410984fa07340b1803101b2061403a805501f608547428d810e8e1c3c39783bb1b0e11741aa88151e9e0f541da810b021217f473e43bb88ba0d5440083bb1cfa394c1e5456d998638b413e8dc31bd6058c06c80391a7a00dc716827d030a073407d8e4705e6384c022807500aa36043a387510e5e04f466e856d024e361c0d38f471e0d15b6286845d0ada3e347414cdd859a0b640928d868073092401c4cd59e56045a418c7210e823d9c4188062996700c406b8ea080cb39dc0e882771d0e01946df8c9b039a341c206c0e102d200dc7784065842210340328c38881b073413b820b042632cc0178f6d081a00dc6b280ef1e0910360178cdd18f600fc66a840d00d532ce7888bd119ba1d5c6594f6d97a200dc5f34f1181c2058c778c2471d413a1e05a8e87067236a2743c1d1185e3bc46f241d19b7207447144e77816a01ec806869f1c5a370c72e8c3f00aa073413e8075067237ac0c280dd01d208547428e771e22361c02d81a71a7a03ec0b08d810e5e1c3c22e835501a60a6c74384671cfa0fec1e54f1181fa03740c280751ca63c44031871d0e8e1cbc387812708ba0d541dd83cb1cf93c4603a818501fa394c06e8d3d02c23604397870f06aa3a041da8e7c9d0311b41e54e77806634f2729c3fb081e101473e8e811cee133c1ab812718471d34007483381ca20ca34fd00d206e403405a8f11039a082c1088c07185e394c34f426984d21bfa34fc275180e2f9c0b080e118460124074869f1eda08aa7b8c78710253db6121874b01393d7e01583aa9e571d1c39e4f1183a236e277fc72f1eb13be6259811899730a6c342469f830a1a7c3ba4c2f83a2073413a80b5185e3be4655824701b608ac7e7872d19713be60e682750672332c6a3824701b6059c01b8ea0985f08446178e538672403c8114e5185660c42723c13b1f7208ba702c45701413786338826a997332ac7d98d1b006e0222617d00d182920b633087d28e9702842ae817a899319bc37f43738ce63b9a0e8c0b50e9637842648cb9185e087472982171c0a038413a804903a234bc028818500ee058407d8033105a06d411487650ec21c3c390874106aa018c08c83d506e612c47238e4f8bc20eb20e8cd2f1fba07426c0c73d022d074671d81d11f1636025dec1a70265074618c8815006603ec71d8051030a2ef403b83d503a2393c3718ef90e8e1d443978801027a15b428485951ca13be639e8761023206dc25885850a15074601980fb030a074439e8761023213ac0db41d18e8e07447754cb9a01a132234fc767036913260708cb9048e058c69780fb006e02243958741022d0bee3eb85630a2d08b61af83aa83a303f43a3876f100208b411586c909920bec0e882d303be1a7a753c0e908a6028201cc03903963a860448fb1045520c608c84e1024d20be07981c686cb0d941b186ac8f230124134845901411d2e05a83391c7502d605a82cd105e1d2c3c842e782ce0b9a3a5c82f0e9620c241ac82b0fda1622418d03500cb01647e580648e9720bc105821104261d2c6d98c070eae374a3a5c82f016a0b340e68277106220d4109821104163f3c39687750f261d2c7508fc318a13a8677c80db048e3bb46fa8e211d4e058c022808900d600ec2068ea09df33bb46684835845620d41238c9a8e9720bc3a58ef184160844706900b187139ce079848e90731efc415474b905e20c405a82cd0e96082c1088db32016301a3a5c1cd04ee20d43ba879304223bb43a58c50906b08bc11582f9048e3342418c82f016a20c416687919ce6370c72e82f904fe07343c84831a01a20bc4189034906712548018490906320bc80680b5205e073413b82cd0422301c17c87919dda08bc7bd879085cf03ec41242e185c21a94173482f816a0b346dc8e451c5238b417c827f105e32e4123822d0eea1e4c776482f9b723914714827f05f238b405a82cd201a30bc06f882f1bc220b4697482f9a5e36e417c818f105e057c13f80fb1f9920be072827f1efa1dd43c98326905b0614814482984fe3e1a413c0d91eed17f602f85fc904b09fc778481d88c23dc240ac0fb1f8d20460c3901c9017017c8034801830e3f923fec0731fd5018e02880628bab1ac42ea413b80ea04ea046c073011908ae03b822a827b01d409e43c380ae0f0a044c0730111108603c84208783015c1e043c580ae0f1209fc075027d) (ReplayFast.packedGroup 6 0x70c1a74e1d86320c32706c54f085614aa702c5511be937ee3f385889beb052c2964df187323c9a6f2c5bf0059146e2b2851a9baf1adc36c4dd38cc610f26e4c5bf0b7a00b26e2c4ed030236fe0d785909b7312942954d1b8a72346a6d9c81b1d8936a611b86569b173e9c36a4d81846e0c2a6bdc2371ae70acc1854d4b80f201cc21e4d478fb634f640d86d89a731c3437f4d2f85560c741814d1b893a1472668c293060e3e62665c07908c61cba65ec54f0a6132ce1af83f3079530be0da8c2f011132ae025809e993705646b94c878e521e9a63dc16901111e562e08654864f09e439b8795064d31662ab818098a300d41ed83c31ffe018a624cc391cfe0f9473a4c3987b60f7c73c4c078086027a5fdc1a1020e05525e8c67708b5149629287709067022461781b6905304341598154904b03b40238ef68f27064c16881248eeb17841d583af0812153425f474b83e60ad416340b586be02d213ec27d039a3a821ddc66d077505660aa8159021e14aa305c2a901a21242304c41100d90b9e07a82a882071724819406588de160201cc6090c161ab2002c55b0dfd000e03280050006035401c81031872037406b8de5197a08347068faf009205042b141038072000c03281031bca03648048cbc820700e400180d5000a402c706806d041e104c733403980060014032803901ae0b9c0818c9a8e63169c24642e7800600e406b80dd000a01943988cab05ce0cf466842e7839a0b9a398c003007201943a580dd0e611d2e001803901ba00140e680a9015601943a58df51a360be407d8e4702be3ebc1068dd68e9700e400281cd000602a40558065041a0d0c7478d471c3a0be407d8faf02be391a2b1c17701d70d2437f4039800600140328039180e03548048c9b01b236a4805806d1b66104c1078dd28073000c03280eb007105061338e0481d703ac19b833d199603646f840eba01a158a01cc005039a000c055806500723a0c0759009028108be0218faf04c61d2a0a0c14101f6209466880d91be9050668d80d918f503ae0028065000602ac01c8d2f0686019201cc0391f6640246c0403982be2f441a18039199603ac6244039839a00e40e68c5117f60be40a08fa1045d00e66658f75048608ac3b98e8f1c52362a001c06500061dd401c472d893a145a01cc0031cc2000c7328005007201941068dbf031e36fc7068793197a34e40b383430e5a37923c9c0e70f2500e6001806500721dd619b8e6085f70ac4162403980ca000c61c8e651cc236fc8048cbd1a72059c01b80fb031e0d0c7aa8de480070014032803900060bec4144731866e0cf46f842fb84fa073417d8337199603d4146833d1be2058c7f38cb285f7039c146820d066e3f5c70e400380ca000c6e4873103120bec6d447318072000c032800502060bec07a8da9193600c43ba80630e461d9c39881b48eeb36a464d803104fa01dc02a8d0702d206d41ea87630ec21ca4397808b08ba3ff2081c0e705f608340818db28007019407a80028ae33f14045400380ca000c0c78e5d06863a3a001c039000a0834032857100063a3c66883431bea352c0b1872d806203ec7aa400380ca001401c820d0ae209f40e6807700aa0be411787730eea3dec7e787211ec21d9c7e4872d08ba20cc7d98e6d000603ec0318c7b1a360f5404581b7086616142474833800a07340328039041a15c4173c34305ce332a2b8c5711c423a3c3c9cfaf04c60124050855d068605ea2b8c27d039a01dc02a82f9045e1dcc3ba8f7b0e423d9c7b087931f92050462c8833190e39b409f80f705f234f47768571059a37ec691c1a90269321e0af8faf1bae05846914c63868a1bfa419cc6302be39b4001806307aa11744194c639f5e0d0c70e4c5985f235ec7798fae982b19bc32d42e785ce351a081cfaf04c601243a54039800a0194081803910530cdc6e240398072158e19b8c48807300e42b147538e8e3d6201cc33d04fa0cdc3a9803910512eb62dd85e490533c8470e475382c637c22b1d00d066e332a081c06501ea001413e80650206301c17d8da92012326c2b1873182d2341a2b1c0391e4236ca17dc3431b89040e002827d039a01dc02a80650ac61cc472e8c6318b22eb46288c1505f220944148e770ea608bc00181030496093439381b70eea3dec04585411ec23f2440982fb027d316613e803918b23c847104c5984fa00e462c4c6381063eca398c1cd17a21cc462882e717cd1cc613e803918b21cc2630c28f055131660e682e71e42348a5e8c1670686351a2b1c00504fa073403b805500ca321c7228e5d1b7231445e88c1505f23f4c03d8753045e2fec0db87751ef6016c2c28f611f9204fc22e850d0ac631840d48f1d01a63164147846718c536e600281cd1ca636e2722cc87000a07347228e8398a2209407d8be69c8b321c00281cd201e36e6668882501f631ea697ce8f039a209407d8d46990f0194002827d039a01dc02a8d2f190e39747228c5117a20be403d8db9045e099c3b98f7b1ece3f240a0845d17f6016c06981a918c211a46e18c629c8b40247d94c879a5e001413e81cd00ee01546438c5117a20be40c7807b045e1dcc7bd8f671f92050422e8bfb00b6405a643c00504fa073403b805500b2403c66882f9031e08bc3b98f7b1ece3f240a0845d190e066c069830f10bd34be0af80651a5e))) (q (q (ReplayFast.packedGroup 6 0x13b461b88570d7a1b6440c88170fa63b2c32f86690cb230a468ac6790e0934063e98c8390321b6a63ac3130d5e20844158ec5209d21fe68a8d0102c631d2122c13505e2222c1228c8310fe21426dac45b090a0eb26d0c393092931ce37b878f1f29236603d807d02f121fe03d807f10fe31cc467866111b2223418a8d6d0a8e14f44608db1119135b635b8d1290ff345c061802304020d0c19b8c9511b219c435e808100f601fc13781e110fe20643f98249113618ac33085d30b5a196a64ac07b00fe31ce33a9058849331cc64a82f90491345e03d807f2055324627c84bc90ff1b5c315887e99070914451813505e2222c45b88d9111e1af4061807b00fe008c03e82010c6e41ac40f876b02120784338826d053a0cdc1a1821f192a09241688c6d02c2059c641410980f601fc08448d980f601fc03e817902fe0d0c37e826c848b0bc44458245116e324465888dd19ca236446b4ce580f601f4660c55b02fd32c603d807d20d1236603d807d11b214fc27688210fda36fc0bc4c9199461abc4478317192223742a18fa711b33b1427388d89947020403f866907762382648c88f062e1af4357870d1946235c2a38c9111b6152c37f88d90cbe32be2718c049923090c6488d1699471c3435e8db10aa6236c37f8c918a7a0c5c32f8d1298df343c0b18c6e986f020403f83ba8f0b1abc18e878498530c74467424980f601f46b68c94848b09241224c1d8d7a1ae44684c059a7a1cea124c6fd0486345a122c2f11116090c040801300fe008c65183431e12091464880c30046080403f807d1b6a36ec1088c04848b004c78483430186008c100807f048a092460e8c371852085c7124c37841a082c61b4c1d8186008c100807f1bfe382c1088c1c849309141a386ff00260d0c011824303e6177c03f8637053e397a122c3390686090c040807b002601fc01182f9048a41746584245849209146604ca385e2222c8308ca31b42090c06180b720be0aa47088caf0d7a33944464caf810201fc1dd80c5018632bc825906d8cde4152825c891027223d2657c66b20de32bc48c4e11818a0304040807d0b0214ba6d7c6ab059136861218081002601fc0118da120963246648905d1b5d3686639884c992301ec03e8249048a3242658ccb1048e3842689c6af20d9328e38682430186030405b82a9066a0d42639c07f1b4231cc0b181671a2531ce6d0807b00fe31cc0b08ca2995f01ec8378897010e0a7c0f18caea0df0c4c357853b20db3e9c835504b8486412a835c6370dad41a62ab81c302f9418612190610dfa345a833c73b20cb206c6eb4d178102004c03f80231a2d36ce6d9873a9b4b020403f86691b49418e24e84b69b63020403e854d20c5339609c88c898db338c636816319c936be03d807f00fa322c6d782471b61418e2528530a0c301ec03e817ea0bf0204009807f004641761dd81f29ee30eec4964d6d9ee20b446718d6d02d232022fdc5fb0d593dc603d807d1b3e33ec0b48c8c976b01fc03e8301176a3dc26d0c07b00fe01f46478da102d233f282dc31d119141660f6826ea0af0314061808100fe41566e18658906f20dc3824da5877623e268bc3bb0cb607cc653c6a90591325603d807d18ef31dc64a48238d7a208a63bcc771a2e059c6534c95992a3692829c07b00fa368c64981691a01208e16a86d903bf077c411505182723dc417f504f810201fc334904e9f03157c18e8f809f8b159428c47fd8062018c7e287fca09f0eec467504d918213b446541358042030409a47fb8ff620f2825c0c3016e0aa2824c7171019362e3578d8a992b340c0b48c9498ef05840b18c76995b059c65650478522076c101504580960282821c5810176124a7fbcff7084541062cb8580a07f03d4249503d80f21184397503b843a390281cc0e704b6028281bc1a3060e055281ac6bf0e0940ce0789031833a034a817c57d0a5a12ec2cf850aa053067c069502788f60f42812c46d0921408e1448259203b075412050178cc23e1a807c62b0bae3b7436b500d8d1a402e38b881e9f473e8c28c50098cba19bc21850078a26107a09dc18d01fa04ea802c7ed10553be601f8ef89fdb01fc14980d29fd719bc32b4fe7852e08027f2c4b309e51cfe1f284b300c61cfc08c4fdd88ae124a7b2c0531ec93f5e07c81671fa3063409d8fd1024d3f4e026802c8b87170c36786ac81270a9c33b809304d93f2e13a81cb048a08aa7e3c4670be20f0a7e1c1a1020e04d2133c2671f6b039c0504fb386520ae41854fb1863a3b1476687069f57157404d81809f430a3419a4f999c260d4a7c6cecb0e053e1e2d785d29efb126c26f84b69eef17e43d187f08f87126c3e14f6d8b163d863f688408f87137c7cd84b70f8620f27acc5530dfd3d3e2a98d389e570bc4793c2b3058d3c7625e86a70bc91c6625287189e23129425e4f0f89f63a121d8c0e909250e9e1d3801907613c1e4068f058e2e1a4277bc70b0dfd3bce07480a09de3012c2268eed86c20ea2750c6a90bd53a4e38486fe9d1f1594743c5370b153a162a684a5097d3a0e3e087f30ba21a6425a451f8ade147a73fc4a5098539d60f682c89cdb07b4733c2b3059139862a786b70b7610ac2958e610ca9399633c87029cc319e42af87029cbb08dc1884e538abe14b2723c62b0dad39162dd86549c53152c69c4e218e1a) (ReplayFast.packedGroup 6 0x24b2084c24502121864312863711c6239c09ac6cb02271c2c37341098212078400188b7010201fc64a88e10cc219c432c865b0cf216b42e085d311c61fc436381fb0f4617e2084c1090007000c11488e7048a22dc35e906b02261abc4518ca310321f4c45180c3016e01ec03f82a9053e32fc1258e5a822704d446e8cb1111e14f42a38112826b14fc29b811391ae36c446d40718f921362001c0710ebe000c4288cb1109a09143868113027204d412486e8826b01f403d8c93010e13ec82985a10a2a2192089c2450e1a044c12486e9026a152c43a4249818a030c040807f0d421b2c6df413590ea04d406180c1010201f429783350b2e0922001c75f196201c400182451166227c3e788498aaa1c3426447cf810201ec03f807d11fa021c1dd87cf1092247a3e7c92d11fa030c060807b004a004c6d8890b075e0cd41be831d199d1d7e0018229048a1d7c3e78db1123e22cc03d807d10f6330444f487b91fa01ec03e8087109304e464947cf818a02dc040807b0ab219bc6d0845a8ebf000c11488b30626249c03882ab12161acc29f875f0f9e199442448578c7e1792424c08100fe19bc32d85ad0b823b8c363892e8f9f020403e8499093a32f448f475f818a02dc24943d38bce1aa4162424d83c6175a114c70b048a030c06080b7066a0aa41a64209863a3a420b8c35b1eb5045606280b70929044e0618023040101c60018245010201f446a88a100e2232c08988c91b62230446281150abe331c2994115a09e0c4c29f86b310561f1c03d807d09be126c0b881af096e05e4446816120a5044e03d807d02262234660811482e340142c5411582262234385807b00fa05fc46588c50ac2143406280c10af61bf408a808100fe1a8432d41159142030c05b801300461b9c37485030c860aa40f988cf03c60a7c70b41138272232c29b850d1142413c18980c5018201f42bd88c51f8215843ee8bb7105501c600188d50e16091409a80c501820204012807d19622234038850d0272231408984fb0aa61ba436583d30b0615bc64d8dd5099e3742089ccb1111a04e4450808100f60094009807f00fa23040898555117e021c1dd88cf075e325a089c70b1962223409c8209114101c63858245018a030c060808100fa23242a5852f0a620cd435186e920820d3a001c245026a020403e86af10a20c4c42b887b0006413c44688cb049a23042a380711192152c2978531118a157c24c86a30d4e1aec2718c7510261f4c3e78ecb1032135c38186d5076617c433c86190c1a2342038c8c10a8e413c42483130d5e01ec038807f00fa04e437b88130ebe1f5c68d8897117e021c20e8c8f190205cc0b88229022a044c44dcc231021225e2aa8514849b1c346d88553119204e4104c07b00fa324c04384c9117d000e09a824510a2215c43d80031b62082444b824d1e9e244a126c6af018601ec03f802300fa14f409c82ab062636f46498d6f049a1bdc3c782ff05a208046db489790a2215c09a824510f6000c10482ab06261abc03d807d0cbe1be444b853d02721bdc5da8c931ade1e3c12382ff1b820c64168834f203236da44bc0031b6221d2448c2a906a508266d888991b66225c7ac88ff0d7a0c4c357808100fe19bc448853b0fa6206436b862b11b1000e4288857048a21ec0018209018a030c040807f113623cc83688f691e72414040807f0776248c03d8025002610cc0438c289137214442b824510f6000c1048313010201ec03f807d11360eec28a890711e619a40438549192604e44818f810a5d226e4288857048a21ec00182090a8e1af418986af010201fc1dd85151136197c3e9881911ea391c47c48f58102091403d807d010e324c09c88f50a62331e35582c691eb021c2a383130d5e20ac3df808100fe0eec48c837d0881226e15586bd06261abc040807b00fe01f432c865b0cf21a9c2d6853111ea19ac0438c93102604e482d88939d961c1228ac08100fe0eec03d802500261452104c245010201ec012801300fe2264449820911220eec28ac66f1b6908261898545010201fc1dd889b06fa18ac78a81e10595000e4288857048a21ec66385550a9614d437e82ab0d7a0c4c3578003010201fc47f8893112e127432d85ad1dc5000e15583130d7a1abc061808100f601fc011807d0776196c2d685c10412000c47a866b010e1cec7718c930fde145448189190c560df42e848f59b4a23cc771849d11e9325e1be8c96998f14d437e82ab0d7a0c4c357808100fe2414663854f122612741dd865b124616b43348ee2998f091444c88f7010e2414040807b004a004c03f83bb124630a61d7837d198d21ee658887a90d71f1c25a485790a2215c614886a91ff020403f88fe9853339442648ff8cd223661dd889a90d723fc46c853f10d5236646c886b09da06bc63a87ed0b2123fe47f88930a7e13b46144db3818a030c040807f0df24152614c3130d5e020403f83bb113619a46d948ff8b0a0c4c357904f111a339482688c10a7e20ac3f6807b00fa23fc0d7817891ff14fc2c8485790ae30a42a1885106261abc1228dbb0cd21f4c40c8dc71d8a139c47f4dc7848a214461486af0a860c4c6dd86690dee1e3c1558db1063a0bfc09c88749b7f1a1432e4dbb810201fc1dd8585018a030403e89071b6224642bf81390aca371a614c54310a20c4c357808100fe)) (q (ReplayFast.packedGroup 6 0x2fe444386df0c4618b44784bf980be016431a8c5e979f016402f805b17f2316c26684e909c2317444388670b32164c37286a3097d0fb6092805900be016c5fc88f51aa6304c07c83d5019602e424884330aaa0fb462d84e110ce13142298bcf03a300dc06c81d087db186402c805f188e13743718d1f07d9354e02c805f00b62fe42cd85a718ba133462d4d518bca1a9c26148f580b2017c623805900be0f5447a8c5b05e214226a1c5a50dfe34fe06580b908ae1242092c1251a6334c45da8d338b4a167c37f4d3187aa032c05c866f092134b63718907819602e44834d1f8f5e221c40f86da97c71e9c3d8c7b508410fae3d883ea868b169c4674125824a0f5400f80111a3e15542a983a917c60d12692c6bb0db12f8e02f805917c62f941f28d5097c70f7c1eb8be29a3f04941ea80cb0172123c22788f5068b017c02c8be91ab60f6c6a941259a3e04941a283df1a4a084469f4c39842230e2692c05d1a61347e02f805d1a5a049402f8d3b04220d12667c2111cdd3306620821318cd0d161ea805f00b22f945f483d717c631441a24ca387aa23d21a2c0cb017234e424a4125824a017c02d8059068a328c6238bf51822312a651c05f00b6328c74b8d89197f13344374ca380b60f7c6c68c9789a221ba1a2c125068a325a64dcc9b1d560fa47574c9b87ca0f9c75c4c9987b60f841ef8eb2992f157c1a185ab1769323e06580c90172323c2484c51819602e46284c8f9e020aa2640c71b1f4931fe2aa83a898a311442484c298dc60f542834c238a72418a607cea3066e39ea483c4910ce6193247fc6d51f1a205a092c05900be04945f28d5d07aa032c05c8bb50b2a166c6ad83e51aa221bc27484e1110e219c7878907205a017c6828d1902f230a463c412587aa032c05c8c2307c20f7c0928d691ad6165424a4125981e21dc1ea8c2307b60f7c09280cb018e16546a988ff125f3a142c149078196031c05c801b02ae40b462c48ff80ba24bc47f412580ba016c0278d671a6633cc6aa85a70b3e169468f8c7508a2110c0928d0b120e14ac25c8c5098eb032c05c8490824b03f40c380dd0866110c2298d6318fe117c0b1812498a324bc1068d269853058c4254c2380b22fac1ea8c230b1e23d42848be89847016402d8bd7182216545f44c1d830e06ea608c4cf10dd303e2c28bb497bf16e42f347b18f6220825dbc64d0c9616e42f54827819202e432686750551185603a88268c2318543508610976b0f54467492f803e0044727412580e600c4045872b0e4e3d9c39781f9024907460b481d0925324a46d38167195124a60b481611931249e33c89258d6e1c0a491c42b0ca92446293857e921f156c261490b86b6107a483c0c700363b9c0ab49058a9a1bfa366c5dd0755074604581d102310936334824c85df1b341778112920719d437f48ff9a62083469248fd893612d247cc35718a123de105820d188123d643b886109ca21ba2c7c2f10b1d23ce02f805b00b231945ff84cf18b9163e2c788f300b6017c02e8e9d1d32363c71f84cf11ea1b2c366890f03f6230a47ac70b0dd123ce06580c70b01163e2c7840f119d163e26e80cb0192031c43b82f111e6214c38581130d461a9443785810b1e0c6419a8f3310821fb42c485350a6e150c4398df51095163e43b80c701723a4418e885b061a0d3c09b81af038e163c0a587e710e61f647e048f38d9a044a468c8d1075923c644088d110f9239e1088e5891c7303c1098c1091c3085410e8dd891bb154437f48db9a862f7c10a8d288773220443083b910dd2366108820d1c1d235e33a81ed1d420b1246ac05d00b60ac417248d180be01742dc8612919f032c05c8494882b105403648c9834204ba462c551030123061ab83d7078122fe021888c917b006400f802500563b0c26048b78f3e1eda1e6c47b079922ce6f682111bc50976148825d0551228e22688a186c210c244fc27b01b61cca0eec1dd0401225e19c830a86db0db4356488f8a4e3bd2446c0e300d1221640c87f30ba121ee35c86d490eb06747f647c38a7e1f0a432c6fd02f5215e215845a90a316e442b484d8f7e1fda41cc5e70bca01347764807901a1ef422047ff856e0b223e7c5370aca145a3afc541107210ea28ac677013609b21bcc38b073a00b2124c04b01490826040807f1b0d0426122800302120924385851511a21d7c46782090b5e198403d807f202e17440f0826f0cee0b1445f86a506f20df437488bd09fa2302104c0030212092428a875f119e1984104870b0fe6201412280c301820cd43d1c34d0edb0a74346475f992a000a28ac51511091b9e6168e3707b638e228ac003021207ec363808100f601fc338865b04da09bc32c85ad053a078433c85f90ffe1db410f42498006092464a86468493092460e81090006145436b88190fe6020403d807f077619c432d892904de16b433081e10ba5145608480c3004608040018245010201fc11483bb0a2a198446745158412020403d807f077619c4467826d04de0a740f0868d202e092e3f788068413020403f86790411092608480c300460804122892f11aa08a60fd8e40841319c432c41098c6e08a430c8109048a031406180c10c72189449788d111e21c2c7818911066a16044928567041108a6040807f04521b2c31b862f1ee108a631b82450c32044c001862f192a) (ReplayFast.packedGroup 6 0x3743a944158c361052092c61d0249238606c88f091672384459489f80e6227a114c6290451355606e81b6993711bc821440d84ea10322fec07b0bf918c633886309933326464d48578a9e215a6a9c0e91fb9352e14690329a87067c8204d3f81fa3f4263dc03718f5147e24f851e8a3714dc28d4d318cc6352a696c4630845207602b881c9923154c6484cc98aa23322651c54d19451b8e0d286e291e706944794bf9806e2fe268fc19b025d336e08388c899b3186c80b4cd78a7e3df20a0c0e902812046029881099a719b47224525834a14923bbc2910eed33260a5852e997f11f414a80d2995b19c433688ac9947052c4684c9d83a6080264bc61f03c619a47c3428b8516081a647c1d30409322633085d0990b1aa43094c7f8b7619b42f34c75a012195a62bc69120161b6a628c2b30619313607480a2988b14e42a38545141d30ee49d893709de2512422c845195a36aa316c553097d188e31686230c6a2eaa61cc6370c4a2d3a61ac6390c6e2d32617c61b0c5a18ac5a74c29969a18845a54c1184961a322fec05901c617f2446c04308262232603c411117d2fde0718c0697eb271c4e8837d139124460ea81f291ff152c468c4a50a59233e35b88fe910b0d7c740484b86220cd21e6c601079909862f0804d03e6193413086e11a661bfc227848c8ea706343a98eea8dc711d4488469b8cde171c21486548c6308dc13545998cf61c1441e87830fea0b4c34d85f8882b16bc80b867b1eed0ee60768414868b199c2e841258d7216bc44286d6803f199c76f401b819602e41ea84951a62007c00d812507aa016c1a283df07b6364c63f8c89077235e40b48c5910950ee61ea834507be016c1ed8d9318a216a21a2c05b00b20f545fe83d717ee31446518eef17ea2ffa027c55d0301007e02783d5068a0f5406580b9003e125213bc5590985007e09283b900360f841ed801f009e233c1ea805d0b0a16542cc80dd0c62392c10882768c63325c00d459980ba37746fb85990422379a26ac175013d0ee6027801b07aa0ee431885088773007c02788cf003601641dc88870dc621bc2ca84d118ae0f6463543b9803e013c26e801b07aa017c02e86d30c6a21bc1dc850709a213542a984c30daa1a8c35388170c2e3b2c732411b824e1d247a8811a803f013c467801f11a20f54371864d07aa0e7c63a48d1809e233c614801e8dbf14e424e84b4803f013c1ea801f0b0a142400f8585003618c664b858e803f013c467801b07aa007c00888770c621b7c27d88d1077118c643b83d5009e221c2838c11009e137400d83d500be0174437839f0772134426a887d0c2218c433c88fe984f19843454c11809e137400d83d500be017400f8011075213ec43783b9110e134426a86110cf2303e3818ecd0db123c601b88f097a717743264bb5986a31141058c2691eb19b41d548f38a4e055a413c5950b011e4e0c380e11ec91c460b480d9185d166606580b90dc6209c24a859f18c509de0c380f91ff60f9c3c98c0e809f2ed4027801b192e1c442c9859907b60f7c1ea805d04ee006c5da804f192e1c441ea8c511ddd21160b4816119391c461ea801b07be0f6c7588c5111ea34e213bce49191e30e2027c04f1822006a027c01b009e0edc437404f80b204946268845182e017461888cf00361c441688c53030e017402c8c3101f2032c063804f066e310413b80e10e6a3d943b384d111e63fa42c04711908a061c02c805d186203e41ea80c90172013c4088749190a3d8c06c80e117a6310463f8c5506ae00fc3888c3b04b60aa2642c05d00b230c413b828318820cdc6294c4d80360f5406580b9092a01642cd8c9718c9233e1ea80cb0172233c24a4bf5899621ba467c05900b6233c5fa801b182221bc62584d10b2a313263fc0cb017240b2467c01b07b60f7c1ea80cb019202e402e88cf1d2a38dc10682111c3639ac154826518bb34cc24a48cf87aa314406580b9092212542278d3887db110c24843e7832a1344093401b87aa006c1a2805b00be0f9c6c4801b07aa3a5c467859b197e3a621f3c3ed07ce006a623c4430afa241e74283a887cf0f5462883e687db006c1f6805f07aa241c1a28c9a920f241c00d4c138ce207ca483c3d518260bc44834c1387aa0f9e06580b90b52125200dc05f003637bc1f38de900be016c6ba805d1bbe0bac19b885305a237ca1f3c3ed0036017c02e82111bbd006e1f3818700b6017c0c58d9707aa2ed47778593003634fc0c0884a87cf0f5406580b9092a0fb409283e70eca311c60980dd0066017c1ea805d00b631fc6bf80f9106231747264c7f98260f5406580b9042231744258491019202e402f8fab08a60aa46244c5d8b3e350a623cc590036212a1f3c58507da03740db801b818e057c00d805f024a0fb4609892902ae152c0b48cc907aa311c6288cd307ca0f9c66b8d2d19b5311e02d805f190a3bbc37f8cd90b4a32fc66b4c1382c2057c02f83d5018e02e402d801b0022027c2aa845308ae304c0ab8c471b223bbc6a18ead197e3aaa623c0b90022027c22b844908a6155404e83d51dde350c29584c50d56219c164837b03da21f2609c05f07aa372c6a183e51b9d0fb61f6886e97f305a45fc471180ee07343884bf981b2022a5e7c7410ea923d600f80110aa631fa478c169187d0fb647a83ed179e016402f8c5f188e)))) (q (q (q (ReplayFast.packedGroup 6 0x30f2718c2bd0059317e237848e988730042688c5e9867310c718821d1865310e10982151885239e63588e71d1943464be84ed13053b3e35b8ece981f1adc60750cf8d2e12d2862c7ff00592dd65ba90c4a19b052429850cb8ffe0b2415a802c8417085c1058c2c9ce3313c73882111c8137be2ad8deea193157c6c650c783da09c2862cb770ade2df24d1c9a3135a15bc4d24c3d9c56236461e50c38da21ab2860caf90ade2bea850c6b7214142fe08786aca16f42dc7158215187942f62ae8bd0a17715442954de98a7637a285cc4ad0a5942de109821d185942d63318d129b1b363449250b38ede1d82716c32b1c5942c60a1830ea15f19c44ccc5571a710a9e04782a704d9138627089a089df13bc4cc50ad929a138c4a744e1931213844d550ab829614c2854c35f079d429e72b8e8b0422319a1bdc37d06f542967448e552147084463247d78fae204a7cfc6c11f3e1c0a850c6c10d862b3a79ec2f1069d1c26365870909fe3cf27d1c6c10ade127c7d1870286f70dec593448986fa0dec58f448189121204069509f89ce269a84ecac30a722b4284dc5c5005942660a5830ca12f15bc54450958a721274849c56f1c3942461c684c2a11f0134846c3ab211700ac0f94f9f9f3e1362844c49d1c3b206440b87d91d96387428c4da18d6e3682727ce4f0ba541967cd9065107901c60388816a02b4054307508783c2399a842c5651365420e3cc872684a3088c128508189c62692449c893100541fe39a87e30ae541f604b804e9edb3db4383507b8a7e3aaa80fc565203d268e2b28567134541e629f853716fd092e12586909bb307ec2fc48b988fe376216bc05505ae22e283bc3650755077614c81dca0eb157c640486590ca3142767cecf0db121962a8814b06760ce443286fea0e7033c2494b998cca188433d8b98a0e30a7c348506f853e1a325c9c567172541b631b9069853e315a69ec5650a7e1adc2768d3d0fb620f47e28f3b026e0c64628506790363ab2830cf510f4d0bb61768f388faf1f5c28c505f83e20b2282ec5671b69416e025817ea0b30dc436f505586f217922f4c39d0bd1414e0e986129fdf1f4c7f74f2586ee3c92827c55f0b113d6609b8f58a09b0a64100470f8e1e1e6c1c1504b8b7217a27e6c2871f9932be35d8caea087157c4924b539d322d4a3e2c7bd0f89125e24b86d8a08305ec0bf80e501410ea600b802b07512d4e5a985410a6e2d425a9cb530a762df281acb1b0a822cb27e2c49d1f892cde2768b36a06719946c54b99853e3e325bdc29f04a116663618598965314fc29c8ba090c311d42c0401b80362182275cb9909d62ca45bd4ddd9fa20c2a5cccddd166e2e62816c537170537765bb8b8909d22cb259bc4e309de2cda667c5371bb92e665a484e11731312e71e8ccf18952dee5bd84e5166537767e085611bb930163578c04a03302e40658492a02f225c0c04f4d85123d32804c30d061e01fc7e8500580fa01fc1874ffb89ce13c44bf4fdd930613a44d24fd1857e0b04016498f8a8214dc4c74f5382323d4c0db4fb18a8220d2760c5611bba3b027b7c0531edd3e9e2b384e71bce24920e0c1c106a13e5e2b789249f1b40347d24f818cf618843454f7d8c26183c23dc47b0795373e3398dce9eef159c27388ce8a3b04dc28e4f71893e37b27acc1af02f53c56043843c9bc715946f14f138a8214dc5b145c58d9e17143564f098ade15945cc4f039e062e8429e8a369e0714dc2a18a309dd71a9c3518eea9ddb2da429d8b9c9dd707fc30b4ee38ade2e52766c6af20cd3b1615c833106153ae675c8a170a8228da75cc5490a862db2759ceb30a82150c5094eb396d215245194eb18a9a129402684c29d5b15943ed883d0a36387679d81371c393aae53e853714fd286e75585370a7a286a755cb7d0a862862751c4970db521ae33487d28fef21ac3fb4ea18a8e14e429f8a2a9d3b0df47414e998a72151429f8b609d2b13b456c4e918ace1c0a73dc5451019379629f89e0909b16bc35c8f968bab17b42f383a31bc910fe21f884d0ba90db61b5836c9cdf138c2768b949cd70ae4194830c84ab3b6412a4e65810e20ac3df843e9cc339847328a0b0a82286a732c5430a922d4a730c5450a7e151c5084e5f8092027a72dca210a922d6272cc29d04d9393e76e86da99073a0c6414e4b895a054c2964e459752137c5cd4e258572170a70dc30b0346055a70bcf130ba5383e04c826c9c171b2c30b4dff9d8226ba6fac139140937ce0408def9d8612fa6f6c56f0a2d37a6360856f1f05379e7b085889bc7159c5c74ddf8ab20e842614ddd8fb237ea6ddc6611b75376624380d29b8b04dc0bf4db18aba20843f68dc49a8f1adc2768d471b6137563108db51b1b363441e4dcf872a21426e5c67b0c423d0a6e3c2e31b83068408381569b7b18ac3464dbb8c5634026dac6bf0cf61c0a6d9ccd90d1a082c2fc4b758aca159c5ba4b2989ce13c45944db1893a1f3a5cbc56f172d36ae2b28c809b4f06641a84da5854e09c26d0c71b0db1364e30b860f0c820f2a6c8c3950bd5363e1d181ef83de17aa6c6c81b1f49362633d90349b0f06640694d7f8fa620647d24d7986f6403a6bac8190da935be20783f90c2113ae27584ed09be2cea6b3c4e71331356e3618fb08eeb01343ba483381b220ca478c66f1cc108be073822e8ea7) (ReplayFast.packedGroup 6 0x6e43b0872f02560084681825d069d04ae67184d11279042e0d7870d02be058c0b4816d07aa221431c810b0a4a34241ef8d04821718e40b683d5110a23d418c816302d21c342a9858509ba13ec25c859503be341468583e103161194686802119c61344095402180b6069c5de812f05b20b7416d82df065e008400a8029021612042ec83aa83bf05a466d81df0e6b062c0c38cf283bf336c1ea888502be05a436681df19e6119467641df87aa11748b981a3110a05a40af80d903761d947b3873503be1f8c295880108860d8407b898d0eea05540438631129d1cd639a89ab0c7635ac2328d5e8e6b0edc673821d1a751b3666d83d5110a1b3439a87e319ce0f8410e8d45066e34ea3f1c1a303be14ac221846b06c245cc3ba87e299cf35ac2688d5e8fc71f8c2688d3b042e34823f1cd41042e349a39ac1a307aa33b41f08cf503be14ac221846b06c245cc3ba8ceb042e339a366c1a319b601441ea888506320364039812b19e633b41f08cf503be1434295857308d61f8c8b9873519d609d413d8ce90ca633da0efc1570dfe005401484510d9904ae02880d900e606ec4d587650ec23d9c3978127025618ec0fc80ff0d7a1b540ef82d28c7305b40d78f4102be058c0b4870d17b2149427d8d3307aa18e48b845258aa6149263bc335017a124247ac1af0e1a23d41a745258b56149425f48f59e82057c0b683d5035e1c342a9858522ea16ac27d84b918ee33fc6319173019e11ac29588f502ad33fe3868fde99fb2f846a483e11a9d31de0b1816901b2020c0d78d0b17b240bc63b8cfd1a0d2f4e5e98c6299fb01440c581bb0ec240f412ec279050609fc67f8cfb19fa03d412e8c62a2eb1c340d7855302da0f54237835122e71bfc22880f5092145ae1f8888487870d6c22f83c298db00c4031416d8e1a154c0b686fe830719943308a6882db060c31684f909ba45ac32f816b02da3b32557c6bd0d762aba60ec0bb019e12420c1c1af01b23d040b4816302be020c38685530b0a12e425485ab0a4a2f6401880630e461d9c60e81bb18da060c097516b82d2058c0af81af0e1a154c8b984fb1e6e16ac25f916b06c614947408d0519c63424267897ea2e7114459380870ce229b28b8cbd317d923d601480150cde23d28b7c2ab05fd45b60d28154a2d706a4099460981de18228b4ca030aca2802148c1db052208025c5cba7171613b45d5516788d2162289bc66d226d45962158cbc8ad319f42b48702a2c70a6410345758aea11ac2954e878ac23a1a832c4e720c91fee3fd8706a2c311d4218515f92a613b44a6515da15a25628adc573027a3d743f051598cf618843c251578cde3bda7c3c67b1f0e3dfc3f987a3863220143d1515596220c7456c43eb87d61b528a9c42f0a553dfe6c48f7f19b145461758f38a29f0c543e9514d8d5e0c542a48d7ea2970bac17d5149809a438a1d8c44907613cb679685188f8b151426f843b0f8a23f288ec4e3223a375a7b4c5131b6d01060cc807d01e63da2007c3590082003a882c03301f6058406e813d220a018a8a3c195099a43828a2c4651181450e22f835b078145061f880b4a27f03ec0c2813c9aab161c0c58d5491e7041c479473f80661cfa1a0c3410dfd44f61ab83d709660e0289dc41101de165462f513981d211ac224809f003210c289bc5bb0cad23462a688d0a26b18ac34851338b8236a23afc6630ebd44c62a087d2a25f03e425184d8a25b106432a512b8a821622894c1391f81225629b85431129040608080f9096d449e15582d2a24b03740da8f8900c5448e2239018921b21dc2b38565121944862b3886ea017402c36b511f8a8a23f288ec81922371f0447e48d58d9e235288cc3191af536ce2d78661107620f441f87f30fea1c5c6d951178c6e0a7c3328f8c9b5319c46d450ef8732214220ac6bf082942f62a890eea157026c85e4ea18aa242aa50dcea11435363e33b8d8e8bfb06ac2fe48578cde215a63dc0d918f534c62a08d30a173154485c51018cea4402788c54d1e21098620282609ec7014c7b1502f880640ba193c189064d44560c390e090d71ac443551138b123d8438351118a761cea792c5451e49443e15b82c6a21b07842eb471b8e361b6a885c5651e6536960478da4a213195c3bb8616993343ac1544c5b80f6020422d4c559932315462d8c669d6f3af475b83e118c9441e35186a50221038e07180a0a20b3d7438f51038386316281ad0350a7e15145904d3f89a234fa753c3a51d4d44062df81e70bcd3c260cc8ed097430af47684b939e122e4c5d050ff805a051c80450fd9c46319c1068e56a1f7159c41a50f983e23fea87bc2b10b853b0629b8ec0a1eb0e4425384c296db01f403f831096b32db45c4854116b12db629f854516d9438e04090e28aff15fc37190f383560c32878c14702fd43be0a4817ea1db1da430850b9829242e2875c289051e195a874c04700d5439e18c8ff8a1cb3c9c19cc33918a1438e1b0802ca1c303e40934e799c9231541088e78a1bf0dac21845118f12203c28882fea1bb0a5c10150db90c214c2680c6af1a0143661898f9498b70f6462d50d7828a14b27fdd0d3058d3f76335825691b30d7c869420b8416308446c8e0285cb3fec7ee410b85ca042c35650d5994e179a869c2b5056e00b2753c391219538c615d8e30987b012c753420b8416)) (q (ReplayFast.packedGroup 6 0x42dc73848b39166238c60c445581d2115462f46cd83c218c210cc8db04322fb41088d348433342c1098bda81db1b3410c8d0501da307a5f9c53f17e5307e36682191a0a307a60dc5cf165d086636682190436083c61540ed8426306a037c0ed00dd346641c83a69a23151c2a48b569a1f0fc42f248458936138c25b425d908a0972686c4f90c59042631b81089a17085410e8d289a13152c37f4d078ce2082267cc6771dcd24b635286a90c190426084892c98df31bc67c4c9f993e36740b38d0e821318641778cfb048a04d40844d05842a087410d8e0082e3117c0b84d03893e1462496cc37125932863398115072a316a494c167194108964948224990b1a946424cff8a9614c2062c0c50186020403f8dbe99fb058c0db492d8c5e24b267dc07f00fa39422eac6730ba933de35282c499eb19cc2f248ff8b7223fa679ccf313e614fc4f64cf38a86151c57e4cf1805212ac65e916d0a5528de510853f146d33be2a1853f143933b66768b090a8627c2676c53d0a6e27ca119cced04663772676c02d02a640220f7c675074a07ba073c2370c6209bc073809e99d70c5c2a187d299d319846de4ce784b63dd2671c477197133263308d8a994b3b7466c4c938a4e3c32094c0f902513236330900e98fb1e943e84c799ffe450a638c44901d211ac2484bf38a82262a5f7c1c30b552fae3948bf897cf16142494be588a632aa5f0c19321c12f7e330866316bd2f7627689b6900f199c4034bd9807e44f25ebc6c3063a0c5441b4bd38ce22ef62e08656976b08dc11f81f2975715648ab492f8d8e376247fc2910c2d23d633c868a916f005c7af4885856a0b1240ec67503da2f7a400c6750bcd1fa62ac839f0979092e12585d68fc710ac66447af88fa11d43ca4775834a43ca3a9c1fb224d1cd62ae85570aa22d82366cbb50d9a08441068e188d9b382410b8e328d9306340c28bf28c73159449246278d7615843f445d981f2061c7a945258a96155c0ab44d386b2108445b838281c7010c071443780923bca20ec64702da3a321f7c31d05560bf20efc6bd20d5076e1f781db03bd0fbe0b481de87d705a40b08c8c876f133c88a432f88da0f4218fc55909890b7e07985aa85bb1acc2a387d2844b089463c4203840631c216dce8105b30064034425d98fa34240b18d1c844b34640b18d04840733ec0b18d1083bf32940b08c9283b7059c6d1416d8c6e05b20dec16902ce36b20dcd00b0d2105b63178625175505661088cba827f00941d5413b8062022207ec0fd024d04ae3388d388217068c1838158804303640858021006e12c42c281bd0eca1d0408e40219e82020c881810b0e1a00840958031027604fc0c2818b0e6a336c685413f8e1a03647a0810b0106440c0d780210256154c018813b0b5613e427d8a0909ba16140dc87630e52022c044866b20d904ee09d81af0e1a1654101852519c60614892413b830e4492095c1af0256165410182dd17ca0fc449b412b8aa616ac5f584f909f612e444289ff17ca13445eb8cdb17b223fc81782d9140100860d780d91e82020c881810b0e1a0dc42a985850042336c29284dd09f612e42ca812b0e6a06e409d87650ec22f5c5f587a90fbe11942688a290ae61adc28686d90afa207c5f387af103a189c1f7413b825600c406c81b90ec61d843948089048624f41f0805719b60f5444280d900e60edc366872f027605b4673413b82da33d2095ccdb07aa22141b88ced1aba24f44a2863b09a60faa010c3d5110a06bc06c8f410106440c08580730e1a154c2c2812b030a06e43b287630ec23d74394802117ca00c404580890cd604ec2d588ff1aba137427d857d03be356209dc243086601440c285530b2a11bc10184bf1d0a33b486f813b01fa356449f82f3083a106c389872f0392089413982411a6d008606c810b0b0a154c7a0812b030a06e43b187b50106440c010813f0b2a080c16e413f91fe2fac2be846517ce0d6c2898422804304fc06c810b0b0a154c7a081af025606140dc87630e523d743b28f6707aa020c881870d00620f7c045808903b616ac47f84fb0afa0b6c16f8021034e097409780f702790b7e335818519e6077c67742db8cd60f841ef8185027603f43a98313027a200436489450a76362a0edc59508de06ac497413f80ae036408585850aa63d04095818503721d8c7ae876107aa020c8818073027e0b6c0ed85951d0a15f416e83df1a9a3584678845f02761d4c18d872e85bb2fa45eb84cf12790b6e16d80fd027a14342be825d0b2a0b745f483dd17d90b761ef83e11ad10b6e5eb83e119e904fe02b80d9021616142a98f41025606140dc87631eba1d841ea88850106440c039820311fe076c2be8cfd04ba288c09f83b7063e1cba12ec25d07c22fac16cc51317cd09766b585131ac9080e2a98595035212fc254812e83b7015c06c810b0b0a06140dc87630e521d847a081af00e61c342a985ab11fe13ec2be81db17d6358c018845f0112097439741db80ae03640c281b90ec201cc232872f04e60b645f08283050e09fc5ed8bef17ba076c301820285b303640c281b90ec61ca4018808904bb090c0b641df8a2610dc518813f06263b320b6c273035e05b45e9835082db06bc173834a82570f5444280832206036403981af0e1a16145ec8d0500a20f7c1f08d091a1a1654685818b08ca) (ReplayFast.packedGroup 6 0x10246eb8ecf102e19e43c08f3f0c210a164b9812103de1a8c142831d0ab6268c6d082d589ba12fa142c1ef063a048414282d51b410a16090828505ab137474242858242157c468813703de0a146eb88190fe61e247ca86f30c6e36f44da4285863a0aac35182d51bae3b3c6d088190cf2157c3c488d1026e0a1216ac55b09ba13a425e8399130504864cd86a30d4a07bc4d282d510c2138c6eb88171d960484799831d12e504862af812103de0c7416a86a30d4a21844b9412185aa1544351852d026e269435281ef024221844da897309c63b3c33c8dd710321e241558285850a0c0a16ac9a502421b3c35282d5170a2e74737856f1bae36842d9915485ab07bc2668dd71032266c3c482d5134a21dc35086a520be136437a85350a723a64489867319ea3b9c465838f0bce3ba47fd81e921e20cec6a244d98d4244741b88dac899b2694271899a85ab07bc4d281210c0a136430c8fa510321e2435286a3099a26b42a888610c0e18fc16a460796222b2c54b42d58d461a940f789a50242181426c89ad10c2154426686191f4a20643c482d51596254a16ac8171d9620643e08ae915fa3c9416a44d98a1a15e426c46058d9613ac271863f1709136630c8fa5102e1f2435286a30bf6181c36586b509b235bc28044cd8d4a1a8c2fd91330999136624f856f1b4213641688e548b672e1484a8b9c899b18647d288170f023b2c40c87c1134a04840f786b5099a0aac18e812310463204268856f136a1814365863f0cea14047528e9706761bfc2a8873516fa3c9459e44cd8c323e9440b8ecb10321f643e089a502421a8c57e8b1109c618fc5748f2510ca0b564788af2850b088c89b41218d6a048440c8e4682470b542668f32824307bc0af86af0d6a1e243e087af13361fa4155831d134a138c24d8dd710463684767880f102e048c090856f0b661e0416982851b461bd4422911d06fe045c39e876f0ea208ac09e83029b470fbc7ca822b1f7204f25bbc3471f55219624d8b0915e615bc29c86df0a2e0dc420c90aa8fd31ebc4cd87c10d4a1a8c3f488651b7e1a9435188611b462bca432c86116091fa684086a50fd22a2459b8b048fd342046eb86a50fd215bc5478b3716111fa624d86a5135a25cc29c8e1c8f5f266c3f4878903de1a8c4d284e30f5e21ac29a886516ee2bcc5658e9896ef26943f487af10d62194271878903de1a846d188ca9597436418e81371ca63682465c53916120fbc18e82231d9e19e47f548658a721a94351886113591ebe2718dd709361a9437a8313058e232c3d78b6115e6052c43247af8cde1ebc4d648cb8d4a15bc70e89728fd318cc33487e916ee15141be90811d051fa63e08dbf133507be3678acb0c6e3e9440c87f30f8207bc56c87e9149219a46de8ac3119636fe2718d9c9b7b1a94351890f05920dc488648cb8d9e2af40f78ad90c6e1fa45248fa5102e1f2476588191596057c35a8da31586126c27187d90f822b4484e856f20c621ac28c89251e7644bc1898fcc8fd31b3c0f78ad90c6e3e9440c87d90f822b2c3f48ac309c6367455e86cf158619c43d788cb20b22b42465c6710d9e2b2c561849b0f5e36f485547e98d461fa41b8890e8fd31b3c35187e903de2b6431b8fa5103e1c5c40c87f31196243a59bd133046e19e418583191d9d232e367839b07260e2455e86670bae0784465876d8ce22f4c13586790ed9232e4658877046a43123f4c6a30d9612d62ad8dbe83df18dc7d2881f0e2e1b3c36586a10d4612d46ec8675166e07bc3f48abd0cc61a2c33c855b10ee1b2c5e98795046a14246f947e98a121fa259bcdd90d9612d43678ab30c6e3e9440c87c115962b0c7928abd103a37b40f68b369bdb026c2ae86750bc209c40758faa9bb31b3c31b8fa5103e1c5c524866520e136fe28484be896b18dc7d288190f821b3c56586a10d46373c31f8abd096a2b0c1cc890e9b7b2b4484e84191bd912d624d84e30a8a12d41b8837d15b236b633685e49b4719bc3d7c6a322ca38340a287ae9b3b126c1be85450969218670288611d411ebe3d7858090c31dd44304d77802a41026b5c671046e196a6b2ceb11ccd358e2158c14971307ac1644a37946e151c2a18b889abb35740164d61812e35146aecec3071a243a594cb29205a2e226acc6fb0df2116c6a7c0e901391c0e5c987029a9b0a6c8184c2f8df60602614cc2f1851352634284770cb5351603d809721fd350e2128c938cde1e522cbc59719250a2623582889a8311bc6a144058922155424a86771a710a2620283ec84b30a2412c4d3b8b7617aa1fac35f07e915562488555092934de33882709a53062c81e4d2181ea3482649c4751925349e1fd8e809a430a3c7c94d1d81ba018a685c2810455341620980cf01760334154849503fa307212cc259055133161ac8420996b062413c872e904f11c44134c4f86ce35da1b2c3651fa517ee2ff85fa966f18fc33a8bb687eb0fd41e6408f811e0602278d0d1166e13c44cd487f92762504276894483b7076c43f4c2b843a085c7114c2181ba06d260fd15f12b12f6e2a890d6979b0d5c7e34bcb81f23d8a1d7c04d075d1ff606b87fc91c700341e04213841e387c720820d189d083e1098215041e3082109ce03043630b20d1c31103460c2a0acc15911c62f341098bca91c7085410e8cb482b333140ac8bd491b7))) (q (q (ReplayFast.packedGroup 6 0x3c726f8c55b0989322e35086a309fa37c22f3c5bf03a6179a637cc8b18dd4246515856f1449361e6fb8dcd02c2355a64fc07d1b0d322e64f816902c2322a257c54b0aa612ba840c4eb1d3d30d63178c349edf01d47b745238a4611d486f43838e921e741c1507b8d621acc5c6506d89f2154c26250639d86130a403c54506fa201a82cc3571ee7015c2338f72a0ab12cc6a24385896600fc1c250518d5a32be25684ab0059282e5058a17141a3114657504f8abe44aa7e3c6431f8d40f62dd8e9d9f32224a23bcd6b08ee36a2366c29d0d99310e2178fd0980702fc74e4bf1988631aa364c6c91806061c5f8503b8ce2172411a8656a05708dc8154fa98d5e3ea2818c153022312b40884cbf80fe32fa202c0f518c211c420240cf8176033c24a4d83a09e383202ac05300aa360a817c5490a8a27f2322cb230a922812311c6230c8a3a7a816c6a30d4240a629686fd0cad403e2a4898a9cb7396c2a38545142d40362e3842f0cb9402e18b8a50a013361405e80cd038e1c341a648c582f223140ae500781ea12527ffc2e5131132a606e80d719512dc67ff8b710cd62a7a7ffc6690cce29e27fdc47711413f7e2158c929fa71ac4330914e85ff1e243ec82ff0d3a122a7e6c9db0cce278a7e3c39517593f162768c22827f004c09f4fb98d7218a436b4fa188ee10c27cdc22317a53e6634187949a1f0fec6874f2d9e5a45ba7c9c67b1d2d18d657784ed15e50af635482bd20a90a0e330899284ff0a0c13f8e2682b718ac31a8aeb062a2812086c10d02b53e2624f856f09ad3dd618e8f9a9ebf0c747994737830a1cda737c6671cdd3d4e0c2910498a700d462948278356209a748c6c11d2133c62138cf09843061c61045758a9615d27a6c2112075242e22f890a9c6703d47194bef8e1a2fba79ac25b1e99097e12f8f3488ab164c22a4f3f8ab24242636c0d718d90ec623583b09e7b132c8a24f1582c244fa6dcc54d1b712eb63368bac82bb06840ae4be581d22f92130c1d504c132be3598cae906303e4418457f88ea15fa16bc05305ad364e2a18f14887f199c21f44e98d96364a193c0e1064d138627484e09e4b15046e94f0d8b0a41ea76ec5391f89171615d85c499fb0d7c1b484c299572cd42b38b3c81cb039465544d581ca135239bc0d919f903f60c680fc8277091c09d419380a6064c39b4e0180960d8422683aa87db11ac1f64bcd87b22f3214bc70b1c01081e14b82069db33eb42eb45918a821642387c567222516de2d785b70e1d383e18e8dca861319dc1848e0f1fa13ac62b3831d1f053a1e2b2911282cb3f040b28e869d4b1aec276853f092d04d632081349d3b02ec2c04e998cf2363274bc6630d1536ce33d8db31b693a363868f991c4101c603886d48faf14f409c87d69ce7403436b4e718cf63fe2737c5451d3935fe3578d7e9ccb0dc44284bef8aae2fba729c5af125d394618b86650e75391e155905096f719945bd42df85be1242719c4710929388e18b80870a923b6412b48f1853e23c270fc5510296410270cc6b10d662cba449c65b0caa0a5434244ef91261a2a274ce1909d213ba70cc97d09c625fa704c5a71ce5381614682a901763e8217cce2705f238d2700c2f1058a1a943744df38d56129c2548ee9059137b63378ee69bb3150c4e44d3b8cda34ea52ec31d14b936b62d686951a2a195a6d1cd630d4e45926bcc5bb1ac619cc69d88570092097c6a74d6f8e163cf26b3c60322c5357618b831514b9236602f88d8998b05540ad81a50a551ece2318cc48753009c01583a90baa0eb2056c4f30fa21ecc3d28765078202cc05681b69a8b11942c384cb078231f42794c6988d610c22b9c4610b0e15ca629c3e51aaa3e2468e473f81f61cfa614c461200d3046024817e82e301e40b84bdd8ce23bda5d0c2b121ee426a5cacdc903da07ba5c8c1ed16fb1bf47538d3a966f12b42558ee8919f185c30986790c32233a311c6231851248e3378922962319846bc4acb8056090414a869a935b17246b149138c563fe2035c027002a07ca022c04500d523c631786650cf6304464b48cb862a3012432c671046e09ba430c1f11ccd0d161be83448bd316e431f85e8908b1524331873a8fd307ac73347af8a8e280239acbdd133d1ad604084752051181e331866116c518165c88567173d16ce26689b91342137c4d5451f85722e82266c4cd09da359a26cc98b132213b44cb44b598ca31a43808c52864b17042dd864485c7336c17143238cee1242150c2b71ce90a1618b866b1cc9095618b866b010e152412a424d87260c7a0f7c6750bd5048635a86a10d4a1a8c0f78121050a218412684b5054226b216ac679226d0a8624f856f05aa375c6d08c0f1032207c40b84bd06320c9419186790fb21c5c3e486f10a760c3426b813700ae119c28f807908320d6c2108cd30caa1ee4337873916d20a8489a42d58ab60b5225ec49f212512d612686a30d4a0a1443081210ab607bc25f84dd096a2cdc54744b58ab61a8c25f84dd1bae205c765890f0d4a0b240268b6d10ee1a8424f856f1e66387418c853b18a20c2c0a381d51aba45246b58a72849b1a8c35282850242156c36584bf121e13741268b371511093626e8dd710321fcc1b8850907322e54319824c850b04840f786cb0d460a1458282ab063a12d42ad86b50d4612fc48784dd07e6) (ReplayFast.packedGroup 6 0x3b2c40c87d90aba1474885866f15d114762ae851c95d334e45334ae395ca2b9c737910b15c62ba4337870d1dcd2ac63ec86f50de62ab45508ab120a23a0c189849d0aba0dc428e8a3ea0372bac55a8b3f063a0c4c8858a69215e2d126facdf5167d1ebe3d7901b13f9391e70c8b33169a2adc5768b4314121ebc3308e46a0c71984680505b955a14e455848e79036206470c8fd10fa6239c5959111163541465568697155527fe4ff89fca037151c29e8b2a92f71a0434180d2868b3f4470c897d130a26244bd88e70689406602689d49feb0dc46464b1f8a7a152458f4fed8a7627ea501ca030a92150c5904a03940615044fd44a78986105c25484a703d607940164fd18cc619845914f878ab63a1425f84a902fd09960c38035224905fe132817e9ef3156c74284bf098a12a425383ab1ef2012c1324f2f85663cbc7334d618db620643f9855b05660b240f085d706e21424262404f856635cc164804f03aa3582666c6b1109a36ec592853b168109f6666803101ae09f27bcd05b0755189e29b86269ed730d474f4f2f99ca156c67c81eb03ca41dc0084f0982ae01ac73349ff9412138c4ff492f8cf224ba008c01120c532fe0088cbe993f004464f4ee980224142657c011195d0af600882bc9be700446f94e8d80223a32184c01106112e460088b90966f004459b4b9580222e5235ac0110d690ea600883a896fb00445be4ba180222e826b0c0111ac13b1e0088f6a86cb00441b24d21802234826a6c0111a9908ce00882329b9300446e44ddd80223772020c01100813b0e00890fe9d4f00448714e7f802243e2716c0111c5937be0088dee9c6300448694e1f80223a9a240c0110901387600890ca9c27004471848b9802222e26f5c0111fa1175600885d486f300441bc4875802221d26bac0111fe935460088fec9a9700446a54c89802237aa62bc0111c2530ce008901a97a3004477440d38022034a241c011090500b6008802c93ab0044761498f80223b1a403cb271c3231640418806921b040c6d443458d2e0d12473c5390a8a2c7a46ac5470a8a27ea3fbc5470a7e280a1a2c73b1b161fbc34a86bd068a2aaa34bc62b0dea0df444386950d2e1fdc64448958cee3bda443ce6f1ae9147604d90ab02fe106428e48818b8244223d7c5390f5d21f62ae915690ef088c32b48738cee026c137486f8a7236ea433c1e1052d09260528249009234ea431c0a50092399a42dc47d0b01214e337842b1ac619642e0869e821738343f186a70215213e0088d65094a052c4ea91651c3d0f4e2a883d28217153c2158d63021614ba2c7c011195e454c01643d39cce0acc0a587e318223974820433f8d5a040e008810285ab088c16a42a98cde3cba132cf090301006e17882ca80230044178801b10dd08a630d8f868037006c11488770022159c2c74229802213fc00880cb8e161ba4064c6a5058d031e0f6867507a502e633082dc80bf19cc76a405d8e1a3de202dc64d01d90046008801a80b3157c5f74011909e21dc008853510de221c27386bb10ce15344398561092d00763318c568023032c433884f10ee004430c801d213a103c42d401d819602e400888d50c32219c1b883930812221c43e88630cce214c35e86d71032233c3f9910c8023032c05c805f00ba016c02c8011003a236c10981f304ca0cfc17082c7190a08a444340b9909e032c433839911ae21dc06480c70172017402c82a911b6186431f909d038e0d2c18c885b09ba221c6e5888090b73c44443886f10e622542738626882f435c16440cb90ce032c5e8884f082e102442d48c385921aac487485b89ba0bac42d8e7f10ee2434443898f1186125a42dc2eb10ee239c486888710de21cc46186d710b6127c29b82b31c39239e2528276882f219c20b88cf85921aac25f457b862e3ea220bc867082e213c26184a5098a1374065857b0c7e243488e88868af7129435386a310ee017c02e8647110e21bc4398561119d105e0f0886706e20e648a8857a81972f44433884f00ba0164175841701da078461980cb06e215ee443887d11863232065c0cb018e017402c84c3094a15ec48688e69867354480c4bd18c3201644278867082e017443b80cb018e16048908c32882f105c5e88c62882f032c05c805f00b2105c1c9849297a3032c06480b90806354c89182a917a2124a42dc85b1ab6214a89ac3150fad16660fd86250b310c6e19d86fe83f30aac0fc831b05a5219e42788772242221c4338ea510dd08a6440822910a543de87b82c891ab235432351278aae4342427c84f10a60bac79c884f10a52ed614f81b8909f1c345da888710de18dc35e856f10e6152c37f865f037219c414f884e976b017c02e8011110e18dc6ea8d8d1902220433c8319063a184442d863f056635cc5da82c8a23b375444051138ce203aa882c4ff1e6d43de355862ca1e7153473f50f18a1a04f286bc6ab0985434633886fea18b026c33b8270a16f02a403150998566426284eccc7121d426e36586e8a12b2ed46b9509392461a9c70645b78b6a16da621c217186127560a589d51cba310c75049d58d5632bc11f831091871aec35e88c2925b0c4c18a89d483bb1aa435286ab0c2607744964a3d809a1d2a4e2c313062a27124ebca3d062e275a6a8c673073e15646a84395872a33d278ec643073213f437286f90df6)) (q (ReplayFast.packedGroup 6 0x38b46ee450f8ce208dc89982a70d021a0c71690b101a50bf67d288190ef602e428e850f030629a46bf85350b622814322853d0a862cfc17e8b448b630acc1648f2703c20a7c5bd82570446020c80b451d81720acc7d288ef0dea1474597850f14d20c5c502884f167e12f459c451d8dea3e9455a80b90a3a29a418b8a050b9a157c2d845cd8566205c7658f33063242648448b3e8b630f4c59f8d3d168a1c348818e671bda10da28ec0b91f4a143e28e8b4b046e143c899451d902e3b2c88c8d888a23116411b850f8cf2439c6b94489863207e222cc2b30fd239740a3890c85ff0c5418e910b0aca04e417f883a885b06747a381c686ff1fdc2a18b2c868b0c4c4354303885e195216bc31d1d961e1c799855f05ae45ba05cc0b913110b5e09b88d082b705847ca40b9986a257416b896902b602e418e89850cc20c0c26e8e850cc20d14181437b827214f4639434585561af47d28c811afe206440b87891d961e048b781230a1e2cd2181c6bd0daa1c6c6c588190abe14d43c4916f026e143c4688a01163e150c3378d3916790b5e61a895d0172156c4b4815b05ae13746f88f791f0e116469c8ffe85af1af44c2855b0cc21b546c588190f120c7438d8f950abe143c09b817b11a2070c655415b82b625744b489c5062a281431591590f0a281c33c82d685bf154c09542d797a619c43ca82a98c9a0a4487641f98e1a3e720adc0b90ab6257435e86f3130a25a418981f909ba056a0fcc31d055633942ad86bd0c56383c36d8f430e36206440b86790cfe157c3f987891d961e046de82d703f20aa42528e8511a236e4487813706c238041b883030302175c2e88ed900ee072c115840b0b6238c43b9802f0e26208c169820d01f219345f642a994ca0aa45a041f9a21615bc0fc8a67168e0aa65e985c105223e3a0fcc55b0256298a0adc8cf1be204060f08ff481733864080815b01722ccc5a68ab715da1984361831d05521e3c7ca83ef026e088c0fc8a090a8e2f5c33c867b169e17046d1865d17a60dec5938419050a29b20fccb330cc21b0c18e82a90f1e154427081f88553210c37b87051b12151433c8b4f1fbe2c9a0fcc31d0d863e541f78137044607e42a28da3164d07e63308f831056157c3e3852d16761a9c6ce8d63164d02e661a81f902b6040470c80b909ba1adc4b482a9165e2ab418e866105be1e3c42186f70e0a3624817867916623f7c58d42df93fa3e541f7813704460b7c8178da316350b7e1f782231f2a04dc18e8f8317ae20342af86790cf61ef459885c10cba368c5e9842d0cae106458d8a610df21bf46c982df16590aa608081f902b602e42718b390cc227fc2a38d7e8173386415486db10321e241a280b9155a27f41f786611c1e453c1118b31205e17046b18b1a81731b6c40c80b9063a3d0c33c86db103219847078d0105ba281c7ef88d4868b1e245978ab5140a3e541f782dd026e088c6d18fd0817302e44ec42a995d62b944f486610a8e34020fccc3509c225a4080815b03f225f436d88190f12198468086b7110e14fc154831d1f2a0fbc09b82230a0e01646d1903485532acc17e8aaa83f32cbc55a837f063a383c3328f431696340433c85450b82248c591415b868a056c57683151411056e1a2815b068a07e40808969062a0c4c4fe8a0518760c7436186db110e3d0c38d881713f619e42af8ecb0a9e0aa21a2c989186a04044b4834509ba257418e805909d50d1618985510db620643c4837f091223ac5568a6105560c747078f430e360d1459844898db6206418986f50de63a0c1b88489063a1c6c2af8f430cf21b6c35b8887102e3b2c189855105530aa48498b211eea2c72154c70d1a720aa43388a5e8913414451f809b10ad0dfe36d88190f1215444778ab514d20aac18e8e0f1e861c6c5a583458cf2157c5e9903b2172088c2c78303012a371217ec70d0551040608082fd156e2bb4504831d062a391a17ecc3505fa04043d78e19068a0dfc4ae8985063a1ebc33088130f0e45bc4c0813918750dfe57583758cc235fa1a2c7af068a1af41ba8d8b0db60c7440c878922de19846fa437599922baa17ec10102b6040417e8969062a30ea17ec10103f21af44b4831d138a0c5438d89fd140a45a4443870d1dae27ea0fccaa1062a2762080cc351c3204040fc8b33169a2adc5768b430d861984155831d093a14e44098f830e2a3b2c3c385650b5a1c1417e8b490cf2088c0e186570cde201a0fcc10103f213742758bef0abe25748008c80868b2ad482d906283f338640fc86bd0daa0d141ba831d0d7a1b5440c87891c3245bc1bf8b2b1ab6143c6dd437f85561af436a88190f120bf41118e190f0a356c33c88e706fe45645a085c11fd50dfe36a88190f821b7c29c85110b9a35fa1bacae510de2b9a1a2c8190fb21f045978b3f0a72127436f8d0111ce0dc428e818283f3386455a905b1b7507de0e18cb11d1a2fba080c989020240044ae4101820241d426e8bef09d5016602c8c8082033e9440b8ecb20361e0440c87c10dea1bcc55886bd15c60c4c15582d710460b4c0fa864d068a2cac53288ed1d0604046ad875303f207dc7fc837106fe0dd42448195168219e42348f5b0aba19dc855861101aa34e42398494868b0c4c7d288171d960d14530910b215e2cb21a2cfa510320c4c37a86f31d0612741b88345102e) (ReplayFast.packedGroup 6 0x139c49e4b3b83da0e645744b39873e3c4259ad09d19ca0e445724b319e8a0a446b94b2f859628f484e4b2d83c6293a595c67521a9296e2a38a5a940b28145074ae98ffe2ba40f786a917112aae3558aaa80ab1b4c02a445999f6116258ec6c11f110ea635f8b1c8277035c09d402380460ea2313c4e70c4d17562de85d4958f2b1c3c8cce50f2128066728a00921b339448648cf8ab6233a593c6431915213e2a78cf08b7b16f44274b258d5e41ea591c5370b11048e3608122964314fc6d8417180ae05c2142c54905092c7e0c8915a906300cc4184b1d8c5e36ca1d4c017075115ce0c585729637038465a40e78ce2039a3e3c7c7137d003e03c800e95db30dc6f94aeb992a2e42574cc95172908ce802823295cf40146ee4ae59cfe0b2a571cae3062a402a571c9ed0626272256dd10f0261270618a89c0958f339470f4ac392da138c4b74abd9d6a3aec1ed8c6a952f1aac54b4ab99e263bb255bc5b31d3d2ad65358c9095673394558c8c313fe0b22556c5370a8628b254bcf3f15552a0654b853f15012aae6ef8e30954341e45c24a6b873627546864a6994660c5c54b4a6794ce27d418b8a5894cf0c4c18a89d094cb427c4da495d83d22762487c393094d1e46461890f03e22572047c4f90ab6233c836870d0386440c46a86ff011e1e42531c82314c3098c7da4a5f87321302475c4f91d091f5e24f856f0fad17a60f885e891cf23ac2a488e694b7151449c45b1988a16c42a4853d16a1282e505853f0a8e28d2505cb870a86287a502c53714211ef65028d110f7916c637a8c450b62282a51fcabf0a92278a504c31506f527a635d86bd159924a61cd84c48d0f378c343469782a21a5c29786ab0ee91a5e0a885308407080c1f589291b3d19164f486968c0b18142b28b9685a30b443228b68940f28e418b8a9c8d2f1a5c50e4a059a22287a4e9ca0513a60c5452d4a05862e0c4c4fb4a0395b613b456342c1858240c2500d09d058e27fe1cd83891c6127f64fe8abd0a8a2b0a4fec5410a7e2ae24fdce31058d22ee45d8ac30a8627724f4c5470a8a284a4ecc2b50591263e829898e938b271455c854913b927162a3854513b5016667780591709267e33990d4930f28e42a48b6e930b14ec2a08b9e9303034410049698cf218e24aec1e913a924362ad90f5119e12fc2548bd091df152429e8aba91db268c75b48eb945a14ec50948e78a7a2d8a46acc3d220522ee2a38de4829f32bc0a78cbc90df130400885db8aa6142225cc5db097121ae7868eab0a722a3a427c38f19e9208e02481808553150c15448078cca198c53b47f7a1762fea3d7c7af16d615145c347e98cea431a31dc63b0da630e22f2c1090c320de46e485e4897312e435643098612269a3e3c99f09c626a23dec54514291ebe29f854116ad1db64da84ed13391d4e33391308e6b32bc29946cd805600640f944978ace125a34bc54916a91a1e7718b9c8c8b15145c24631805609022e8c6290e6917361588fb68b6314ec50c4577894a1ab2288d11b10750cce5ba892486630cc419980d28a1f336c628447b86be11ea171c2b905c60c32285c6b70a6e159424b44f18766047c26d448985720ca46e38e6a86ff159c75243278cd6388a187c54b0b5615dc241430989c6267217ec5470a7228b2088c14902210aa62b386af05510b462a0853f16a90afe6578ba0855337ec3e986871f4d04062b384e7181d016667785471465015661a80b905fa1adc02c805503f2399c080831e83f319bc76a850883070c646d6412b98ce43f46158ec91d15015605c80590cde3b5417e812b00aa07e40c18d7f0d6e399c0f0884d1dbe0c242d682bf0cf219541548656857f445c4a441f98fee0dfc4fe4055817201643378ed51f4a205c765812b03060bf42ae8ee70c9a16c435b82f30a1613c474f8c6306760d1c7458ea91ae631446fe82911f86015472b8d9b13060b442b488bb064d0166095818305fa02e40fc8d7f00b2173450140598256060c0fc8d7f0a6a02e47d282fd00b20afc18784a51aca399c84684c2861f2c7c7f68a00857f23548178b1a80b3060c67d82b310321fcc15f80590cf213743268507059236f442781e12206333402485c1202907e60fc848c8613281c18b8a6a83f302e409581f9126e0c5c4a441f985660b2421b910280b31adc02c831903f10afe35b8e731ff20a74244412b85fa3e9440f87170172143c0958987046e024c33891331a0e19e434086831b8633a47168429053a0c2c184830e825702e411b82fd0cc204ac7d2881f0e2e17448998d070eda144433c86fb19d23fe46c6829d0632157c815830b061e397c02482bf058202ec2c781568ba302e417e8fa50a1e261a288c2370cc244cc3b6867919d23fe414e831920560c3c1a8804909a9143e40f871710321fcc33d8cd90d9a33a2095c0b905fa3e9440c850f0d5e19843e9812b0a21173681a85b185ca3582288c1150a2104ae29a812a8a1f143c2d882e48a1f02e417e86f30a1e35842d8c50f01720bf47d286f310321fcc3868dbd1e5d143e7d288171d960bf405c85cd09d602e417e85b11a0e143a2d8c5d1053a16c22e8c6f303731adc0dc45b18de608dc318851503c221342d845cd8de61adc2e681f983f20a740dc45cd99620c64196832b1b12016426e84810a1e16c6598869716490bf661a82fc8a3b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aa063c01b09c2141c05c864d0c9619b469d834b0596399c063834305921a9412c8b5701ca1fa2063c01b0c9a192c1a580b91a7619b42708507018e3bc40ce827105921a9412cc8810c0620ba0cec0b90036193469d8ef106c20b2c325834b0cda0c9430c84e10a0e27648a5829d1d92318c22582c90d4a185c34084310a42097400e40c78172006c326864b09c2141c6698603105e006c326840519a500764a2801d1271006e00d80b9817206740638f2722a23cac598850709c20d0c12c866d0671096661a90a6833b031c05c82b322a23cac12c819d0ed20a645d6847b19a50a66270850703c230d42fd8dfd1ad205a466f804904be0cbc60a8d6b014909664c480550c6e07b414c419d81720acc06391511e56067428384e104b22cc462a8be5009a40ac6b085bb0cda0dac1a9835118a21c3467786d1217d0dae33681c70c221a041a983510e1a033c6778581058223b21a9cc5517ca0cb418d844f1e4612342928eef0a96097475b893d0ade24fa12cc337061603d412c41c59a92195a063c0b9018e177c0ce81c506730ce40cc85a8838b031c0ce82f10c960d2c17581ed0c32071414c434b8ed2180466942999312252449b897d155e199418b85471f51071605c819d038e0bc4270850705d62cc406385df0bc233340e241c79f16143a0e2ccf505e2192c15981c7038a0d44386848d1af215e44d190a31d11071618d830707760714290844518d1071e73c8c490d922ff45f48c41182e302407c803f01c205847aa419d9e4e02e2063c0b91e56193205cc19d069602e40f481ed0b7619b42d08241052a071c32a8849107102e60ce8335018e13841a5834305d6141c61a80b918ce3a2c1088e57191e0a4464e85c10532071c32e88490ed20e9c62a40c7833a0d2c1a980c703d216ec336868306d61682341c0f1193117fe14a82408697067419a834b05d60b0c2ff81e903da16ec3368bad0b42090405e829507da19522d0cbad0cda16ec2d045ff89c2141c0f08c35017237f46b485fb02d2337c024825f0bfe0cbc32d8c150ce20292197c6a10b82205419745ff8ed2380462a45fb92862514499893b0d7a2c421a5c19d06a6031c0f485bb0cda2eb42aa834b1b0a16861dd84431a31155633685bb21d60b9a1a9c353033a0cd42708f6a86a7067419a8506867b195c32c808102050cd617880c8833b0d4c0ce864d0c960c940f481ed0bbe0cd416183470dfe0cf412080bd01a2155219ec1f103d230dc1dd91370d0217fc2fd8ee9088a437a19ac353033a141c32685df03da07a4192864b067a138419a865706d7402412043358c06312a0e2c3bb226e0dac2fd419d86a60cf4178870b069a06740e28f370dd21a8c35286a10d9631ac19a8efb19720a4c2ef8656838b1c2c1a9833d05e20d340e285df19910716385833d05e20d3432485030b4207145ee874a867b0d0c078902306921a0c32686490d962b6c19e86e88d0707b4341433d86920cf407885030dba16842e686ff17ba20243368c610c92170470587690cb91a0e630913686a7310c1a985070c9a192c270832512ba07b42ef915119ee0b0c341870d1b16090405e80d10929362e0f88c37226e180c2ff8ee90af2268c85246838dfe0d446c291370d021a0c19a80bb0aa933de1a984e10a0e0d2c7a28c4a86a70bc4385835298873334178870b18863cdc37486a30d4a1a841a781ed1df5310e178870b0a06310c8a8834e988719c46994c2585e233dc08948f79d923f9c1a8482f905e23dc61282111c2920be7178c431c0d16a62d4882e99eb33d46184d8985e21bb26b0d08b0759344618a87d698ef20247a2834c865f0cbc62a45ab8e1a16ac3058c1d08de31dc1a845d587461752686c8cb19fb0c5c4a34c499892084467ace4907b639320e3c0bd019a071a678c315128d33be24681150b792b6e79c8ada999b19340f682e70c16034402f90068e97454416386a905663d143a58003003231ac6a684e89993140c2d0834098330134165424585d633ec122498f8d4e1a8c4c7460b81ea182a1e7c5530bbe34e21e5c4c319fa1a8c35383cf07963df40688c9c804330640108bd4808b01148748416997b0e441d285e119552e6e5cd856f17492cfe1c68b3e996b26e427289aa99570bac70e8e670489324602290e905921aac2604c8b98aa12342288e7c9123034405f8f1b112131ce2a38539146131ae0688f8496d703cc24940c98192044a065c2f101950d3e1a98e05069d26164c28b650a6e2daa61dc5410a7615245154c39939215245374c2b9856152429d89cc9857271c29e8a70943b2bd42a489f485fb0bf45bf853d1439303e29e853b14212f5e15c884f1c2523be47789db0a76277a5cbca430a7e2922568c9e10a7a2b425cace9515892e4618e8d88970f054c1884b858cc63a5c2c8912b0d22459c13d818b1ead138e271888696d322fc6164b5783da19dc1648b570d523f825abc1ed192a0b2470e86a91b1d16c637885b095432a8483c853917392d2e87a8417074a38725a4cb9d0a7a28ca5a3c54514e52d1645f882504e1235e2a08aee858b07b464a88d7058a0e2c1ce8e309683079470e4aeb95d632540f68ae91cea43d41d28e308bab19cc1648bb7071e38c22dec5bd17a21752150d06d14d6079487b41ef992a07b41508e750d520ad41bc81ee967f2aac1634b3d9282) (ReplayFast.packedGroup 6 0x476806869f0b1d046e2148c1481db436c29640e58286031a067c6fb069205f2064c6650cc6198453a40c7865a3142052c317062624d2048c2cb03d627ea02ec4290775016e4968d5d13f1011651d8ba51632282457040259cea07b4354880080470c5c0438fdc804303e408d401d96fa2d2a00dc0c70036007401082f10046157401285030386017471091511e4e3f540bd402599ca2cfc84e402380360084178802300ba155c0e182cb14c6440a011c01b00420074281855b05e22cd45ee8b2e8043007400d80210a12070c658855700ba141c84e81811832266459f8266804300740fc801b003a141c284910300421e445758c3c8043006c00e85070ab614240e191030e1a091417589990042012c45b826711ee016c134908e8043156c46184a7086d0076065801b008a00742ae802103ee008c1c78ca115c9008e00d8045003a008404881f704ba008c02683ad004a00a41b180a51742188a052c0450046013400d801d004202441d6836106be0d8c0fb825d0192067406780651d6e42ec4d1409199ca2cfa010c01d008a006c01081c31f562352010c023048a0bac00d801d0aba0324022825d014a02441b985bd03d20d1c0bd81490af2268c0108ebc812309740268c351ac202440ce40a58aba3eac1a38f008123319c6b48033009a15740af84b1071a12fc08e8def0d461a9c254874103a63df409887652152366c6108c8b068e37f2011c0c9003a267c00d88cf09c2011406480232296039200ec01b008a007405285e30121029600d8045003a0324595914b091a070c2ab8bef08de30f460e80a4803b00741d3813f116e233c80c84be81930324022864d0bc20b2a064c045048a19342f085d50036193402285dd012326642464045808a2eb4022801b0122070c2ab870d03ee2fbc175846f00be240c60e849101d202960be8bef0aae070c2c1814b0b5502468a8801b1be212342ae80450ce61bfc0528091131225f44c1837f12fd029600d848d0aba32840678ae5014a192a048c01b1be213ac246855d008a19cc37f80c918c60cec1a38bb703d230bc04884951dfa03442388201189212d2022c01b1be2011438684eb0c9a1be437d80c918aa06741758c3521010326246876908da116c0488494814b1bec37c84290d36116c048897a808b01146f6801a808b006c2468bef08de12440749102803b156c2ae83a68037006c06482f1003a32442ed8044804f299c6bf401d81920bc4175801d004e03b40f4819c805f0c5c6bf40278036032400e82f101da07a40e9864d186a009c45b8559005e114476a8c6304ba429a017c01d01da07a401388b701920bc40fc402781920bc400e80ed03d21934015801b004e1314017855304b9009e00d80c901da43cc178801d03d2193461a81d503a607640f282eb004e04c400b84b10a1216142a98d390796130c2d380a5088e3052052cc1d014a182c3b8821902b222cc01b80d9037a0b942ec8225180103b6064801d0056005c655402f9d02315200ec0c905e20bac00e829b03390086632821d042a3a247648e54803b006c064802f04b20914178829b003a01344ea80210c5a12fc12e86fb0ab208b46454021803a00bc026829b182609c200ec01b019200bc12287ff1b5e0074010802d0c5a0e842464021803a006c0178daf071a0a6200ec01b01920bac017825905e20a6c61a824509ba142425d827105922a5c10680190096077410280ed053a0d0c010801d0406307441441dd8d521a940ee8f7d130232ca106c24505922a5c73382eb0ffe36bc1788ea711b233140ee820501da0a741a1826700420074101cc6f041a080a14dc01b019200bc12283a507220e7c4ea8cab0bc609c414cc62d091909c606482f10036142425d8d3884b30bc465e864c822b078c193402f805e36bc01780c905e2006c12c8416805f032412282f1003609c400a8019005e130418f84c5095e1232017c11501920bc400d824504e207c41758015026207ac024802f003243cc16184b10a12154c1e584c30d4e263c14c8849053507360e6840c85cb36546ab8d870bb237da14dcc35053601545368b4d11e22d3a14dc70d0b0a307463485a70b2a055c1a88abd05360a4c12082f305ca08945f68bd518022fc47eb8c0c844b0f6c6548d991abe08942ec8df885cb36547578dcd1b0e34fa14dc65d0536212a14cc0c900360bc4284824504e207ac424860a84e3275443742598bb6130208ac0c9048a0bc400d864d03e20f3c4ea8509098103c6735832919b60b82064c2cb00364544064804d01e2000c1728a3c81e3006c064804d0ce23d3c08a848c8193006c06482990a120962064c0c922a2006c19285e10c9a192413880f109762f72192c01b22a20d4c00183390c9a0c943258aed0cda07c41a589fb06de10a47a7848c869f0a446b391368673006c8a8835301e219243368ef70aa60ce2078c70b18ee1704138863d1e4e13ec366889109d20d3c216834d01e231821a9c01b0ce207b47a7864d06732eac24642998aa60a62001ccfb00050cbe4d5856f13650b9e14682e684bb09747ff42e5872227ea08ac38d022a27ea14cccc7098509c6385909a84bb0b9465a4259998e13020cec055131104ae09585f30bea3a6a095ce390be2390a00dc01b018f03bc03640b992220cf200dc0b92296276400d850709c2031c63f80e5986a)) (q (ReplayFast.packedGroup 6 0x1952280c67b0a010dae37a836b154514764f08315154d045614f81148a1f296c807893a8a1330e42a28547138d141e0f690948a03187c72944bb98762812060c01501810af633682bc882f14dc60743b183da2ba208dc5c702350e765938f1c8737198c7d842298d823ac20a7c66104510306060814e809f339402743638976163a1a8c18d1edd0af6068903c85771b04387426f85760af20dcc29f064d06b6273912a81cf08dc073839d002a006487981250d52386c72e41259ad611dc21840458a0218cc022410d8eea1602022c501008a19847d2881f0e2e23d2022c10d008a04940d681b884d73c1440f41b98ce234dc68b80950372040c1d88654837300a470e4125824a06b614e866103710496022903b021a19c400d914b1a6e09ac5fb81250ffe141c2a683030736105a092c2910da616cc092410d808a3e9440f8717021a19e47fc8319035a0a7467441ad8ce234e438685a306a1043602286711c5242bc28380450ce2142469c90af1cce0432098cfa510321f6435b8af921823afc1b1410d84de01fc8a582a51c52006c16482cb056e04341a183370b26120c09881ac8a1342bc3388e291a6e141e16486a922721952281c671046e36a40d1897b0389140631b914b04d2264c280801b0a0e2acc281450784d2140402285030eda3e9441087ed103e1c5c33189b50a0e1a1c89545078ce21a4474b912b053a19e42af8d37207642e404a83028a07399c7d288171d9609a43318503229a278c5198f75144d140e13489748a03011428090af04d22afc7d288190f1201145098e6715ea0c543c2915907de19e47cd8b6e8a03011485782690cc6399c4ba914d128504fe09f8fa8897f15141be90cf110d01168a58637003612fc0018ab1008913ee36983531f4a20843f6894f09d3159c89544bf89d212fc35b8bb489d313a44a6894b0d6e42b444344e984d22552271c37d0bad138611f84368987292c8ac8a58897f09a406444bb80fa020429744b9863a3202022c6d31cce011225ac67922590ba60ff82e885c33ecc73590471b820b82258c1a911a112a62a08f0688130c748854325903e1c5c40c87bb06490f1e332866314810e8631f904a873b039c025886486f710ac491847111250d162048500864b10ec74b82d788320b5a0f7c1ef00350b5e33c8cd284d30ad457482b5192a09a2169c2d318fd08e611c851c85a718fc00d42b59a76452c001826980360e740dec38b1c390496282882e808b049413481bd059225e435486ab00b62c945b88e5b0dee1e3c850804512ce0c741f78f951f0620dc11181370abe19e481441bd84d2049416482b50d56006c55a8b7100b606f40fac6b1137906f675c881312f2011416b8966824b09a40de812501920b4c3198fa5103e1c5c06481f520e245720facfa5102e1e0440c87890192006c35b8325138a07d42d843259d9a2b8c6418271062a0c4c5fa412581920b4c09287bd138a21348ac81e30649049635b834515c604941e34345980a3ea430e87c685a7299c32283091d990a668ac8a40837b0b24134801b0d560ad455a89ff0d6e105c26086fb0a6a13740de8299078e299c25486d9068a206214cc5351f5230143198a64837b197c48281bd14ca1adc0de86d912ea1a1c40c8da11ab61f6414c915484d30b2415b82b500360de469d412593a60494426915906fa2cb20fac5c10dea09a4155831d0f0a0fbc7ca8d5b05a619e411181370abe07d48168ed307f6183a022c3a1008a28ec51889e71452285c358831d1bd1011602286b106f62b3c3eb8ad686f70dec4d94045808a2b845d28b9b0d260c7409c8f2c895f3bd430844a999fa24d2120d13719a6090406888a0879719943318a4e842b08547174201817641ca0bfc55b05920f2c035842d02fe012410040718d7601c21a9c35312b111ee21280d288a30a7c129444f8cca0d22225c9cf139a189c4e5443785660c440d18f08885b3044820440d8aa205246bb438999ca129c1cd8389168200b2202c5410a7e29ba1aec35d1ee50f3e0509045079d0f6e0248a60879f0124461408f811e006a1e5cac7166a24343c882c309710a0e68082831f510f1e4eb831313810e960fd8b0c87430e84518853b142d0e862a4853d16cd0e4631f881c86bf0d7c4b9438d960a0c5451243458d7a232c1a28930840b0814647888486df39145c6436b958a3f4c4ee436395f62c0c2718af086bf139c4b7416582ca25ba14ccfcd05322aa21a9c95309ce253a1a5cd0d126102e603580b886930a7c739433d8cca198c53c433b955a2d220eec1dd00590ce632b86590b8e10c2196c505156d077665781dc83ef040c0fb802c86070cf403f8103060600b209fc695027d0c964e1854714a10bfe28b8ebf05cb12745bc429b819239843e9429995a644a456642838d721af450142718c56221c4b5426984d227b42a48aee84d3151c44389ea84cf151457e425d844604dc6d14259928a150c4dc42458abe19e4849422d991a2992112c6650cc22a7a10cc6650cc22552106c2d7102d0806100817e840719ec4df4201814202ec768414b82961544255842f0a6107e62e381f79596046a0eec42f06dd07661b383c71125074e6398b830a7a28820dec6690cce271c5278a4114e60bfc538419d8cde30542ff865482fb26fc7bf89bc82b3198c14141438a862d8209fc6b11c2d) (ReplayFast.packedGroup 6 0x1c6a0b2c71909f214f208dca490f9e291a080c23f15cd007e319801e81831704337810b013210ac4278f991ac608d401680c11171031627c824c803f3e9440c87f302ca1bcc225827102ca046c18a801f0de6212400d810104a219bc7d288171d9620643ec80c50412068c1a9834b093e25ba1a9c66f0412068c18a8970818b09c40b2811b062a007c3798849003604041288fa5102e3b2c40f87f9018a068c1a986390cf625da1a9caa50a022c32138c1650de63e9440c87f30896059408d8315003e1bcc424801b0202094437a866f1f4a207c3fc88190fb209c410481a316120d4c33c879508323dc41c643539f4a207c38b868a84e3212406281a30a3a140458941a38566024a08dc1650de63e9440c87f3089609c400f81650de6212400d810104a219bc7d288171d96207c3fc88190fb2068c1a9820902350d4e35b86390aca0d2c33c8707093e1e5489984190a360bd44f7411b9f4a205c76589df023627c47ba8a2283470d4c31c86791b5219ec0d1435393be14045174271803e05943798849003604041288fa5103e1fe44f088990a0228d42e0811b13e60c748488c8084a33e9440c87f30a9e3844085884f013238c412885ad086d09466b18271046a32ba04cc099072e215a080c01f1092059437a866f1f4a205c76588190fb2000c0808251062e0c541a984b50b8225441a5849f129d12d600f8fa502ca1bd408088490006094418b831506a6205c765881f0ff20dd431c867b12ad0dd6523850115250d4e4248a8f14ae0acc25e8a8884a31bcc00f866f1f4a205c76588190fb21fcc12883530b820dd41a58699093e174c0f189ca86eb3e9440f871720e227321a9c6f3102e3b2c40c87d90fe6206c00f837506a6112e2d686a9086f3eb42e943538c7219e434d866f0da60d2c22584991556430a128c6f51f4a273c18989f305660d4a080c0030036007c42481650dea3e9441087ed0da610ac2a7853d086e0c5c18a84b509f6248c33c810114a61a5c12844fb9092307c28344b5803e153c2158fa5103e1fe45248a570a021a5c54c85c104a110de424853d08563e9441087ed10321fcc21b84b5124619e40809117139512d642486d310fe141a21bc9cf086e445c33c8c92889718e433c834b0caa127420c8ae305663ab221bc9cf192e28d21bac9cd192e28ba08dc237023619bc0498da91bd619e404c8e591f190d2e31c84b50f9d09463378508812708dc6c08477012638b20b2c01f0cde3e9440f87f910321dec1a5801b06ea14d42a58a1b0726316c225850104a233b418e8165190217043024251943614d425386f10b9613ec21b81e3053e0942225cad10a86112a2a5c6f1003e3e9440f87170ff210ac29e88bb0a02282c47a8c928a7b10ac2528db922ca143e0d28064821708dc6bd8853021514261bd8923090e25ea283c6a71b0513ee27d85370a7a273a27dca8f0a862732225c53713bd0dae7e28edd02c23a3a1afca8f14aa3dd4543434b9092007a138c9231c1a19e486441659f4a20643c4878507de04fe33c82231fd5007e319801e80ab0494188842f02a600b200fc34b008a078409f86f30dea172c00f80550d621adc7d28edf1032205c41087f30fb23b2c3f685d703060dc4225827121e60dac8a7835f02c909c635885cb00aa007c09f8fa510320d2c02281e10de61adc76f88171d96060c37a8939229e2bbc31a827088971bd43798a11229e2bca09fc5cb008a0d2c0f0801f00aa198409f84171cc21adc7d28edf102e32347658371030643cc0a1836a869718cc2e5801f0696141c49c429b8536293c18b89ea869701140f085cb0192015400f813f1322150c49c429b86260c544e3401f8c660a6c02a834b008a07843338fa510321fcc2eb837110421fb440b8ecb0fb21adc00f8183089615248a68d7f21e60d7c4b9816582ca25c2225cfa510421fb459e90f3128244ac285856714450d2e333804503c23e9440c87f30bae0df440b8ecb0d6e007c14d8183127645344b641838ce20acc6c0823703050a6e33380551f4a207c38b829b187635fc1a582b30a12112c18b84fa889741c4225450986a60c5c4a94353945612f4512434b8cce30ec6bf8fa5103e1c5c35b86d320e20d4c1a5429b808a07843338fa510321fcc2eb837100aa0df48798fa510321abc284829a834728d44f28a2f081227da02ac63300aa01140f0866103461adc76f8fa50b5a206438686af0ce21bfc7148535024a0dac8a7896a86d73e9440b8ecb13b6283c4f5831d1e6615bc50641a3808a068c00d81e101923e9440c87f30bae0dc483641a380aa068c1b58507862e252a1b5c04503c203247d288190fe6175c35b8bb517e9068e02281e10192143c09f40558c6601140f0866706d61af436b88190fe6175c1b8801b07aa015402281e10cce0dac35e86d710321fcc2eb8507027e0df400f85ad0a1219c4714854b024b0acc11b8e5d024a068c01481568a9724ec18a896c8a1324ec18b894c8a0f0dc435e801b07aa1c3429a86ff0ce201545da850886d7006c333804503c2152c09f858105be07ac338866703c21adc7d2801f1032205c3f98ecb0bae0df41b582370306141a2c0c01b07aa078435b8c8d06e20df402a8a43062e27722a5c04503c2271447784f91e2214ee35b8ff480ab41b402a45318832088c32d452d959a419456c45258cf2))) (q (q (ReplayFast.packedGroup 6 0x2a6a119c149095a45920ffc1ff04ce2bca0ffc53f11ad079e5f9899a833b294429f8a5680b3079c0ce8059003e28dc29a91571cc1077e36186f5063a1c1441d878907de09747ca419d9cc219cc29a819d1dee28da0cece611436122429a81e7117607fc18e8cf303be286c70889250abe392c0ce801917a209a20cec19d0a6a286c73081e7117607fc18e8cf30ce6077c492855f1c961bfc7088dc90bd607bc5e884271ab1067650d8e6103ce22ec0ff831d19e60c64361838f074608cc227819c847f392c6bc85bb1ac608fc1d1836283ff079c45d86c31cc2286c0ef8f33048a1c120efc1e71176077c41e41e783ce282c37885a9146e18dc35c86d7103e1c5c7c041e78b5228dc31b8e6114361bc40f380592296078435b8c8d1dbe0dc42d6825e83cf1b3c2d48a370c6e398450d85350ce632846e785b90b560a7414f819d1b1e2f5c77484bb03ce07fc880834509d62d1441745ab9cc2286c3788f8d0cf210ac3ca45a985de16a402c85ab0c82006a2d5ce610a6a16ac44a819c8b5723c450545a98a6a39843398ef68a9b1574619852a894f156c25341c58ce2360411b86a903890eb629b8e868223153400d8389075a0adc08841158d6204521d3c4430afa123478783a68b47037477f45a18ace379c74844bf8086050477743bd8a4e4582194c07707790b8e2898b1e844b08947f742b99b6a2dca078cfb3047e0ae417184bf01e10b8e367832905d60b8a170c32905d60b822c9cfe31b4d03c617580f08b1f44dc6698ef511fd160e332906e80bb16ec6c7823700ba37ac049444f8c6e113a0efc81b03bd0ba635586a305d1160652e8a4c8a970c744bc412f80ae01e422f8732802b0054097453d8e161b9229dc4ff003514be0d78d6e829b0534063451d959214fc56e437b8cde0dea23fc665062e11fc09fc13f1db5145672e86a91ad5135e1dd82bd203911fe18b842c880b16ec6e7867308fe224a1c1c49b0d7e14fc2b384df1d2210147cf883b107a21043e087cd0fda335c26b858b007e20441df83828a231acc73d450f87321e42284cca70a0f19cc6c8434b9032205c3ec8ecb06951406300902689f71d1c3d284d108ca238c1f344cd88e21a120eece3908ca38fa0ecc1d903b9132627e8f36897f411c86e830a897719d42df81e70bd512d62738ea2896319b44cc44978d7e3db2244c679089716ec491441d8cca189433d841c885b199420ed04920dd105e2b383978b123d846da435f8cf6404218dc6b10ea50b8617086cf091106761af8a7f0a8e273a08ec11d0059025e1cb809710ad005e0fc842b002e025c0ce88570d4e0c6c3f28e0c875b336c25883ac87ff1ac433083fe880b144474843ff8d8a19ec2b38fee879f10145a38a7e875b15341d643c99c1a248c6b191651806069465f41439876050a1d6c4a501d902960528cf112610dd62158857033a005c6a7435f8a7e37620a1c4bb082e050a12fc85704be358a1a9c66f085611fc44986a722ca143c706434392f63faa195c10312450c6e83e83ac845b052c0fc4131896a1a9c22540b98cde157462d90ab08520242027c633003e02e4857804f008a02e40f581e503c2007c0988ce50ab614ec00841318da616cc33080b90ce21b4c02780450a0a1b6c40b8ecb10321f040f581e503c2007c7278699030608b418d8130845b326c0bf41318da61b6c40b8ecb10321f642e58b530af22dd41998ebd190219e432387950832145c098831d158105fe2a890b906c502e60278045003e172c05c817f00061b342ab81c31046039400d81010656120a0bfc5570386208c386910301420f6c1e440b98b96007c027804503c202e426e84cd1be21adc1b8822c8173013c2e580c9008a078400f80030036393c36d85ad103220843f987ed0bae0dc405c8a011be236f416190f302fe2cc41af855b0b961b4c022857900362804161817f085a03240f0884d06a60d1c44b834302ea001432783ff0c8e26143028d7f083a093c670435f808a007c879800312960d4c0d7859112a50d4e2ad85cb0d9a208c0c0891102020f3c18c80bf122619e463a40b9809e1b6c40c87c101720c6e25f899106fe263205cc5cb009e01140f080c91c9e1a548348a6f06a629ec2a08496809f1b4c00f804f03fa006c08d85b303fa006c05c811b8aba339448740b98cee157400d85050172104c37f8fab01d60d1c28a8291189502e633b855d1d3e2ddc37f404f9092172c00f855d00363e9440c87d90cde13241af8a0107260594559831b068e093413b804f20fa137424c86a70172244433c865b08320dd46c68ff90236407c18e8a5686bf13341af83758cd241a21afcfa510421fb440f87f90006007c00d835f01ca0dd42e084bd890e12f21bac50106ea2a6433084fa86eb007c29f8d3d06ea141c225450194861404541435f9f4a205c76585090a3a0d7c524837f14890d7e18e8d5b04a20d7c80f90968a3b295c1bf8a528a1329fc5218a511ab60c742b2825114f913ee843884c87ff185c1ff860e87933d240e041d98792076219fc9d5067d12f64bd847a896b10ac750447b8cde3fac32a823d08f5112e2ae842b12461f8c34b885a828b19bc2158923028a25ec44941458aba10ac0a2852e886f0a9c716438d90421fb440f871710321eec6988b8486a729fc4438a72820304047614271994a21ea128cf43048a) (ReplayFast.packedGroup 6 0x36dc07d8161030a0be4616803301ba0bec3b287630e423d74031813d048e1b9a17dc1af1c720be461680dd1a5600cc6db818502c213742358419006206dc2c2848f07aa100c0318f531c6e1c743908ec10f4a1d1c14680fd19ba35f40d481dc85f336dc2358031082244ec2478e3f0b3e089c65b804302f6027a149cd2b02c203ec71e82931df230b416ac0471c6d0a360188ec708d634ac3aa8ee105aa38ac6ba828d05f10b560c28154851f0a3c0aa8e2a808f0d840238407188d0a4e69580dd1aaa1cfc71f8e37228215f471c850d07be3d4a0cbc1851a5603ec6be8197185a0374418873f0eaa38dc09e82478a1a15f20cbcd7d1a5603ec7a08e371df21cf43a383b7189e38e20aac0e10369022e2358585010234ac018803705aa376c2d38199193e09cc04580a9032e065471a8d7d052635346a581071c4e38ac12382fb0112057c0aa83311f750bee7138e3d0e561c9c3d4876f1e7a38dc1b0857d08863a1489b8fcb075e380a045ce3d00e611ac04082fb01b638ac6908d4b01150bee265846500ae1ccc83f87a90a1a3cf42be8e3685ab01cc23280571a5600c40c580d902d23bfc0db82730eca3b1c7b381a11afa134487042279a5600dc039846500ae161407d819102ce0b4471e85a71bb6036439b88331dfe1d8c12182731eba04f4770850d05e6089c63486311c4d0b4669580fb08ca132c58f850d0afa38dc165cf3d20c23be215fc40119850ad631b89a0806b00d468e426b8c6e3902133cf41185909860a08d32848b389c09d8e2a84670fc4812422d9e8238da10bcc6d01ae15c2105c27301a5049e6168c6d11b6084c7d78cb6801b1e943a383c1001a049a0ffcc7d09e907de1ef84cf18f231b2045c08b1c85077e3808e42833b066c79c813281e71044036c03100d903567a98db681171c0471a404da1d238da018c0d501ea03a407980ef1c5632dc6ed8c2d00e600c4028808b1c86067410b80631c060f540ef81e71e9a312c0fb8e390dce01342f082610e52193471383a704ea38ec22f8fc883ef022c72180f51c5603bc61680e9196e06747a6803101aa018c1ea850083cf0f941f483df1c6e39041fa8e3883bf062c05c8e3f1c7a0f941ef81e71c6d06760798ddb033a077a0f3d1411c71077e391876701e6376c0748cb701aa02da09ac7fd048e194c71340b98316062471f88271c69022e0458e3d026a03d4715827b01de30b402880e9196e01cc0798ddb01aa11a40c5872f0ec202de69581690369022e05c8e3701ea38ac13d80ef185a01440748cb7006201cc0798ddb01aa0f9468e871d011638fc234818b0e5d022e06a80ef01d232dc0798ddb017238dc616803107ca34743918767011636dc0b181850369022e38f87290e3a02e471b80f51c5609ec0778c2d00a203a465b803100e603cc6ed80d5016e2c6c3978e35030e35f4083808b086a38ec29388f302ba057c09d808d860e389a045c08d0116091c0af90371c4d02de05d80bd016e119c2318e391c76223c29384811e3d02e607a8e2b04f603bc616805101d232dc018807301e6376c06a916b1c72119c05c8e3d07be347438e872f033b06140c38db719b635f205cd16b1c72119c07a8e2b04f603bc616805101d232dc03980f31bb60354201819d1f921ca4105804d809a3d342f080b90d9a090c63d8d2a833b03cc6ed818b026b38fc2ca8c0281730eac2198bf91a55025e2f3904c80d710ac33786f5063a077c33c90930cb2157c1118f331f7a0fba00bc01701720a7c03586370da61bc4135836280b310ac26b4017812e01640ce80b9048604c40358535222e384433c8233002e0caa04bc19d091201ac88b80b880d7025c09a8b59003601ac175851d063a079c6e78599137d079e09a806b05d6147429a819d1c222d6404b82f30172090c02c866f085608cc00b81030a4a077a035c535033a04d47088b590036025c17980b9048601640f389bf1b9e0b2c035801703ed079e29a8e1116b202e4121805911e20d141168ae4826b025c29a8ef7074619b4178801b026a1ebc05c86ef05a20bb42d78c9713fa1fc415586c70e2a2fcc0f3854509362d7204bc19d00b2025c43e8f2b03fd025e02c8b590262099a00bc097002d067605c82430a6a06748a582451dee2ca402782b5154109163378b52833b2d4c3378535033a3bdc31b8b28833b07845a980b900b21bc437a819d154209145948fa50d6e20643bd834904bf0b545bd42458e160dca0cec535019e3bdc59440cfa2a2013a05cc059071e0f3c0ce8b57048a033c5948aa105d60bec0f086b7191a0dc405c40cf80b209141c7819d013619dc29a842b0466215c70884bb08e223741b28d631126033c11a804d057d09161c7819d00b214d412281458856384425d84710136215c119867711ba0d946b18235019e013412f83870035033e33b842b1d3a026c8628da5019e30cc0a243658d521a842e4865106ca21ca25dc09b10ae08cc2158677124640ec32c86a70d521a8411891650a9a0d9469b4245871e06745ab83cf1652013c550419d879e0e3c02c886b048a04c40ce9151172e013c540844b0cf2077a0fbc1f703aa26b2256c2f1026a006a1e7c38f074721f402c438f879e14d45ee8b5922a2013c0f782d086c73e945ac4345971a14fc5d44267960214fc58a425f995e4334016425d8c6e3202122ca850a7e)) (q (ReplayFast.packedGroup 6 0x99c0148e3d008e0f7c054d16b1c71011e06e8d2b006638fc0d5803108de35447138d1d0e3e1ca40238cb702d2022409d824305ce38aa023c71f1ea21c743b78d2b006606ac018846f1aa2389c03d8c3d17ca3224121815f1c86342c0058116805338fc014801a8083036406e8b69196d00a620183d5002a38ec0148e3908be015c03c8d2b006238dc2378411081e30b472080dd11f23f6c084812b0e3a02e4397827301a606940d48db71afa05841324029806211e42ca83f90929005600a80eb008e32dc0208ddb1a5605a40148e37007e005417c84330c1230b43738216814730b4045c3d5117d011e22480411bb6005417c83f918e1010600a8031008232dc23584490489010601480150c1201041ea87690dcd010600a80291a5601046db81670c1230b471b803f042e10cc195404180e600a471b80151a56011c6be80f90b2e38fc0ca804104e6022c71c81dd07ce13443a78f650f5a035c06d8cdd185a38ac1ec83b91c81022e075801480db0f9c268874f0f5a3372023c1071a3d00a600a836508d6100c1a44015802a32dc0368043011600a471b844d07ee0e8a014c0a302be022c1b38473005236dc0238e3f032234ac07d8015196e38f477c873d0ea204f428684490861028e00a8cb700da010c01880a28117005465b806d008600c404580a38892027a045c0471c7e38f471c8d2b005236dc07d8015196e057c16583631c6d01b60238e3f005236dc00a8cb71c7a10640188c2d0116037c715846b089204d41ed8e3907be01b40af8be705a101b62658d2b17ca011471b84b303fe3cf2023c015196e112423a8d2b005236dc07d8015196e38f4018806d1c6e011c05180a101c6057c00c8c2d1df21cfc218873d015214341da40479a5601b471b803f08ea00a46db80fb00ea005465b8e3d0062090c0238019008601242188c2d1c06143402883e51ea6376c35a82730462389c0e5822b0ee61c84389806306ae04d471c404780da38dc69580291b6e03ec00a8cb71c7a00c404f815f1df21cf40238ddb02ee02b2023cd2b1c7a00a46db80fb1df21d0402381a9032d02b6338815f0a4611d46db8081006205ec86886b5033e16741188e271cee38d464480ed067101b600a8363196d00a600a8cb7083200c422480291c7e01b429080ad02be2fdc6268c2d0116037c06e8e2b2226376a056c06d0a5200c400a8cb7005238fc2248e3d015a2f6c0cc8bf717ca376c6168c531c6d02b603685211d0a00c400a8cb7005238fc224846b1c7a10646958ec7015a2fdc6268be51cbe30b40458e37008a037c2598a211c5619c4749903e815b01b40188015196e00a471f84491c7a020420c81752172376c0c580ad031e30b406e808a831f09cc02180e3005a090c11881c92076389c11590b3051d02b62c38d2b06aa0d841b38e371c7212cc1eb84cb015901b60188015196e00a471f844908d638f4695913911463bd421881751c6e38e41aa8ddb09660f5c6a240298892149c0d283bd005200642e38ed1014219c46d48eef1f21005671e8d2b010600dc00a8ddb01b205a40ef8e3f00da36dc293857d1c6e12cc0c78d7d0bb21614371418f91e63164371406d802a376c0ef8e3f1a5605a471e80fb030a065c0d480470e823be41498e370ec615f47ae90f0808f1d9414640159c7a02046958015185a035c0238e3907be31b40368db702ce1cfc0c782471c6d01b600a8419041e01b471f4047883200541078e3f185a011c6db806d8b361b8a023c3671a56059c1a2838e802b0054010c3fd00d9005616a8e391c7a011c00a8d7d07ae008200ac0310336005403440479c7238f469583d5008e104c71b8e41096600846be82131c7e132c79e87ab0faa18dc27a42138b363c2c3768df10569008671c83571a5612cc0d78037177603e42678213044e23040598020844f12cc01b87a70f561e747a887d507023be42798541087205bc7984213a28e3c6479e41df8832083c69580371c7a00c406c818b02d2161c61f81b70866011c3b28e370f523cf471c83fd03bd083e61680d70115077e2398490826b112463883fb07fa390461680df1c560f6c10740eb87f21da2045c08b1c750356695819b034203546ed408b9c7a30b4018846b0116124c6958033086611242228443088e32dc71b83e5042e05a46ed80eb068238ac71a813503bd022e71e8d2b185a022c2428443063e38dc1f284b312f9022e616803104d60a241f688db04260fc41ed8e39196e022c1138db684d7161471e8d2b006638dc1f284b300c61c7439187a50faa3cf427b8e3906ce349c13543a79a5600cc235846d1c7638e41ef84cb18f2018a1d1c361120e3bd21c7c0811a5600dc636821708663bd41de850d031e36da1b2c3f30ed10d8e018844d01020d8404890448693110c17c8e091bb50d161ea8768831f34ac0b380fb0e3a1c7c3a88729031e04f2195cd2b1b6e059c61680d7006238dc39f8e3d08d609162d38492831f34ac0b380310322063c71f8e3508ea21d46a5824485f734ac07c8169006e335488a42f988d600c417c8c2d0822124217cc2f91c7234ac018806101ba0bec38e87230ece0cac0af8169196e44e45f28c4d0a4e1b9c71f84fb1afa06845fd8fc31d8e08dc762432b88d600c424985850b2a06dc0c58e3e85f70374695803308d600c403183d509210be671c81af1a56) (ReplayFast.packedGroup 6 0x34ac00783d507fa104471c90551c79003e0268d7d1a56003c07b80fb119236da007c04d1afa014c71587591c0602c405580291c6e001c0c580151c7634ac01880611c4e09fc14081cb1c6a390c007812d1c661d9c03e807b0b0a0fac0db4061809a35f40298e2b04e600a471b8007002a38ec695807f00c2390c1438e35034e202c71c8069059638f46038cb7077210d47208bf9190e2f32034cd2b02be05a46738cb680c3005471d800708c234ac6908e33034216146db816105c5014e018827904ea09ec71a8e271c8601fc096404d805238dc6958007222a00dc61682fb196e22fc69580f9002a38ec23083d507fa01b471c40378e9a1c8c7b38765015634ac0148e37007e001c0c5803100c2018c37383d508da3fa424a4029800e062c6958029009a35f402991151ece1d9401b80ab036900de003804d1afa014c69580f9006e0f5400a8e3b08c2062c03c8f650f260374715806f1859014e26880a8809b00dc1ea8029002a38ec0038461031601e47a08c2d00a203740268db700fa06840298e41014638f48b580691c7214341ad8dc102ba02342d1812f0b0a15843d483c50bde192c3708ded0919023603e803104e6034c2388e43050e0a040468e348147037402880151c76001c230818b00f200c42c383a70416168a034d16b1c723d040268db7035e01a400a8e3b006e3d0461680dd00a20f54014800708c2062c03c85a31f9216143da890b08661232034c107034201f4018827301a611c4721827b050e0a047158e351c4e0c1c81b8f351189014e1f080a8809b30b406e8d2b0052005471d80070316144c78a87511fb100de01480371b6e01f402681a104ce005471d800708c2062c695803100a200cc06e80630e3a1c8c3d287991a521d9c13981b701a611b471c835b22861584211404d800e34ac6be8f41185a00cc06e80630e3a13ec0544037800e005471d8d2b0a263d4c13340299a56057c0b48be5196d001e00a8e3b1c7e001c22f8e390052450471b40299c7e00a400a8e3b000e117c71c84631c8600dc71e8d2b009a30b40198d1d0e461d9c38f879d0e3a1dbc059845d006212cc1ac8381086610d420d8cb71ea601ec6db81a5197e034c6908e27051e38ac0af8fcb1cbe380a026ce3f0052005471d800708be38e42318e43006e38f469583fd1e8238dc259856d1d02140437588bd1c8218dc59940479a5638f425980151c7635f407c88bf01b632da01bce3d00620f540f38c2d1e8238dc1f18e4105b20f32003c0071c8600a471e803703ce30b411680071c8600a471e803707aa0f5c1f18e390a02390201bc0071c86011c71a8189005238f471f80151c7601e46958031009a30b401980dd1a3a022c391827904fe1d9c7158cbf006e069465b8db704b6058439f8c3d1c6d01360038e43008e38d40148e3d1c7e005471d8d2b0062014c034804d04f209fc7158cbf1e4206947018db701f605846828f411c8238dc2e783591df20e143cb874480d300a471f80571c7238f4695914107fa3a0471b88bd096623a2029ce3f08fa00a471e81af1a5603640708cb71c5601ec0218d21111a05040d28e41045e3d0425f8e030bda22fc71b903f0b9e0934259899c809b001c72180471c6a06240148e3d002a38ec03c8d2b00621ccc397879f0ec200dc65b8043009a057c04f8433037616140348d71080e38e45ec8e36809b062400a8e3b00f21cbc3b08037196e1ccc3cf8eff02aa16147158e33111a101c72080d71c6d00de0c480b6800f011c71a8189002a38ec03c8d2b050e001c71b8053196e00dc06c804d04ce022e028808a809b001c71b80291c7a38fc1ea804d185a0f7c05a8e38809b0f54003804c80a7001c71b80291c7a014c051803107be38e4229823280a7011c71a82870312005471d80791a56014c616805100660374045cf4b1a39014e0038e371c7e00c42378c3d08a6101c1918eef091d001e0238e35050e06240148e3d002a38ec03c8d2b06e212cc01a8c2d015a014c00380571afa38e406d8cb70116038c2198bf71be20ff447440e3802a38ec1ac8d2b007e0e043cd87a10f321d0c20f81190a1a057c0b08dc11b6d036e21a81d0815b005471d8079005238f40238e3503120a1c01a8c2d1a5602b40458cb701b210d45f58fc8815b005471d8079005238f40238e3503120a1c01a8c2d1a5612cc1b88e3f015a03640708cb71c56010c44681411c82035c3cd87a5179a38e41fe875908aa380c2f684c51835035e00a8e3b06b234ac259803f070a0e042e7843307b6380a056c0151c7601e40c48287006a30b41ac8d2b096600fc3998fc919961d043cf8f7b0ec20e042198435196e010c5fb80e302be090c0aa8ef91c56002c81c8d0b1c4d00d602883e501ba3d2c01a4047805238f471f80151c7634ac01881ab08de354471380471c6e00fc2598359015a30b402883e501ba00d438e871f0e421e643ce8381086a32dc03d8c891c860ca46968185030e14346db8d7d02ba041c1988d22815b34ac0148e3d008e38dc2598e3f002a38ec01880ad1c8617f46448cb700fa10d40e880b981f636da056cd2b008e38dc01f8e3f035600c42378d511c4e06bc00a8e3b050202b462b807d00f636dc0bc81db196e211c21a8614815b005471d8e271c6e00c471580ad08261d5c7018fcb0ef21ee47fe87b2815b38ac3448e40808f)))) (q (q (q (ReplayFast.packedGroup 6 0x20843f688190f7644ac2a0855f134636e420c8dd30a8218dc36d88210fda164489585671a0221b40b5804a80c726d44d384e9132501862ff824080af105c378835e80a718fc5d6404d81e2013a025c5410719011e2a4866b0e75010e716830a8083170443b403d92f644ca01bc4f9054100ce3398999026100c624e834a805318dc313400783f6001a010c21902b2008401880290cc2375c40b8ecb10321f0433189af0d6e308c36f803f1092006c4da83d50ad2134c6a340298cc200a2018c661133900a6424876c80431984085863712ea0084184825080430c748a8896480330efc2da85f6802b0254136400f840a001a006ccc11861001e0038e3722d60032003c01b07aa003c616800d000e376c23683fb1c82086c70180150e3e31b40938cb711b6158c1ed90031aa5005669580191c7a12cc0078c2d002a38ec1ac800d003600cc1ea83fb1c82086c70180071bb600c43ce8f51070210cc21a8cb71cbe057c0ba80b91df1006600d83f90019003e010800d800e376c0ce8e391afa003c00684cf00a5003671c80151c760d6c22f800d006e005471d8e391afa003400c914307aa0d6c22f800f1a5603e402b8079006204a407e8be1059a36dc71a90131c0600f421087b70e26072c6688e268033005471d835b08be2f8a007cd7d1c72005471d8d2b185a00cc00780290032450a014cd2b001a35f407c80151c7638e41ad845f07aa00a471f83e7006f1ec43a44029800e1f946ed400f9afa38e426884cf1c7e38f40038d411bb500366958d7d01f2005471d8e3908be001c6ed8433001e38dc21a8cb7001a1b9c0368e3f033e166c03240198f561eb43a68725216e4382006cd2b01f2005471d845f000e376c0218bf709aa019c0af8db71c7a06341eb84cf1df2003439e400f9afa10cc71c80071bb600c40078cb7003230b420380371c7e065401440378b36317a014c0071bb60064616840b1c7a133c2038d2b002a38ec22f8057006243843a78f670f5a450c1ee8e41104a38ac248889f08e2390a00cc0151c7600640fb8e3c8033001c0148dda801f35f421980151c7638e422f80071bb634ac5f281751b6e06340078e2b1e8230b401980df003238f4014c4030e6100661ef84cf00c6003438e400f97ca012c0a08562800f001c0c580151c7634ac0148e37007e003c023801907aa10441fc8c2d1c7203740318721025d0066023800f005238dc003818b002a38ec695804d006e006465b80d9086a2fe403d872b0e4e1ca42b08f671a5201a488a80511c7235f4616846d03420afa00cc0470052006471c8041180e1b9a00cc019008d01060078d2b005238dc01f80070316005471d8041025e1ea43908060806f00dc023800f002a38ec0148e3706b234ac01f800708c2062c0378cb7003238e4020812f00d21ea439087b5083e0ddc030c06322860184616401980620062037c359086a2fe4841841e80333a0400c846d18ba115c1918ef280d3003c00a8e3b000e11840c5807900ae01047e4404d806e005471d80291c6e0d640038d2b1b6e144c78a875b0f7230a421a8377196e3d4c5b440379a5600a471b803f000e005471d804d1b6e03ec0b08513006e0462026c047005238dc003818b002a38ec695804d0b0a01ec65b806901ba03846168e2b00860982034cd2b002a38ec003818b005238dc026858500f632dc02380691afa301c037407b886a2382037c0470b3e16140078d2b005238dc01f80151c76001c230818b0abe01e461680510b461ccc0af87211b82018c29586e709563a02034c047009a167c2d28585001e34ac0148e37007e005471d800708c2062c03c803101f2176406d8f6502be32dc2688e391d02006404f8f0101390136023800f002a38ec0148e3706b234ac01f800708c2062c03c8031091a1254219846d1c72015c02087331f921e7c394838117f21b9c6038cb6808f003c00a8e3b005238dc0038461031601e46958e3d096600d461680691b6e0134286806f008e37046f8897d07ae38e46b88e3d005238dc00a8e3b1a5612cc00380691b6e01bc03c84610316003c01a8c2d008e01342868dc11be225f41f18e41035e223462c406f802a38ec03c80291c6e001c230818b001e00d46168d2b09660d641ea83fd1a8a38e2026c0151c7601e40148e37000e11840c5800f1c7a00d46168d2b0966161c03787d100f60f5402684f280f738f403787d11a56005471d8007005238dc0348db700f211840c5800f006a30b4259858706b200c4023807b0ae613cc3f083d70f6a38e420f846d1ff901ee0d0855f002a132c7e18e3908da3a041e883690b8638943fb851e80df005471d8079005238dc00384610316003c01a8c2d06b200c43d287990fbe3cf420f85731c7210cc026902480d303ec0b085131df200de5e78f14801f001c018800f006e30b4026806105b638e2030c0070996014e0798e3c809b0ff42088e39099638f201bc00f015609cc69580291c6e00fc00a8e3b000e118401b801b07aa018c38e80611c7223e426584fb1c7a35f42078053009a390471581091a4204aa030c3d51a5600c41fc846d07f638f47209147021235f4069804d802a38ec0d08f6901a9003e055800f185a006c69580291c6e00fc00a8e3b000e11841ea80630e3a1c8c3d287d519ba38e41fc8e3d0b0e3f92007c0151c7600a471b8359000e) (ReplayFast.packedGroup 6 0x11c05b80670036015c056858506a5015e02b801b0c821b2c033866f041217040af82f3016a03046b1877706ea184c1f9853c816b015c00d86410d96170405b8543016a04e48948fa30fb619e43e6860d07662c7426e853c816b190417789af062a150c358866104522582056c9bb0d62198468889b080af019c02380b7062a02542a18585137e170405680571fbe0f2433c84a509d6168202bc315012a150c2b380b50fce26f435886611a22015c5a140ad80ce011c18a8095137e02dc2a1815f0ace1b0405689bd0d62198468889b2816b0c5404a85430fb202d48948ba4815b19bc1048fdf02ca030433c8b250449011e05b8067062a150c33d905d07fe011c41d884100361e243e087d90fda44a405689af02ca267205bc06700363f1c033801b1b9e0f542e58315012a26fc33d905d107621043c487c10fda02b46e78315012a26fc82e883b0fb244a44d989a100522ce2033c0b9016e0c542a185670036019c0618f5f107602d44c940c3932a1904177895e8173006c0338995016e02e41ce898a81730c542a1856709be37ec3e082dd11fa197c73240b7862a265c04ac5430ace025425a4067862a417441e881b00ce265c1ea867b0a860c541ff905d10761e243e088410fda02b44c5839d132502b618a85430ace137c24d8383096e056c2c540678d82139c04a86d480af13942c4404789ca015a01fcce5094d006600c84ad008d00664bb80ab12e602dc33d86bf015a1374055897300ce217442c8db5107620f441f88410f821f343fa87170fda3a5c05c801b005225b400b896f0d66335c2c5849b11fa0064897803f1f3e16dc40785f9039e0b3c44d40b98d7e0d7c3788396816b1ac441640ad808e02d438580ac816f159c4b740b59b12011a056c01b05e20a5c256864303c225dc0a789748157011c00d870909fe25dc882895b03f602ac321897510ce1052055c047003613fc6c440a3805237ba033c067008e006c1ce80a280cf019c051c62f12e9019e30c8bad06e225b40238625003625dc7e3870912de25ac4b980170f8a137c16b85a0808f25e431b80a30cf625dc2e080ad0d9e011c4b680ab00ce25c2055c04712da02d44b74047814619ec4bb85c10cf2011c4ba80ab10321f643e0896f12f236fc4b58923192625c420c856f013d02d62b789790156205c7658f3b063202b4051867b12ee19e43e4896f0d6e217c24f862712e6006c05c80b5016d02e62e28ab4816f27542a98029125102d677584f105d102ce2a98a6b098902b64bc8047009e25d2051c9790156011c4ba881f0e2e028a023c0ad003602ac40b8ecb10321f044b780b312ee417433d804712e502ce336896f12f2014c6e7885112da2b0c4b58371223d011e4bc8243016202ac40b8ecb103625bc3578f9712e210ac258896b008e24d2058c4d704d102b60f7894681573e944bc40578d82159c02b40198d8a0062021cb6d008502a635e844e812f359c04b40a38c56309a04fc5390e5902763408d42812b139c1544093818608e2046c66320e101f6331869080f70954298828480e30e2c428406f91ea3f7a036c39f0ab20042034c0d10861011e18b804680cb07ec14f8fbe809b19ec3108f8c805313e427e802913721374026806500d201bc4cb866322561f9c3f9850f156601b44de81e106e218bc2eb406f80d213e41c9806da1e615e2034c02909fa01340348979194626cc27c89b9135613747608ccf083204dc28a806d0ab6172c5598c1103ae07ca034c02909fa0194026855b09f226e426e8069083201bc4d984a5217238344cb86632256143c1c487eb137a256438b862f20e101be27c84fd005226e44d584dd1d8101b628789bc80d300a427e8065009a13e44dc89ab09ba36e44d9853700d2210403689972256333c3f3850f137a1b0438382f5063501b602684fd00520e4c85589590cca0c4c207882b175a07d2034c4fd0052019427c89b909ba1fb45914065805213f44d584f90ace26e2026c02909fa26ac27c89b90ace00a427e804d137a198435884f904b225144dc89ab09ba01944ac831721f50196032802909fa01344de86610d6213e412c8945137226ac26e806912f20c5441a4069937a09644dc810b01ce265c0f0912b0fce1fcc66c89bf226619e42d04065805213f402689bd0cc21ac44a284f9137226ac44589b3093e158489a897900ca0c5c4ac82b3075226fc2e080930249019601484fd09f226e44d58561009a26f433086b109ba096441a404d89f213f401489b9135601344d98561073209644a284dd076215e44ac8665062e0a7c03287d90fa63f045e08bb302c23f8c7f98bb880cb26ac36089b9136615843f3883b22561c0c4cb8dcf040501361cc90f28053137427c8029134a349440c87f300ca26d4330862b00d226dc03685d70ba60dc434c804d12e643cc4d1871b00e2356c18c811f12c61b3c2e6406d805213e403289b503c2452c02740698c5609c40f08dd50abe268c2528e0d0089019627c80290732014c4db8dd521e6268a014c0690732137435b86370daa205c7658065175a18fc03685bb1eee417433c8995124600a44d8406d89f226344d4816513463752034c0cf09ba1adc31b86d5102e3b2c40c87d900ca264c4d38f7720ba19e44dd8c9302ca10646ff40538732014a032c4f909ba198c0324067856215da032c6370db6)) (q (ReplayFast.packedGroup 6 0xadc38b8ecb010a179404682b8803308dc2e0803d006a42c2005c053132e00a44de86b10016256403981e3014d002e02e80230032152c4d580571372028c00582bb128a023c2d940578ce2014c4cb8029137a199c3588023003242bc7148945141226ca014c0230032015c4ac8029137e080c312858310063b2c5c8805da2a2259a014c01b0c7e31fc00d863f00ae256414f802300320c4c02989970cd6222c0f081e90052268435985450a2206e476d877f128a088c12b913709ae2eb40418ffb217a0de2014c5e90052275452f40578036008c02b801880a7008c00c8053128a21244dc800b1355014e8a8808f13421acc00d80230032014c02f8dcf16ae028c4df820312b21894189842c80a7259c02989b30046152c04789a10d6600644de86610c5e01744ac81e3062605f42e0806b015901764b38053136615740fe814480a7008c00c82ab0a961b0c04789a10d66006c286849d109219bc4dc908522161fec41d85ad0fb2027c20c84050caa26f433c86610c5e13ba011c05300ba008c4de895911e226fc2e081e3053e18bc358888b1092006c051847f128a039425e40ad853e04fc21640a384b2023c00b405d804626f44ac81e3053e1ac44cb832700e62512029c023137a18bc33082b31b020c6402981e102fa44cc4d586790d8213ba029c2b31b0208dc6f083371e2d008e0118e6d12b1008e336805d132e222c01182d303c207a40f889ab0d82006c029885100e202b44d08379038e1acc16081b9136625144cc8101137216cc18c83ac804701744cb80a3056626fc1018fad0cda189414f868d100a200c3bd8ecb004636d44a2855f07a626645c940ad8cda222c0388ae4814f06e44a2405d911601744ac80a7128a0a7c2dd82b31092006c07889b904b2141c20283951b9e259c1a781e1085618644df90850afe11fc0fd8bbe814f16ec159888b20be006c0728507080a07a42148425090e3b0c6a880428147222c332866312b201744cb408f911601e403a89bd003600240394079803601de014824c80eb143c00d400995662804161800880af0b141c889bf00ae0bac4b340738036256403a80291be20dc40394075932e26841be807383c6265c335829f0c5e092a027c347030100265c482c903ca028a000c001001241ac35b8000808f052c5e84009a2a220640048001009e1e2402388cd00ea01cc46f407580ea01dc6974073902e3b2c11b80010d7a35ec18c87050b3219e45e98882808f07bc004c001009e00244568cad04d220643ec807500f2011c4548d1b114e01cc4528e7d0e1a146c455407380f201d440c87d91a36229c3dd8d311e9e22aa023c8171d9620643dd8047114a34c471488aa808f16ec000844b0a9e358c33c8295203a00cc821823e801320643bd8665008e078400440478002013c40c8789103601d403c8269119a02a486c80450cf219ec46f884911060acc4908fdf1d5a245a004c07300ee1142003c2b3046e19c472e8d810a420c6468a865880030004003853b0195001e004889d0002001c458884911f6011c33681151255011e00388b10002212447d866b001222742a4831700ea01e469c8e290aa624744848d1b0d663b92003c00900021c3416f86711212011c3c6800711ca07f468488fb113a151c03c8073024a399c2d685bb03c224ac1be843e800f002444e807500ee0c5418082ab000d011e000870d00ea01e43ee8d1b1a12247201ac4770ce208dc21b4009801222c400084b1125619a4039807703c60a7c31782530efa023c42487ef1212138c47d4009a15e0002003d15111a500064448f2b0196137438580a700120004057801b05e212b417684fd006a220c00b800710aa21a44388879008e159c005831d1eaa125a003c0071169022e8a8801e80a319ec02840878cae3e8432d40858d7e16047c14067951a013c5454057863a1662028c8370fa61e8a023ccd70f821f9c29f84df0ace1f0c2c583190a5d00d6103828b0699002e18a85430ace1b042c28095008e10cc33180570cf619f433f8051073634447c1914f102620ac1148f3109be139419087cb0f7e06cc6988067091a002c09b82f702c60d4405b8f250932128420c84230a661ee439c890112361324463400b8ace150c02386630b0a1b0418a843300ae19f433f805107363e0c1148f31064220ac3df81b31a6219ec272875d00ce453c3e584df09ba34440af82f300163c94220817308320dc401a905906b22f2c26d80b9084612645fd87b9098214cc48087388017159c2a180470cc6161436083150866015c33e867f00a20e6c7c182291e620c84409878710561efc0d98d310cf61394033914f0f961cec0af82f3010a021c388808b001602b405a80b7098e02e45fd8c0b1ae2374205ccd971ae22ffa05bc4db06ba1c5205ac5670736139433f867b0d821a7415684db20b205c43af40ad89460abc082400b83263d8c7e7800b01fe08ac18040678866326a028c0470866161464d8315008e10cc33180570cfe19f433d85850ace150c24683d500a22ee42c68b6b0fce11b423587d9178a2f1c894835b1fee0f0a028c585091a0f540d981b100a211b42358bc5178e0d6c03c8f7280a312341ea8493207e03bc0748bc1175e2ec40288c6d0e42227a02bc5430ace1b042c28e911fde3ca441f87170d1e326c5e48471092603bc10e8bae808f) (ReplayFast.packedGroup 6 0x19b400d8071003a01343698dcf0b82021c42881ef00220004029800f0d6e0dc4016863f21de053428285b30db2206440b87c11d961b7c01c800d07ee0184308404d8036373c33685c100e20074043885103de09a4008823d186e01ec0f4802d029a120a01ccff101ea35d200ec07b186e19b400d807104d207a40168e3103de18fc029800f166e022401c801d0776373c20682490b823ba4428837121de013402e9107040204ca02ec66d1c51013620681e10a420b1c37f8c631a721b4c02683470a0a18dc7458e5719be39a46fe81cd1ad100762ff865302a633fc02e801c8113006c33685c100a6003c31f8d0f0c21020e368836c809f3bcc8814037806e006a01fc551013633e4027803e80fb13b46eb88210fda20643ec87c106d5011e2068c37008d01ee0f8826880db44b475f40698a6a34e400b40618cf20cca028c2eb065900ae11a89ac8027006c27c80770166004c0f980448047156c03b89291bde00ac2e48022809b1b4c357887f09b201ec8af404389da162a020c4a50e1a006c55a8d6509f215d4020830f037e120a020c02b017a024a01fc01b0106024201ec1e513b100ee29b848b1eb2162a014c23d0085004633685bb0021008e0ea8086803f0c6404f40199ab62c1a007c66d012e023a000c00105da00042568961015e26c2000c00b019e454400d800103de002c00c8fa5001e207c5238717222e023433d8abb1b9e2b5200cc6370015003e00d800f000207bc0058fa5103e1c5c00f80190a1e29f45c0808d0051006600f80010016006c00784b103de00640078a8f173e04840548dcf0cf2163a00cc0010016006c00f8fa5103e1c5c00c800f0b7630dc0f7837f00462c3454980e50152023433c8b65090e11ea011c66d1b9e21441b8832516b5007e000800b0cf607bc35b844f12a1006600d800b001e00040f786371f4a20642588c370032157401e83730f12003c357850f15ca005c1a382eb02f604dc00f87d31f2a1994523401f8626254200cc001001609a400781ef05e618dc7d2881f0e2e2064258866d003201c42878017003e0c4c5388f931525007e357804d0fa500662dd866d010e407403484d68023021c030823b203900060078001215e0042000c00100232a4400586b7003e18dc5da400180022c2c48c800b0d6e003c8358637103e205c3fc8ecb01e219c411b8ad3054e006422c8183125e2e8a000cb9d00161adc83588171d9615a440f871710321eec31b801104862454007815f0ce2008c5b18ab90c0e3a5c03e8f810cf219fc1518ba30f2a106421e843b007602241b88727007e00045bf856b09da3a8a011c00b0d6e41ac00d800f0236026c5908b7e8023002c3578a910626007c31b9117053e19ec0118ba30cde45445698fa510321e243c2801107dd00962dd866d077644dc043807119c635ca00fc6610cca2a42008c6790081003e00f84ad0022007c00d800f05e2032c38584fd09fe005c4d886610d621afc30d80508023007c00882ed15a612b40578ba2803f007c005401180222bac00881ed004a142400d40258036007c00881ed00da0094045406d8cc601b45b3408b802207b400f8b8300db190c612402580220e44036801f001e1acc3e9883b004a190c4df832f1b69004600f800f0036022c48f8a951462004414f81d317061acc20e89bf1b9e17a45b3832703c206f41d0408b8036190c19a406d988a2d442a48a18803f006c045806d003e1adc0078d130cc219945488dcf15263754242902080db033c045809504d207a40f8801b186e01b42428016812b022c19d82fd018a006a045c01f0d6e003c02281e1012a30ac31b906b1032207c3bd871700fe022c4734095812a003c6b64095803e003c026c6f10d6e42d43328a70803f454404a81ef009a003c00f8ad3161645645d180a7015a0fbc0518d6d03fa239a056c31d05561e2c3c7881b0f06210c6eb8123171d029e56986370f09028e111865f0cf22ef204ac1ef009a454400f8ad316162e7418e9065171d0136053804d0d6e1abc0078a2d20d6206c4228b6310922e7404a8b8e809b003c13481e10c6e1adc83588190ef6207c38b807f03de2542007c04d135e003c051800a801f003c053c2e1003d028e795800f81460c540538b0f05da003c25683a51549029e0518315009a022c58540a3809a28b4051808b1461028e176800f095a277c0fd8a2e809b01340f780a3139a0c5452a40a386260c5c4f8404d9cda02b407889df009a029c51880a3015f07ec007404d815a39b44e6801b053e03c44ef86f304d202a40268b310cf2028c6698dcf0c7e12ba056ce6d062e2542053c0a7062e12b454a40a7895a28c2051ca93062e28ba04fc6211ce1023e1488bbc810b1db41b740838aa219dc04d8427070e116a040c147020501fe12f858280e701fc0408c1480d718641ca863a80bf38b40a8830c80bb3214308847d021900760a98734801b0074006405b8cc63012029c01b05d6014a02bc6af0fa50006000872e80a718fc3368c3704de0b1a01ec429080900a66e78b5080472e742548b62801f0bc4256800e803b0074108821d1cad007610a8e8a802330dc1cc801d03e207a400886fd21de275401182c305d61b442dd86ac8047143c59d8f2700b60e6483690f30af22e4c5e18f0303d207c44ea80111e7209dc37e833d21de0b1c4068813137e))) (q (q (ReplayFast.packedGroup 6 0xc31b8fa5103e1c5c35b800900220c4c046844f0cf62bda008c0070962000c31b8fa5103e1c5c0af800f153229dc45784ed0095003e004867b001e3a5c527400fa2a23a5c14c400d800e12c400b80030c6e454400482830032201a004c007001212c40048e6d0022000400682b3001e13b44a98003173226da007c007001230dc001801100020034336801b04d2137401185d1001e3e92008c00904d2001c7368033008d003e4cd88171d96206c0088eac801b001c0048dd7102e3b2c03a800d001e266c008c41912d2334a006c0090006003420c8cd3057a1332007c00f21ca0044003400f800e003c008c147000e002400d82690cda0acc43081e900ea17944cd90671f49003e003817b0ab6266c62883190c6e36aa006c6371f4a20643ec8d1b026e03c48728003000e143400680090cda006c13485bb0da639b40bd81790df6157402480a10382009405f83051126020c218400d801239b42aa40098012000c06780111375002611b8671000e057c00186d302da191c82b8fa5103e1dac73382a7001200541598e5d001a0204281400983c208dc121829d054a098c10f8221038a0cdc13e8e62800f454400d8003000e19b42dd81ef00123ee440b8ecb002601dc424837b001e0002009c003000e09a40f7807b0b7630dc36980130162007459b842f1c62430a00ec00703de002435b8fb90026006440f87170c5200740a18fa91f260a6a00ec00703de002435b8013003218a43368d390a6a02947d44019878e45641e540138036000c003826903de002431481e900f616ec3368c370da60acc00c802d06f20764000801d00261c3400f83191ff219e40418cd2803f31442c98156803b30dc0f482b30da20cfa00cc003000e002415985bb0da61b44356810f003e3142009cfb9102e3b2c007c00f0026266c33d8638802701f45cc8952801f3ee400780311732273a007cb991391003606880288013001c2dd866d0036000c004800d00ee21241bd863700023e9440d800f143e00c451a400f802e1abc728400d8012001c13481e100061adc0068a150c6e41ac18b8819103e1dec38b807e801b002431b8fa5103e1c5c0464009800e000c0f78956800f003431480090ce2006c00180cf0da6415c003803700ee011436881eb03ca003c6ea80190d0d003e0678237056635ec188833f0632054c3438c80800f00243389057001a3ee440b8ecb00061adc009801d004208dc08582b31af6001c5c3800f007a0472010c009001a004c00e80210ce2415c00d802b013232bc706855f1ba90086006802100261614004867100d23ee440f87170c521adc067802722b20c5455f8b9500b5009e7c98af48043033c4f1915913e9007600085651ba9004e06789b50012003435b801303f645647dc88171d96207c3fc86290156060c33d85f88027033c4b2400d819e000c4dd40098c6e002400d800d00ee005c00186b7019e1b4c0088a9d140e2e2c8194011819e2e644aa400d819e000c00686291375003606480cf00123e9440c8eb31afe29a44aa80cf0d5e33ac4a140098006033c3698849019200240b68a39153a261c0174009819e006c0048849008a000c36986470192004464781e110c618a40fd800d1a6a32ec0678fbf1afe05bc12789d08023000c35b80cf14962b7c55f89e3147e18a4335857a8013033c00d88490012003632288eb11cd002600186d3019205b401340038006002400880210aae00740e18823009d000e00680cf22a2008400480110006004c37a8a3f0c8a239c35e8041143a083483540138022003400480c9002618dc0134013801a00240108cfb006a01042708012806b00340048011019e0c246eb88190192015c4a1831712a9009e06780268043004400680cf14ca375c41087ed00c50076022801180120034067915100361b4c03b8011109202146eb88190fb2007464986791d9e1b4c06789e922aa18dc2278f7700cd007600b84190856000434382fe802300742e08073002222e400d401d801a033c00d80770cde3b54159809d0b8201cc05d80c700be04dc3b68dd710321f6400080170d0e146468182e48023170403980bd019a08f41a140098b82341c00481a3001208dc2e08d6b1a0e01146bd82b303d6079401a805480130034067801b001201dc0fe86d3010a375c0088017103e1c5c40c87d90c6e0084037800105fe106474c8c9280230034067801b001201dc0fe86d3010a375c40f87170d0e18dc010806e801300343388045001238a4008863703ca00662af86711c52033c00c8567136900660678b0716be2f7c8a68a2703d605fa008c0cf001a45444f4801104ba18dc36b88210fda006418e8abf035a2b3200cc0cf15ea06b45834011a2a20034067863722aa3202004c0cf001a45444f480010ce2170400c800911ce00442b786370dae363440c86790fb201b2008c0cf0d5e2c1c5138bdf141100260008019001a033c857868700122c1c31b84b8801342bc0008019019e00348a889e90ce2170424f80090c6e25cc1a586d68013341c338801b063a00240084019819e00348a889e90ce217043578aa9157e2b34331906b093e34441a589e3215e2b62008c0cf15720004369801d0d0e021400c8dd7093e004200ec0cf0a59004640b8ecb10321f6406780010d0e145c20c89270f29003e0f58044801b09a40f48c3700f6) (ReplayFast.packedGroup 3 0x2400180cf001e2e9c4b9915922a22b62007c00d215e001a002c0030da605b4323800f001a001c3389127000a1b4c028400f800600343388007000a033c893876d1bae205c76588dd000200240078b1715be10245d3400f801a19c40038005019e449c3b688dd000200246ea856522aa372a006c00f001a45440048003019e130c54e400f8d6e18dc3328bb4801b00240038003186e16ec258826909ae1064006855d00f207e403580591bda3e9400088190fb22b941a3817b026e346c28d899a801b001c03a8011001a000c31b8fa5103e1c5c13481e122a2004c0078a828027002400183131546019457f4011801a)) (q (ReplayFast.packedGroup 2 0x1fb4006867120ae002400380cf007e01140f281eb0ce2415c2c2803f022205fc8278b54800b000c369800502da3e9441087ed001a19c482b80090df6001c276853f001e000401f804503d607940bf855f008636340d78679060605240bd400f9bae20843f688190fb2002400286fb000e159424e803a8013) (ReplayFast.packedGroup 1 0x417880010036032c16386a5081e044a000c00b001a07bc0048585019e299400480030a160002001c00500061b4c0b68fa51042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28868 : (runProg 6 (evenMask 217) (s28868,get4 s28868 0) p28868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h104 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z4994,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z6762,Z1853,Z1853⟩,⟨Z2645,Z7490,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2058 104),Z6901,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2863 117),Z7719,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4557,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1472 u61 61),Z5549,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2289 u107 107),(R (R Z7058 u28 28) u74 74),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4841 u12 12) u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1734,Z5763,Z1734,Z1734⟩,⟨(R (R Z2452 u107 107) u127 127),Z7221,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5019,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1894 u53 53),(R Z6796 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2671 56),Z7533,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z296,Z4196,Z296,Z296⟩,⟨(R u56 Z1198 56),Z5419,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u57 Z2097 57),Z6933,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2955 121),Z7770,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,Z4651,Z509,Z509⟩,⟨(R u63 Z1569 63),Z5656,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2330,(R Z7088 u74 74),Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u71 Z742 71),(R (R Z4866 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨Z2493,Z7295,Z2493,Z2493⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,Z5211,Z1070,Z1070⟩,⟨(R Z1950 u40 40),Z6835,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2700,(R Z7595 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),Z4332,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5465,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6983,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z625,(R (R Z4744 u12 12) u76 76),Z625,Z625⟩,⟨(R u96 Z1642 96),Z5682,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2362 62),(R Z7125 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3415⟩,⟨⟨(R u96 Z798 96),Z4922,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1787,Z6521,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7343 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4002 u12 12) u76 76),Z141,Z141⟩,⟨Z1109,Z5248,Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z6871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7646 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4400,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨Z2244,Z7034,Z2244,Z2244⟩,Z3114⟩,⟨⟨Z653,(R (R Z4805 u12 12) u76 76),Z653,Z653⟩,⟨(R u65 Z1692 65),Z5725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,(R Z7159 u74 74),Z2402,Z2402⟩,Z3469⟩,⟨⟨Z864,Z4959,Z864,Z864⟩,⟨Z1828,(R Z6739 u74 74),Z1828,Z1828⟩,⟨Z2602,Z7417,Z2602,Z2602⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5000,Z969,Z969⟩,⟨Z1858,Z6775,Z1858,Z1858⟩,⟨Z2651,Z7499,Z2651,Z2651⟩⟩,⟨⟨Z268,(R (R Z4043 u12 12) u76 76),Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5278 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2071 104),Z6913,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u56 Z2885 56),Z7727,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z5559,Z1490,Z1490⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7064 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z4847 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,Z5772,Z1740,Z1740⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7250 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,(R Z5027 u107 107),Z1028,Z1028⟩,⟨(R u117 Z1903 117),Z6806,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u20 Z2675 20),Z7572,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5425,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z6939,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7792,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4676,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u96 Z1580 96),(R Z5663 u107 107),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2339,(R Z7096 u74 74),Z2339,Z2339⟩,Z3373⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,Z5841,Z1760,Z1760⟩,⟨(R u104 Z2500 104),Z7301,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3914,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨(R u104 Z1954 104),(R Z6842 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7608,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5471,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2193,(R Z6994 u28 28),Z2193,Z2193⟩,(R u57 Z3034 57)⟩,⟨⟨Z632,(R (R Z4772 u12 12) u76 76),Z632,Z632⟩,⟨(R u96 Z1652 96),Z5691,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2368 62),(R Z7138 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3424⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨Z1794,Z6705,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7364,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4011 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,Z5252,Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z6880,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z7683,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4473,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1393,Z5525,Z1393,Z1393⟩,⟨Z2250,(R Z7041 u74 74),Z2250,Z2250⟩,(R Z3120 u122 122)⟩,⟨⟨Z663,(R (R Z4814 u12 12) u76 76),Z663,Z663⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2409 63),(R Z7168 u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3501⟩,⟨⟨(R u90 Z899 90),Z4967,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1838,(R Z6744 u74 74),Z1838,Z1838⟩,⟨(R Z2610 u122 122),Z7437,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),Z5005,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1862 104),Z6782,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2662,Z7513,Z2662,Z2662⟩⟩,⟨⟨Z288,Z4080,Z288,Z288⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6921,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7738 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4604 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5566,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2308,(R Z7069 u74 74),Z2308,Z2308⟩,Z3319⟩,⟨⟨(R u7 Z720 7),(R (R Z4852 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5791 u107 107),Z1746,Z1746⟩,⟨(R (R Z2480 u40 40) u64 64),Z7265,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),Z5034,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z6814,Z1919,Z1919⟩,⟨Z2680,Z7585,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z312 7),Z4247,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5446,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7812,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4734 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1590,Z5667,Z1590,Z1590⟩,⟨(R Z2346 u125 125),(R Z7103 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨Z762,(R (R Z4878 u12 12) u76 76),Z762,Z762⟩,⟨Z1764,Z6089,Z1764,Z1764⟩,⟨(R u57 Z2515 57),Z7309,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3984 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1098,Z5225,Z1098,Z1098⟩,⟨(R u104 Z1962 104),Z6850,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2758 117),Z7620,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4352,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z5481,Z1358,Z1358⟩,⟨Z2207,Z7003,Z2207,Z2207⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z641,(R (R Z4776 u12 12) u76 76),Z641,Z641⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5709,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2384 126),(R Z7145 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩,⟨⟨(R u1 Z830 1),Z4931,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),Z6725,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2581,Z7380,Z2581,Z2581⟩,Z3725⟩⟩,⟨⟨⟨Z194,(R (R (R Z4015 u12 12) u76 76) u107 107),Z194,Z194⟩,⟨(R Z1128 u94 94),Z5260,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6888 u74 74),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7695 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4496,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5534,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2259,(R Z7049 u74 74),Z2259,Z2259⟩,(R u62 Z3191 62)⟩,⟨⟨Z676,(R (R Z4818 u12 12) u76 76),Z676,Z676⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u63 Z2415 63),Z7182,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3519⟩,⟨⟨(R u90 Z910 90),Z4971,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 Z1845 104),Z6748,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2619,(R Z7447 u28 28),Z2619,Z2619⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),Z5013,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1871,Z6791,Z1871,Z1871⟩,⟨Z2666,Z7520,Z2666,Z2666⟩⟩,⟨⟨Z292,Z4096,Z292,Z292⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4628,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R Z2318 u61 61),(R Z7075 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3339⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,(R Z5800 u107 107),Z1752,Z1752⟩,⟨(R u104 Z2488 104),Z7276,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,Z5042,Z1060,Z1060⟩,⟨Z1943,Z6823,Z1943,Z1943⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7590 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4321,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),Z5454,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6965,Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z7828,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R (R Z4740 u12 12) u76 76),Z609,Z609⟩,⟨(R u96 Z1638 96),(R Z5674 u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2354 62),(R Z7112 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390⟩,⟨⟨(R Z782 u32 32),(R (R Z4887 u12 12) u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1773,Z6337,Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z7326,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3993 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5229,Z1103,Z1103⟩,⟨Z1969,Z6863,Z1969,Z1969⟩,⟨(R (R u117 Z2769 117) u125 125),Z7630,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨Z2212,Z7019,Z2212,Z2212⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z649,(R (R Z4782 u12 12) u76 76),Z649,Z649⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),(R Z7152 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3447⟩,⟨⟨(R u65 Z847 65),Z4954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z6732 u74 74),Z1821,Z1821⟩,⟨Z2589,Z7412,Z2589,Z2589⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4023 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z6894 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z7708,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5542 u107 107),Z1461,Z1461⟩,⟨Z2279,(R Z7054 u74 74),Z2279,Z2279⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4824 u12 12) u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1724,(R Z5755 u107 107),Z1724,Z1724⟩,⟨(R (R Z2448 u107 107) u127 127),Z7198,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3525⟩,⟨⟨(R u20 Z922 20),Z4977,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z1849 104),Z6757,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2635,Z7472,Z2635,Z2635⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z4995,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1855 104),Z6764,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2646,(R Z7491 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z247,(R (R Z4031 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5272,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2061 104),Z6902,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2864 117),Z7720,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4560,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1473 u61 61),(R Z5551 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7059 u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z705,(R (R Z4842 u12 12) u76 76),Z705,Z705⟩,⟨Z1735,Z5766,Z1735,Z1735⟩,⟨(R (R Z2453 u107 107) u127 127),Z7225,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨(R Z1897 u53 53),Z6800,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2672 56),Z7562,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z297,Z4200,Z297,Z297⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5421,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u57 Z2099 57),Z6934,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2956 121),Z7773,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z512,Z4652,Z512,Z512⟩,⟨(R u63 Z1571 63),Z5657,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2332,(R Z7089 u74 74),Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5823,Z1757,Z1757⟩,⟨(R u104 Z2495 104),(R Z7297 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5212,Z1076,Z1076⟩,⟨(R u104 Z1951 104),Z6836,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2706,(R Z7596 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z325 71),(R Z4334 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1316 90),Z5466,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6986,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z628,(R (R Z4745 u12 12) u76 76),Z628,Z628⟩,⟨(R u96 Z1649 96),Z5685,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2364 62),(R Z7126 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3417⟩,⟨⟨(R u96 Z800 96),Z4923,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1788,(R Z6557 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z7347,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4006 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,(R Z5249 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z6873,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7650 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4404,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨Z2245,(R Z7037 u74 74),Z2245,Z2245⟩,Z3117⟩,⟨⟨Z654,(R (R Z4806 u12 12) u76 76),Z654,Z654⟩,⟨(R u65 Z1694 65),Z5726,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,(R Z7160 u74 74),Z2403,Z2403⟩,Z3470⟩,⟨⟨(R u20 Z877 20),Z4960,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1832,(R Z6740 u74 74),Z1832,Z1832⟩,⟨Z2605,Z7421,Z2605,Z2605⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z5002,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1859,Z6776,Z1859,Z1859⟩,⟨Z2656,Z7501,Z2656,Z2656⟩⟩,⟨⟨Z269,(R (R Z4044 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5279 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2074 104),Z6918,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7728,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5560,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2294 u76 76),(R Z7065 u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z4849 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z5774,Z1741,Z1741⟩,⟨(R Z2477 u64 64),(R Z7251 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),Z5029,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),Z6807,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2677 56),(R Z7578 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),Z5443,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7799,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4687,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u96 Z1581 96),Z5664,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2342 u125 125),(R (R Z7097 u28 28) u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3375⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨Z2503,Z7303,Z2503,Z2503⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3974 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,Z5216,Z1084,Z1084⟩,⟨Z1955,(R Z6844 u28 28),Z1955,Z1955⟩,⟨(R (R Z2717 u84 84) u120 120),Z7609,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4344,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5474 u107 107),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2194,(R Z6995 u28 28),Z2194,Z2194⟩,(R u121 Z3046 121)⟩,⟨⟨Z635,(R (R Z4773 u12 12) u76 76),Z635,Z635⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5693,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u126 Z2377 126),(R Z7139 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3425⟩,⟨⟨(R u1 Z817 1),(R Z4928 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),Z6718,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2560,Z7370,Z2560,Z2560⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4012 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z5253,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6881,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 Z2792 62),(R Z7689 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4476,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5526,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2253,(R Z7042 u74 74),Z2253,Z2253⟩,(R Z3121 u122 122)⟩,⟨⟨Z666,(R (R Z4815 u12 12) u76 76),Z666,Z666⟩,⟨(R u65 Z1703 65),Z5733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2411 63),(R Z7170 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3512⟩,⟨⟨(R u90 Z907 90),Z4968,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1839 u40 40),(R Z6745 u74 74),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2611 u122 122),Z7438,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),Z5006,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1863 104),Z6786,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2663,Z7516,Z2663,Z2663⟩⟩,⟨⟨Z289,Z4084,Z289,Z289⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z6922 u28 28),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u57 Z2936 57),(R Z7742 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z447,Z4624,Z447,Z447⟩,⟨(R u62 Z1509 62),Z5567,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,(R Z7070 u74 74),Z2310,Z2310⟩,Z3321⟩,⟨⟨(R u7 Z722 7),(R (R Z4853 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,(R Z5794 u107 107),Z1749,Z1749⟩,⟨(R u104 Z2482 104),Z7268,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5036,Z1054,Z1054⟩,⟨Z1924,Z6815,Z1924,Z1924⟩,⟨(R u20 Z2681 20),Z7586,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5447,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2151,Z6953,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7813,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4736 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1591,Z5670,Z1591,Z1591⟩,⟨(R Z2347 u125 125),(R Z7104 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨Z773,(R (R Z4881 u12 12) u76 76),Z773,Z773⟩,⟨Z1765,(R Z6157 u74 74),Z1765,Z1765⟩,⟨(R u57 Z2516 57),Z7314,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3990 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1099,(R Z5226 u107 107),Z1099,Z1099⟩,⟨(R u104 Z1963 104),Z6852,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2761 117),Z7621,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4363,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z5482,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2208,Z7009,Z2208,Z2208⟩,Z3071⟩,⟨⟨Z644,(R (R Z4777 u12 12) u76 76),Z644,Z644⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5710,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u126 Z2386 126),(R Z7148 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z6727,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2582,Z7386,Z2582,Z2582⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4018 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z6889 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),Z7699,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4516,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨(R Z2264 u12 12),(R Z7050 u74 74),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u62 Z3192 62)⟩,⟨⟨Z677,(R (R Z4819 u12 12) u76 76),Z677,Z677⟩,⟨Z1714,Z5745,Z1714,Z1714⟩,⟨Z2423,Z7185,Z2423,Z2423⟩,Z3521⟩,⟨⟨(R Z913 u84 84),Z4972,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,Z6749,Z1846,Z1846⟩,⟨Z2620,Z7454,Z2620,Z2620⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),Z5014,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1873,Z6793,Z1873,Z1873⟩,⟨(R u56 Z2667 56),(R Z7523 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,⟨(R u71 Z1175 71),Z5296,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),(R Z7753 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4641,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1564,Z5653,Z1564,Z1564⟩,⟨(R Z2319 u61 61),(R Z7076 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3341⟩,⟨⟨(R u71 Z736 71),(R (R Z4861 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1753,(R Z5805 u107 107),Z1753,Z1753⟩,⟨(R u104 Z2489 104),Z7288,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1062 117),Z5045,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u40 40),Z6825,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u20 Z2686 20),(R Z7591 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4323,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5456,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z6969,Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z7830,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,(R (R Z4741 u12 12) u76 76),Z620,Z620⟩,⟨(R u96 Z1639 96),(R Z5678 u107 107),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2356 62),(R Z7121 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3405⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4889 u12 12) u76 76),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1776,(R Z6409 u28 28),Z1776,Z1776⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7332,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3994 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5230,Z1105,Z1105⟩,⟨Z1975,Z6865,Z1975,Z1975⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7633 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4392,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z5489,Z1379,Z1379⟩,⟨Z2215,Z7020,Z2215,Z2215⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z650,(R (R Z4799 u12 12) u76 76),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5717 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z7154 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3449⟩,⟨⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z6735 u74 74),Z1822,Z1822⟩,⟨Z2596,(R Z7413 u28 28),Z2596,Z2596⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4024 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z6895 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7709,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4547,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,Z5543,Z1464,Z1464⟩,⟨Z2280,(R Z7055 u74 74),Z2280,Z2280⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4838 u12 12) u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1726,(R Z5759 u107 107),Z1726,Z1726⟩,⟨(R Z2449 u107 107),Z7209,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3528⟩,⟨⟨(R u20 Z926 20),Z4991,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1850 104),Z6758,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2640,Z7476,Z2640,Z2640⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z4996,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1856 104),Z6767,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2647,Z7495,Z2647,Z2647⟩⟩,⟨⟨Z265,(R (R Z4032 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2067 104),Z6910,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7721,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z410,Z4564,Z410,Z410⟩,⟨Z1484,(R Z5552 u107 107),Z1484,Z1484⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7061 u74 74),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z4843 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,Z5768,Z1736,Z1736⟩,⟨Z2454,Z7232,Z2454,Z2454⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1024,(R Z5022 u107 107),Z1024,Z1024⟩,⟨(R u117 Z1900 117),Z6802,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7567,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z298,Z4211,Z298,Z298⟩,⟨(R u96 Z1210 96),Z5423,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2115 121),(R Z6936 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z7778,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4656,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1572 63),Z5658,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2334,(R Z7091 u74 74),Z2334,Z2334⟩,Z3359⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5826,Z1758,Z1758⟩,⟨(R u104 Z2497 104),Z7298,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3895 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z5213 u107 107),Z1077,Z1077⟩,⟨(R u104 Z1952 104),Z6837,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2713 u120 120),Z7599,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4336 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5467,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6990,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨Z629,(R (R Z4749 u12 12) u76 76),Z629,Z629⟩,⟨(R u96 Z1650 96),Z5687,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2365 62),(R (R Z7130 u28 28) u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3420⟩,⟨⟨(R u96 Z804 96),Z4925,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1791,Z6641,Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R Z7356 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4008 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z6878,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7654,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z5522,Z1391,Z1391⟩,⟨Z2247,(R Z7038 u74 74),Z2247,Z2247⟩,(R Z3118 u122 122)⟩,⟨⟨Z655,(R (R Z4807 u12 12) u76 76),Z655,Z655⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),(R Z7161 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3471⟩,⟨⟨(R u90 Z895 90),Z4961,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1833,(R Z6741 u74 74),Z1833,Z1833⟩,⟨(R Z2607 u122 122),Z7428,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z5003 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1860,Z6777,Z1860,Z1860⟩,⟨Z2660,Z7506,Z2660,Z2660⟩⟩,⟨⟨Z270,Z4064,Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5283 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6919,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7730,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5561,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2295,(R Z7066 u74 74),Z2295,Z2295⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7253 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1047 u53 53),Z5030,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1911 117),(R Z6808 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2678 56),Z7582,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),Z5444,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6942,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7800,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4688,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1582 96),Z5665,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2344 u125 125),(R Z7100 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3378⟩,⟨⟨Z754,(R (R Z4876 u12 12) u76 76),Z754,Z754⟩,⟨Z1762,Z6005,Z1762,Z1762⟩,⟨Z2507,Z7305,Z2507,Z2507⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3976 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,Z5220,Z1086,Z1086⟩,⟨Z1957,(R Z6845 u28 28),Z1957,Z1957⟩,⟨(R (R Z2718 u84 84) u120 120),Z7614,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,(R Z5475 u107 107),Z1341,Z1341⟩,⟨Z2196,(R Z6999 u28 28),Z2196,Z2196⟩,(R u121 Z3048 121)⟩,⟨⟨Z637,(R (R Z4774 u12 12) u76 76),Z637,Z637⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5696,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u126 Z2380 126),(R Z7141 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩,⟨⟨(R u1 Z823 1),Z4929,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z6720,Z1814,Z1814⟩,⟨Z2566,Z7375,Z2566,Z2566⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4013 u12 12) u76 76) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5256,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6884 u74 74),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7691 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4483,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),Z5530,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2254,(R Z7046 u74 74),Z2254,Z2254⟩,(R Z3123 u122 122)⟩,⟨⟨Z667,(R (R Z4816 u12 12) u76 76),Z667,Z667⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2412,Z7173,Z2412,Z2412⟩,Z3515⟩,⟨⟨(R u90 Z908 90),Z4969,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1843 u40 40),(R Z6746 u74 74),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2612 u122 122),Z7442,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),Z5007,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1864,Z6787,Z1864,Z1864⟩,⟨Z2664,Z7518,Z2664,Z2664⟩⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6923,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z2939 57),(R Z7744 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z458,Z4625,Z458,Z458⟩,⟨(R u62 Z1510 62),Z5570,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,(R (R Z7072 u28 28) u74 74),Z2313,Z2313⟩,Z3323⟩,⟨⟨(R u7 Z723 7),(R (R Z4854 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R Z5796 u107 107),Z1750,Z1750⟩,⟨(R u104 Z2485 104),Z7270,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),Z5037,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6816,Z1931,Z1931⟩,⟨(R u56 Z2683 56),(R Z7588 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4315,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5448,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2157,Z6960,Z2157,Z2157⟩,⟨Z3018,Z7815,Z3018,Z3018⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4737 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1605 u127 127),(R Z5672 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2348,(R Z7105 u74 74),Z2348,Z2348⟩,Z3386⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4883 u12 12) u76 76),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1766,Z6245,Z1766,Z1766⟩,⟨(R u57 Z2521 57),Z7320,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3991 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1101,Z5227,Z1101,Z1101⟩,⟨(R u104 Z1965 104),Z6859,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7627,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,Z4364,Z334,Z334⟩,⟨(R Z1364 u28 28),Z5483,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2209,Z7010,Z2209,Z2209⟩,(R Z3092 u64 64)⟩,⟨⟨Z646,(R (R Z4778 u12 12) u76 76),Z646,Z646⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨(R u126 Z2388 126),(R Z7149 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩,⟨⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6729,Z1818,Z1818⟩,⟨Z2585,Z7392,Z2585,Z2585⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R (R Z6891 u28 28) u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z7705,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4524,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1450,Z5536,Z1450,Z1450⟩,⟨(R Z2266 u12 12),(R Z7051 u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u62 Z3193 62)⟩,⟨⟨Z680,(R (R Z4820 u12 12) u76 76),Z680,Z680⟩,⟨Z1720,(R Z5753 u107 107),Z1720,Z1720⟩,⟨Z2429,Z7195,Z2429,Z2429⟩,Z3522⟩,⟨⟨Z917,Z4973,Z917,Z917⟩,⟨Z1847,(R Z6754 u28 28),Z1847,Z1847⟩,⟨Z2623,Z7455,Z2623,Z2623⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z989 20),Z5015,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1876,Z6794,Z1876,Z1876⟩,⟨Z2668,(R Z7525 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z294,Z4115,Z294,Z294⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6928,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7763 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4643,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u63 Z1566 63),(R Z5654 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2320 u61 61),(R Z7078 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3351⟩,⟨⟨(R u71 Z739 71),(R (R Z4862 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,Z5817,Z1754,Z1754⟩,⟨Z2490,Z7293,Z2490,Z2490⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1064 117),Z5208,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u40 40),(R Z6829 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2694,(R Z7593 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),Z4324,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u122 122),Z6976,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3022 57),Z7849,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,(R (R (R Z4742 u12 12) u76 76) u107 107),Z621,Z621⟩,⟨(R u96 Z1640 96),Z5680,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2358 62),(R Z7122 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3412⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z4892 u12 12) u76 76),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1777,Z6425,Z1777,Z1777⟩,⟨(R u121 Z2541 121),(R Z7333 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3995 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5233,Z1106,Z1106⟩,⟨Z1977,Z6866,Z1977,Z1977⟩,⟨(R (R u117 Z2771 117) u125 125),Z7637,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4396,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨Z2242,Z7025,Z2242,Z2242⟩,Z3105⟩,⟨⟨Z651,(R (R Z4801 u12 12) u76 76),Z651,Z651⟩,⟨(R u1 Z1675 1),(R Z5718 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),(R Z7155 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z6736 u74 74),Z1826,Z1826⟩,⟨Z2598,Z7415,Z2598,Z2598⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4026 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6897 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7712,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u61 61),Z5544,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2282,(R Z7056 u74 74),Z2282,Z2282⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z702 u94 94),(R (R Z4839 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,Z5761,Z1729,Z1729⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7217 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3530⟩,⟨⟨Z943,Z4992,Z943,Z943⟩,⟨(R u104 Z1851 104),Z6760,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2642,Z7484,Z2642,Z2642⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u84 84),Z4997,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1857 104),Z6773,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2648,Z7497,Z2648,Z2648⟩⟩,⟨⟨Z267,(R (R Z4042 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5277 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2069 104),Z6911,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u56 Z2879 56),Z7722,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4568,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5553 u107 107),Z1487,Z1487⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7062 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z710 7),(R (R Z4844 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,Z5769,Z1739,Z1739⟩,⟨Z2461,Z7242,Z2461,Z2461⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R Z5023 u107 107),Z1025,Z1025⟩,⟨Z1902,Z6804,Z1902,Z1902⟩,⟨Z2674,(R Z7568 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z302 7),Z4215,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 Z1222 96),Z5424,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2117 121),Z6937,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7785,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4668,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1574 u32 32),Z5661,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2336,(R Z7092 u74 74),Z2336,Z2336⟩,Z3372⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,Z5838,Z1759,Z1759⟩,⟨(R u104 Z2498 104),Z7300,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3898,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨(R u104 Z1953 104),(R Z6841 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7606,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4337,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5468,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2191,(R Z6993 u28 28),Z2191,Z2191⟩,(R u57 Z3033 57)⟩,⟨⟨Z631,(R (R Z4770 u12 12) u76 76),Z631,Z631⟩,⟨(R u96 Z1651 96),Z5688,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2367 62),(R (R Z7131 u28 28) u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3422⟩,⟨⟨(R Z806 u76 76),Z4926,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1792,Z6661,Z1792,Z1792⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7359 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4010 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,Z5251,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6879,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),Z7676,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4416,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z5524,Z1392,Z1392⟩,⟨Z2248,(R Z7039 u74 74),Z2248,Z2248⟩,(R Z3119 u122 122)⟩,⟨⟨Z657,(R (R Z4811 u12 12) u76 76),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2407 63),(R Z7167 u74 74),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3472⟩,⟨⟨Z897,Z4964,Z897,Z897⟩,⟨Z1834,(R Z6742 u74 74),Z1834,Z1834⟩,⟨(R Z2608 u122 122),Z7436,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),Z5004,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1861 104),Z6780,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2661,(R Z7512 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2078 104),Z6920,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z7735 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4602 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5564,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2299,(R Z7068 u74 74),Z2299,Z2299⟩,Z3317⟩,⟨⟨(R u7 Z719 7),(R (R Z4851 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5790 u107 107),Z1744,Z1744⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7254 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R Z1049 u53 53),Z5031,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z6812,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7584,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4233,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1254 57),(R Z5445 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u107 107),Z6948,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7801,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4704,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1584 96),Z5666,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2345 u125 125),(R Z7101 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨Z758,(R (R Z4877 u12 12) u76 76),Z758,Z758⟩,⟨Z1763,Z6017,Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z7308,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩⟩,⟨⟨⟨Z88,(R (R Z3982 u12 12) u76 76),Z88,Z88⟩,⟨Z1090,Z5224,Z1090,Z1090⟩,⟨(R u104 Z1961 104),(R Z6846 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2749 117),Z7619,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4348,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R Z5479 u107 107),Z1355,Z1355⟩,⟨Z2198,Z7001,Z2198,Z2198⟩,(R u121 Z3059 121)⟩,⟨⟨Z638,(R (R (R Z4775 u12 12) u76 76) u107 107),Z638,Z638⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5700,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 Z2382 126),(R Z7143 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3430⟩,⟨⟨(R u1 Z825 1),Z4930,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),Z6724,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2576,Z7379,Z2576,Z2576⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5258,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6887 u74 74),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7693 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4492,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u96 Z1427 96),Z5532,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2256,(R Z7047 u74 74),Z2256,Z2256⟩,(R u62 Z3189 62)⟩,⟨⟨Z669,(R (R (R Z4817 u12 12) u76 76) u107 107),Z669,Z669⟩,⟨Z1706,Z5738,Z1706,Z1706⟩,⟨(R u63 Z2413 63),(R Z7178 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3517⟩,⟨⟨Z909,(R Z4970 u107 107),Z909,Z909⟩,⟨(R Z1844 u40 40),(R Z6747 u74 74),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2613,(R Z7446 u28 28),Z2613,Z2613⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),Z5010,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1868,Z6789,Z1868,Z1868⟩,⟨Z2665,Z7519,Z2665,Z2665⟩⟩,⟨⟨Z291,Z4092,Z291,Z291⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6924,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u57 Z2940 57),(R Z7750 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4627,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u62 Z1520 62),Z5572,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2316 u61 61),(R Z7073 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3335⟩,⟨⟨(R u7 Z725 7),(R (R Z4857 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,(R Z5797 u107 107),Z1751,Z1751⟩,⟨Z2487,Z7275,Z2487,Z2487⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),Z5040,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1933,Z6818,Z1933,Z1933⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7589 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4316,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5452,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2159,(R Z6961 u28 28),Z2159,Z2159⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7827,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z599,(R (R Z4739 u12 12) u76 76),Z599,Z599⟩,⟨(R u96 Z1637 96),(R Z5673 u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2351 62),(R Z7111 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨(R Z780 u12 12),(R (R Z4884 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1770,Z6281,Z1770,Z1770⟩,⟨(R u57 Z2522 57),(R Z7322 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3992 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,Z5228,Z1102,Z1102⟩,⟨(R u104 Z1966 104),Z6860,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7628,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4384,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1367,Z5486,Z1367,Z1367⟩,⟨Z2210,Z7018,Z2210,Z2210⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z647,(R (R Z4779 u12 12) u76 76),Z647,Z647⟩,⟨(R u1 Z1663 1),Z5712,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),(R Z7150 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩,⟨⟨(R u65 Z845 65),Z4952,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z6731 u74 74),Z1820,Z1820⟩,⟨Z2586,Z7405,Z2586,Z2586⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4022 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5263,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z6892 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),Z7706,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4528,Z387,Z387⟩,⟨Z1459,Z5537,Z1459,Z1459⟩,⟨(R Z2268 u12 12),(R Z7052 u74 74),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z693,(R (R Z4821 u12 12) u76 76),Z693,Z693⟩,⟨Z1723,(R Z5754 u107 107),Z1723,Z1723⟩,⟨Z2431,Z7196,Z2431,Z2431⟩,Z3524⟩,⟨⟨(R u20 Z919 20),Z4974,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1848,Z6756,Z1848,Z1848⟩,⟨Z2634,Z7466,Z2634,Z2634⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5016,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1893,Z6795,Z1893,Z1893⟩,⟨(R u20 Z2670 20),(R Z7529 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z295,Z4116,Z295,Z295⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5301,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2095 57),Z6932,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7764 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z493,Z4644,Z493,Z493⟩,⟨(R u63 Z1568 63),Z5655,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2321 u61 61),(R Z7079 u74 74),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3352⟩,⟨⟨(R u71 Z740 71),(R (R Z4863 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z5818,Z1755,Z1755⟩,⟨(R u104 Z2491 104),Z7294,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1067 117),Z5210,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z6833,Z1949,Z1949⟩,⟨Z2695,(R Z7594 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z5458,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6982 u28 28),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z623,(R (R Z4743 u12 12) u76 76),Z623,Z623⟩,⟨(R u96 Z1641 96),Z5681,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2360 62),(R Z7124 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3413⟩,⟨⟨(R u96 Z794 96),(R (R Z4896 u12 12) u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1779,Z6437,Z1779,Z1779⟩,⟨(R u121 Z2542 121),Z7337,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3996 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6867,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,Z7641,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨Z2243,Z7032,Z2243,Z2243⟩,Z3107⟩,⟨⟨Z652,(R (R Z4802 u12 12) u76 76),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5719 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,(R Z7156 u74 74),Z2401,Z2401⟩,Z3458⟩,⟨⟨(R u65 Z853 65),Z4958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z6737 u74 74),Z1827,Z1827⟩,⟨Z2599,Z7416,Z2599,Z2599⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4028 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2057 104),(R Z6898 u74 74),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7714,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4556 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1470 u61 61),Z5546,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2285,(R Z7057 u74 74),Z2285,Z2285⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R Z2451 u127 127),Z7220,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3531⟩,⟨⟨Z958,(R Z4993 u107 107),Z958,Z958⟩,⟨Z1852,Z6761,Z1852,Z1852⟩,⟨Z2644,Z7489,Z2644,Z2644⟩,Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28868 ok28868)
