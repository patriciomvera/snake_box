import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s22829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691617308) (lf 90117) (lf 90117)) (node (lf 15637815461) (lf 747680004065902600) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 7674728336952530599984) (lf 44535120453641) (lf 44535120453641)) (lf 3227907)) (node (node (lf 1206980094371930122) (lf 105564659695680) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 999907975236206600) (lf 1466419) (lf 1466419)) (lf 14698569875) (lf 3391803)) (node (node (lf 3557007381) (lf 8486367065097252634678) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 8559964871516177481748) (lf 106115288719541) (lf 106115288719541)) (lf 128108474179749) (lf 3219847)) (node (node (lf 12819095703) (lf 9371981922920320254016) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 1044936278686892054) (lf 106115691421881) (lf 106115691421881)) (lf 1144045712428351662) (lf 125356539822091))) (node (node (node (lf 1597575) (lf 125356808290332) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 855768595756695560) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 7305793463174249873470) (lf 14698520779) (lf 14698520779)) (lf 3260685)) (node (node (lf 1433745) (lf 13691617400) (lf 1433745) (lf 1433745)) (node (lf 6863008549520194945170) (lf 7010429357724455305228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558297154224275482) (lf 3211591)) (node (node (lf 2214780949) (lf 1035953270835429430) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844221098) (lf 8191075026037589147668) (lf 855787295844221098) (lf 855787295844221098)) (lf 131407277777123) (lf 9060286492)) (node (node (lf 6644097059) (lf 126457528238166) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595480224) (lf 828755800259641370) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023651) (lf 1144016568389681163))) (node (node (node (lf 2483200005) (lf 13691191324) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580074636) (lf 999887084514967560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 8191291226307494019142) (lf 6376005711) (lf 6376005711)) (lf 3293467)) (node (node (lf 5435957261) (lf 864790089333997620) (lf 5435957261) (lf 5435957261)) (node (lf 846777897163571348) (lf 828750301761896460) (lf 846777897163571348) (lf 846777897163571348)) (lf 12913288357382577635358) (lf 3424599)) (node (node (lf 837756402512576650) (lf 125356808405050) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956079) (lf 8191246162823429537812) (lf 69823350956079) (lf 69823350956079)) (lf 8781695141208057757862) (lf 11543830600)) (node (node (lf 12148121765) (lf 1144040757645852758) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 8560145022098342395936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7986667575) (lf 139647037456456))) (node (node (node (lf 1630343) (lf 837769597792239670) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 114361557975048) (lf 12819226795) (lf 12819226795)) (lf 16040714439) (lf 3260711)) (node (node (lf 1812111379) (lf 1026940573888233524) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 1044936278015803404) (lf 135802505339063) (lf 135802505339063)) (lf 1712289) (lf 3285391)) (node (node (lf 2214846487) (lf 1144016568390189114) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866551) (lf 6125039690877872898070) (lf 140200551866551) (lf 140200551866551)) (lf 15973761194) (lf 98965106901044)) (node (node (lf 88859811120685952352403462) (lf 720657306387382280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 909828290939273254) (lf 56630687899719) (lf 56630687899719)) (lf 141304358953199) (lf 119854821228555)))) (node (node (node (node (lf 548875) (lf 126455380754460) (lf 548875) (lf 548875)) (node (lf 1044936280432230564) (lf 855766396733407240) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 1044939579503476798) (lf 57729259970569) (lf 57729259970569)) (lf 3449251)) (node (node (lf 918813498284261508) (lf 1144019870012129344) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 1044949469739221000) (lf 3557187603) (lf 3557187603)) (lf 1613973) (lf 3211583)) (node (node (lf 98966046916740) (lf 125356539969590) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 7305604288900155785236) (lf 105565532897460) (lf 105565532897460)) (lf 127558718357668) (lf 3408255)) (node (node (lf 1318945) (lf 126457528238152) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 8191237156723686408214) (lf 106115691389089) (lf 106115691389089)) (lf 7449944145) (lf 1144014369970962486))) (node (node (node (lf 1335443) (lf 112163071459356) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 999883785980035080) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 8191246185913173721150) (lf 114912724082885) (lf 114912724082885)) (lf 3244303)) (node (node (lf 1695883) (lf 139649520484438) (lf 1695883) (lf 1695883)) (node (lf 169328347856916) (lf 7674512144379207122956) (lf 169328347856916) (lf 169328347856916)) (lf 122610245066955) (lf 3342663)) (node (node (lf 153933775552532) (lf 9371981917422762115126) (lf 153933775552532) (lf 153933775552532)) (node (lf 855786745484361882) (lf 828753600833699860) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407277777063) (lf 9060679708)) (node (node (lf 15235063971) (lf 15302492280) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 891813891624452122) (lf 5033730115) (lf 5033730115)) (lf 1859763) (lf 125357210992651))) (node (node (node (lf 13221601413) (lf 125358956036124) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 101166210138120) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8560226109981379395658) (lf 7449731147) (lf 7449731147)) (lf 3440925)) (node (node (lf 3288604689) (lf 864790092555223092) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 6272640659568023879692) (lf 1499191) (lf 1499191)) (lf 14967070927) (lf 3440987)) (node (node (lf 8043618172539877081226) (lf 125358017298490) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251522628260181950494) (lf 8191291198819703324692) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1908841) (lf 11543863382)) (node (node (lf 15369412773) (lf 126459138998374) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 8560172043696106668064) (lf 125907840311491) (lf 125907840311491)) (lf 139654554501302) (lf 13691191307))) (node (node (node (lf 1138699) (lf 981884785868357686) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 882809985133166600) (lf 16040583343) (lf 16040583343)) (lf 5436416017) (lf 3178801)) (node (node (lf 5570224147) (lf 1144039661758300212) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 8560199054298754662412) (lf 105015642841255) (lf 105015642841255)) (lf 6913024067) (lf 3359091)) (node (node (lf 4228112411) (lf 1144019866924679232) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833759) (lf 7231844335302459260950) (lf 140200551833759) (lf 140200551833759)) (lf 1957999) (lf 1035926877187244043)) (node (node (lf 12282355879) (lf 101165002031112) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768226848774) (lf 1071957877524906022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 140204310257855) (lf 15301927032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698294948) (lf 936831191234035720) (lf 127555698294948) (lf 127555698294948)) (node (lf 12101532530700077006856) (lf 1044942878038360132) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3383707)) (node (node (lf 385041) (lf 15302230088) (lf 385041) (lf 385041)) (node (lf 12550840499) (lf 5534689831825006821388) (lf 12550840499) (lf 12550840499)) (lf 65427317907527) (lf 3350935)) (node (node (lf 3691241495) (lf 125358017265718) (lf 3691241495) (lf 3691241495)) (node (lf 1414164371814629402) (lf 6051252713483388846100) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 57731273252903) (lf 105562176487435)) (node (node (lf 10625612834976808796176) (lf 125358956036168) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557171377) (lf 6125039693076896153626) (lf 106115557171377) (lf 106115557171377)) (lf 7047094321) (lf 102263641784378))) (node (node (node (lf 1089541) (lf 5771952156) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 747685501624123400) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362968260804) (lf 8560226103384309628990) (lf 114362968260804) (lf 114362968260804)) (lf 3227927)) (node (node (lf 1433759) (lf 15302230136) (lf 1433759) (lf 1433759)) (node (lf 103915996995749) (lf 5903633720499123699724) (lf 103915996995749) (lf 103915996995749)) (lf 122060489179290) (lf 3260747)) (node (node (lf 50031738724379) (lf 864793388808405050) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 7674638249566820237332) (lf 12953559221) (lf 12953559221)) (lf 131407143526567) (lf 98967589650443)) (node (node (lf 8338730055520019054755) (lf 139651667968120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644359235) (lf 8781541976481743814682) (lf 6644359235) (lf 6644359235)) (lf 8121147495) (lf 1144019867529101376))) (node (node (node (lf 882795696851353733) (lf 139653278580764) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228243495) (lf 1044926379994693640) (lf 4228243495) (lf 4228243495)) (lf 14027448523) (lf 3244321)) (node (node (lf 11879456909) (lf 98964100153396) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 8560036924712169029644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 17114587295) (lf 3211615)) (node (node (lf 18143888187405) (lf 125356808519738) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 6125012669280108625942) (lf 140200686117051) (lf 140200686117051)) (lf 8121032777) (lf 126455380754443)) (node (node (lf 125905692565637) (lf 666609712007053320) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 8560226086891635212320) (lf 125907840311429) (lf 125907840311429)) (lf 25233924200) (lf 126450683002891))) (node (node (node (lf 614411) (lf 864793394579767354) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 1044939574134423560) (lf 11879702701) (lf 11879702701)) (lf 114912791199888) (lf 3424565)) (node (node (lf 14161191059) (lf 837769592020877366) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 6124994653782087483412) (lf 135802505322647) (lf 135802505322647)) (lf 15369789603) (lf 3375481)) (node (node (lf 6375858207) (lf 112163071918144) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751483038) (lf 8560009908611962896406) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13503584176538181550126) (lf 1144013269854748683)) (node (node (lf 8486322024707295297670) (lf 909808493555515400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 891813892698193962) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153061708849987774) (lf 139653278580747)))) (node (node (node (node (lf 1335429) (lf 100063611633692) (lf 1335429) (lf 1335429)) (node (lf 1342104577880973322) (lf 720660604922314760) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12175256455500754599946) (lf 1044949475108126800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3326217)) (node (node (lf 81605370723245044590002182) (lf 13691617366) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 6124985642184786214924) (lf 12282388643) (lf 12282388643)) (lf 12618104422856248672278) (lf 3522881)) (node (node (lf 86871553228934) (lf 1035927976699150390) (lf 86871553228934) (lf 86871553228934)) (node (lf 105016045559963) (lf 7010483405318030360596) (lf 105016045559963) (lf 105016045559963)) (lf 65427854647335) (lf 9060679691)) (node (node (lf 2617548835) (lf 139653278580808) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 7305631313796454940698) (lf 141300197630113) (lf 141300197630113)) (lf 811091) (lf 125356808953914))) (node (node (node (lf 4630585349) (lf 8053653532) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123812) (lf 882793492458504200) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114362968211596) (lf 8560181070686570725444) (lf 114362968211596) (lf 114362968211596)) (lf 3162395)) (node (node (lf 1187857) (lf 1026920782678638644) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 7010456379322219577356) (lf 103916265447573) (lf 103916265447573)) (lf 69825364451415) (lf 3244369)) (node (node (lf 85232590957989897410068490) (lf 864793391090106426) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1044936278552674324) (lf 1564735) (lf 1564735)) (lf 131407143297191) (lf 102266124582923)) (node (node (lf 11611185315) (lf 126459138850902) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 855785095008075808) (lf 14161600707) (lf 14161600707)) (lf 8523800663) (lf 15301959752))) (node (node (node (lf 319495) (lf 112162267037748) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 891809487940616200) (lf 11879702695) (lf 11879702695)) (lf 13893198023) (lf 3227941)) (node (node (lf 14027202705) (lf 112162266611764) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 8560054939110678544396) (lf 101717107957927) (lf 101717107957927)) (lf 2105567) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 125356808798266) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117039) (lf 7305604289999667413014) (lf 140200686117039) (lf 140200686117039)) (lf 16040878251) (lf 819754091852234763)) (node (node (lf 10846928735012479320070) (lf 765688905285599240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 828755801064947750) (lf 47833655337027) (lf 47833655337027)) (lf 69826438225983) (lf 139646433148939))) (node (node (node (lf 1663115) (lf 102266125090874) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 999906875724562440) (lf 11879686289) (lf 11879686289)) (lf 1794259) (lf 3408183)) (node (node (lf 12013756563) (lf 864791188845625398) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7231799298206673846292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859779) (lf 3473785)) (node (node (lf 14966595743) (lf 1026940574693539904) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 855785094336987158) (lf 35738356162593) (lf 35738356162593)) (lf 17114718415) (lf 100064886849590)) (node (node (lf 12416589991) (lf 1071938082556772360) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 8560145027595900534826) (lf 44535120453701) (lf 44535120453701)) (lf 17249067201) (lf 1144040757645852683))))) (node (node (node (node (node (lf 286725) (lf 11543429148) (lf 286725) (lf 286725)) (node (lf 15637880997) (lf 765694402843820040) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 882809992917844030) (lf 57729259986953) (lf 57729259986953)) (lf 3252619)) (node (node (lf 112711552868493) (lf 125357211877440) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1044943972181000200) (lf 3691421747) (lf 3691421747)) (lf 1728709) (lf 3440955)) (node (node (lf 3556941829) (lf 864791192066850870) (lf 3556941829) (lf 3556941829)) (node (lf 12416639157) (lf 6493947549655459119124) (lf 12416639157) (lf 12416639157)) (lf 127558718603460) (lf 3416479)) (node (node (lf 14966579351) (lf 1144019866925072448) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 1071957876451164182) (lf 106115691421873) (lf 106115691421873)) (lf 909417) (lf 1035927978913873974))) (node (node (node (lf 1204363) (lf 102262634922012) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 891797393312530440) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 7674728344649111994430) (lf 14698537163) (lf 14698537163)) (lf 3326221)) (node (node (lf 1695889) (lf 139651668344958) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 1558297154224209946) (lf 3227975)) (node (node (lf 1543675913) (lf 125356540362806) (lf 1543675913) (lf 1543675913)) (node (lf 855787295844221082) (lf 8560009907512451268628) (lf 855787295844221082) (lf 855787295844221082)) (lf 128108608643271) (lf 9060401180)) (node (node (lf 11208532131) (lf 13691191382) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 7453250302382673575962) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023635) (lf 105562176553024))) (node (node (node (lf 4630814725) (lf 139651667968028) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1044923081459761160) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8560226107782356140102) (lf 7449747535) (lf 7449747535)) (lf 3326235)) (node (node (lf 2214731785) (lf 918839889179967540) (lf 2214731785) (lf 2214731785)) (node (lf 828761849185206420) (lf 7010483400919983849484) (lf 828761849185206420) (lf 828761849185206420)) (lf 12913288357382577569822) (lf 3490135)) (node (node (lf 981871590588432522) (lf 102262635036730) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705591) (lf 8560181044298291658772) (lf 69823216705591) (lf 69823216705591)) (lf 9076843046387410583718) (lf 11543314443)) (node (node (lf 11611185285) (lf 139646433427542) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 7305793446681575456800) (lf 1613893) (lf 1613893)) (lf 17114783975) (lf 13691314262))) (node (node (node (lf 4899020805) (lf 864791195556511798) (lf 4899020805) (lf 4899020805)) (node (lf 16040452267) (lf 122058139484168) (lf 16040452267) (lf 16040452267)) (lf 16040845519) (lf 3309863)) (node (node (lf 5570207763) (lf 981883682867068980) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 7453376395475658784780) (lf 101717107859607) (lf 101717107859607)) (lf 2105505) (lf 3309935)) (node (node (lf 4228128799) (lf 981890277923422272) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866543) (lf 6493974572352735019030) (lf 140200551866543) (lf 140200551866543)) (lf 15973564586) (lf 98961818288139)) (node (node (lf 11745419427) (lf 738671705165299720) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883331) (lf 936849888703545382) (lf 56630687883331) (lf 56630687883331)) (lf 141304358887615) (lf 119856096542810)))) (node (node (node (node (lf 286739) (lf 11543707676) (lf 286739) (lf 286739)) (node (lf 127555161342116) (lf 882787994900283400) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874249) (lf 1071961177267748926) (lf 57729796874249) (lf 57729796874249)) (lf 3482023)) (node (node (lf 918828891648401546) (lf 13691617352) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959873587) (lf 1044957166320730120) (lf 3959873587) (lf 3959873587)) (lf 14094467220) (lf 3244351)) (node (node (lf 1237015) (lf 1035927976699035702) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7674539170375017906196) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 3441023)) (node (node (lf 2214846493) (lf 13691191368) (lf 2214846493) (lf 2214846493)) (node (lf 106115691323553) (lf 7674737329858134196246) (lf 106115691323553) (lf 106115691323553)) (lf 7449944113) (lf 864793387331960843))) (node (node (node (lf 1597587) (lf 105558888153116) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 1044919782924828680) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 8560181067388035842110) (lf 114912724082829) (lf 114912724082829)) (lf 3260687)) (node (node (lf 1302663) (lf 125358956707930) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 8191020978444014092300) (lf 169328347742228) (lf 169328347742228)) (lf 122610245001371) (lf 3457353)) (node (node (lf 153933775552520) (lf 1144014369366933558) (lf 153933775552520) (lf 153933775552520)) (node (lf 12953559227) (lf 7674593213570546450452) (lf 12953559227) (lf 12953559227)) (lf 135805324288199) (lf 8053293067)) (node (node (lf 11476983971) (lf 139653279219838) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 936849887898239002) (lf 5570601027) (lf 5570601027)) (lf 1728691) (lf 105562176946240))) (node (node (node (lf 11074183301) (lf 119854821228572) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 882796790993436680) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8560289163674697580624) (lf 6375989319) (lf 6375989319)) (lf 3490077)) (node (node (lf 5436088337) (lf 112162266218548) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 828753600296828940) (lf 30239992635415) (lf 30239992635415)) (lf 17114587355) (lf 3490139)) (node (node (lf 18143888236565) (lf 1035940076964331578) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 8560226080294565445652) (lf 106115691405495) (lf 106115691405495)) (lf 8121032807) (lf 119858310889483)) (node (node (lf 15369281669) (lf 1144040764491153510) (lf 15369281669) (lf 15369281669)) (node (lf 15369543875) (lf 7674737335355692335136) (lf 15369543875) (lf 15369543875)) (lf 206716307161192) (lf 119855827861590))) (node (node (node (lf 106507) (lf 125356540788790) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 891817184522125320) (lf 1450033) (lf 1450033)) (lf 1513254010252492816) (lf 3211569)) (node (node (lf 10134659219) (lf 1035926878395613236) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8781695091172493295628) (lf 105015642841239) (lf 105015642841239)) (lf 15504023779) (lf 3391859)) (node (node (lf 6375596059) (lf 112163071639616) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 7305631311597431685142) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8523735143) (lf 98965107179572)) (node (node (lf 15503581351) (lf 855765297221763080) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 8560145025396877279270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773386943) (lf 15301804043)))) (node (node (node (node (lf 1106053) (lf 864791188308672540) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 999881586956746760) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 936857586492899398) (lf 1663051) (lf 1663051)) (lf 3178761)) (node (node (lf 647185) (lf 126455380754504) (lf 647185) (lf 647185)) (node (lf 12148170915) (lf 5682263784414951669772) (lf 12148170915) (lf 12148170915)) (lf 52232641372183) (lf 3375425)) (node (node (lf 5838921751) (lf 112162400829494) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814563866) (lf 6125039689778361270292) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 61029808365607) (lf 9060286475)) (node (node (lf 12953329823) (lf 119854821228616) (lf 12953329823) (lf 12953329823)) (node (lf 106115557171361) (lf 6272613645666841002010) (lf 106115557171361) (lf 106115557171361)) (lf 1657385142991847472) (lf 102260353220619))) (node (node (node (lf 872488965) (lf 119852807815196) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 792721498568917000) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 8781587032269226901566) (lf 936861435992506508) (lf 936861435992506508)) (lf 3277079)) (node (node (lf 1695903) (lf 139653278957694) (lf 1695903) (lf 1695903)) (node (lf 103915996995733) (lf 6125012663782550487052) (lf 103915996995733) (lf 103915996995733)) (lf 120410617757850) (lf 3342667)) (node (node (lf 50031738740763) (lf 8043645209526441345082) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 8781442893991406600212) (lf 12953559213) (lf 12953559213)) (lf 127008828350631) (lf 98967590363188)) (node (node (lf 1351717) (lf 125358956036182) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8781587012478017601562) (lf 13356277955) (lf 13356277955)) (lf 8121147479) (lf 1144019866924613643))) (node (node (node (lf 1105927) (lf 126451891093532) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 101166478606344) (lf 7449468967) (lf 7449468967)) (lf 14027448519) (lf 3277089)) (node (node (lf 14026940557) (lf 1144013269854912564) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8781397853597086302220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140202699612319) (lf 3277151)) (node (node (lf 10477894764999764770828) (lf 102262635151418) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691372719) (lf 6272586621870053474326) (lf 106115691372719) (lf 106115691372719)) (lf 15638257893) (lf 11543830648)) (node (node (lf 8412526040113556504708) (lf 675616911396012040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 7453250307880231714852) (lf 15369543813) (lf 15369543813)) (lf 2105533) (lf 9060679766))) (node (node (node (lf 1155211) (lf 102266124697658) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1071961172301299720) (lf 106114751783085) (lf 106114751783085)) (lf 1728595) (lf 3506485)) (node (node (lf 10403111059) (lf 1026922981836144694) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 6493929535256949604372) (lf 135801968320663) (lf 135801968320663)) (lf 1892579) (lf 3408249)) (node (node (lf 10805829787) (lf 125357211172928) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588483047582) (lf 828753600967917590) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114718439) (lf 837769590141796363)) (node (node (lf 11879637157) (lf 936830091722391560) (lf 11879637157) (lf 11879637157)) (node (lf 126457193447558) (lf 936849888971980842) (lf 126457193447558) (lf 126457193447558)) (lf 1153061708313116862) (lf 126452897874022)))) (node (node (node (node (lf 1597573) (lf 1144014369366392860) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 747682203089190920) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 1071971072872398928) (lf 13893214411) (lf 13893214411)) (lf 3178765)) (node (node (lf 1187979) (lf 119860459044954) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 6272559594774731063308) (lf 12282388627) (lf 12282388627)) (lf 12618104419007622332438) (lf 3547567)) (node (node (lf 100065692762246) (lf 1144014369366655030) (lf 100065692762246) (lf 100065692762246)) (node (lf 103916399583387) (lf 7231844334202947633172) (lf 103916399583387) (lf 103916399583387)) (lf 108203214782563847118798918) (lf 139647037456395)) (node (node (lf 2885984291) (lf 126451891093576) (lf 2885984291) (lf 2885984291)) (node (lf 7121298999747529801888) (lf 7453205266386399789082) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 811059) (lf 1035930175722176523))) (node (node (node (lf 1409392645) (lf 139646433034268) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 891800691847462920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 8191291225207982391364) (lf 1695823) (lf 1695823)) (lf 3195163)) (node (node (lf 1140957193) (lf 819754096281436212) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 7305604284502109274124) (lf 101716973625493) (lf 101716973625493)) (lf 69825364418639) (lf 3342673)) (node (node (lf 120407194820755) (lf 9371810782835944980538) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244535) (lf 8560145015501272629268) (lf 35738356244535) (lf 35738356244535)) (lf 135805189808295) (lf 102266125246522)) (node (node (lf 12148056227) (lf 15301804118) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 882806692772347936) (lf 15235342531) (lf 15235342531)) (lf 8523800631) (lf 126452897726536))) (node (node (node (lf 581639) (lf 981883686356729908) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 104465953177608) (lf 12819243183) (lf 12819243183)) (lf 14966972619) (lf 3162407)) (node (node (lf 936845490254913676) (lf 1144026467618766900) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107957911) (lf 828759097855049740) (lf 101717107957911) (lf 101717107957911)) (lf 1826977) (lf 3359079)) (node (node (lf 1279039888305586188) (lf 1144039662160953402) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117023) (lf 7453178242589612261398) (lf 140200686117023) (lf 140200686117023)) (lf 16040681643) (lf 837768490630152203)) (node (node (lf 10847144907794593103878) (lf 101164465094664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 855785095410728998) (lf 56629748359235) (lf 56629748359235)) (lf 1720444884563640414) (lf 125358956036107))) (node (node (node (lf 1155085) (lf 1144016571477246010) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 1044942872669356040) (lf 106114751766673) (lf 106114751766673)) (lf 1728707) (lf 3424567)) (node (node (lf 14161240211) (lf 864791189785149494) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 7305586274501646270484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859747) (lf 3506553)) (node (node (lf 10671579287) (lf 125357211451456) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 882806692101259286) (lf 175926223028272) (lf 175926223028272)) (lf 17114718383) (lf 112162400288779)) (node (node (lf 15637815463) (lf 693636807732150280) (lf 15637815463) (lf 15637815463)) (node (lf 57729259987013) (lf 855785096081817648) (lf 57729259987013) (lf 57729259987013)) (lf 2105537) (lf 100067101294620))))) (node (node (node (node (node (lf 548869) (lf 119858310889500) (lf 548869) (lf 548869)) (node (lf 15637881009) (lf 792716001010696200) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874309) (lf 891817192172601406) (lf 57729796874309) (lf 57729796874309)) (lf 3293443)) (node (node (lf 112711552835717) (lf 1035933478955040832) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1071965570347876360) (lf 3959857203) (lf 3959857203)) (lf 1728661) (lf 3506491)) (node (node (lf 12147925139) (lf 9371810780636921724982) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 828747003763834900) (lf 12953526455) (lf 12953526455)) (lf 127558718603428) (lf 3359103)) (node (node (lf 14966841503) (lf 13690912840) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421857) (lf 7305793441184017317910) (lf 106115691421857) (lf 106115691421857)) (lf 909393) (lf 100064618807350))) (node (node (node (lf 1335435) (lf 1144016568389681180) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 909811792090447880) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 8560172060188781084734) (lf 14698504387) (lf 14698504387)) (lf 3162383)) (node (node (lf 1302667) (lf 15302230102) (lf 1302667) (lf 1302667)) (node (lf 29140480991253) (lf 7305577262904345001996) (lf 29140480991253) (lf 29140480991253)) (lf 1558295504352788506) (lf 3260743)) (node (node (lf 2214780937) (lf 1144039661892517942) (lf 2214780937) (lf 2214780937)) (node (lf 855787295844155546) (lf 7674584206371291693076) (lf 855787295844155546) (lf 855787295844155546)) (lf 135805726957799) (lf 15301959708)) (node (node (lf 11476967587) (lf 139651667968086) (lf 11476967587) (lf 11476967587)) (node (lf 9445602263833815416992) (lf 828759098794573850) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023603) (lf 112163071459339))) (node (node (node (lf 10000375941) (lf 15301525532) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 891802890870751240) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8560289158177139441734) (lf 5302214727) (lf 5302214727)) (lf 3375389)) (node (node (lf 3288473609) (lf 864790090273521716) (lf 3288473609) (lf 3288473609)) (node (lf 846776247694688404) (lf 7305631306099873546252) (lf 846776247694688404) (lf 846776247694688404)) (lf 12913288357382309134366) (lf 3359067)) (node (node (lf 981886983952621706) (lf 1144016568389795898) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96111964126363120197550110) (lf 8781541973183208931348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9076870068535266164902) (lf 13691617415)) (node (node (lf 15369347237) (lf 125358956281946) (lf 15369347237) (lf 15369347237)) (node (lf 1459205866317692932) (lf 7674728328156437577760) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 17114783927) (lf 15302492299))) (node (node (node (lf 4899086345) (lf 100067101442102) (lf 4899086345) (lf 4899086345)) (node (lf 12819226791) (lf 127555697704968) (lf 12819226791) (lf 12819226791)) (lf 1712209) (lf 3162411)) (node (node (lf 1812127763) (lf 1035953270701211700) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 8560181039900245147660) (lf 135802102669479) (lf 135802102669479)) (lf 140752388227232) (lf 3457393)) (node (node (lf 6375612447) (lf 125357211058240) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866527) (lf 828750302432985110) (lf 140200551866527) (lf 140200551866527)) (lf 15168258218) (lf 981883683873701940)) (node (node (lf 12282290339) (lf 747678904554258440) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 999900283486847014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140204310388959) (lf 126459138850827)))) (node (node (node (node (lf 548883) (lf 139649520484380) (lf 548883) (lf 548883)) (node (lf 127555698213028) (lf 891795194289242120) (lf 127555698213028) (lf 127555698213028)) (node (lf 12101532530700077023300) (lf 891820490707484740) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3514795)) (node (node (lf 918828891447050372) (lf 11543429192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691405347) (lf 1071978764487606280) (lf 3691405347) (lf 3691405347)) (lf 52232641470535) (lf 3277119)) (node (node (lf 3691175955) (lf 100063611781174) (lf 3691175955) (lf 3691175955)) (node (lf 34638576050203) (lf 8191048004439824875540) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616135) (lf 3506559)) (node (node (lf 4362346525) (lf 15301525576) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744817) (lf 8191246163922941165590) (lf 141300197744817) (lf 141300197744817)) (lf 7449747505) (lf 102263641669690))) (node (node (node (lf 1597603) (lf 125357210992668) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1071941381091704840) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 8781541996272953114686) (lf 112713566560397) (lf 112713566560397)) (lf 3293455)) (node (node (lf 1433735) (lf 119858311135322) (lf 1433735) (lf 1433735)) (node (lf 103916265447603) (lf 8559955859918876213260) (lf 103916265447603) (lf 103916265447603)) (lf 122060489244874) (lf 3162443)) (node (node (lf 153933775536136) (lf 864793387868880954) (lf 153933775536136) (lf 153933775536136)) (node (lf 12685107381) (lf 8781397857995132813332) (lf 12685107381) (lf 12685107381)) (lf 128108608413863) (lf 9329115164)) (node (node (lf 12013887651) (lf 126457528385638) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1044936278955327514) (lf 5033746499) (lf 5033746499)) (lf 135255098540210) (lf 105561169854475))) (node (node (node (lf 13221666949) (lf 126459138850844) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 891803990382395400) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 8781695128555888640080) (lf 7449731143) (lf 7449731143)) (lf 3178785)) (node (node (lf 5436219409) (lf 125356405751860) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7305658327697637818380) (lf 34638307581975) (lf 34638307581975)) (lf 14967070879) (lf 3539291)) (node (node (lf 18143888236557) (lf 112162669264954) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 8781650059574266019860) (lf 106115691405487) (lf 106115691405487)) (lf 7047274569) (lf 119858311290970)) (node (node (lf 99517413499013) (lf 139653278580856) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 8191246169420499304480) (lf 15369609413) (lf 15369609413)) (lf 206716307161192) (lf 15301959766))) (node (node (node (lf 221195) (lf 100067101835318) (lf 221195) (lf 221195)) (node (lf 4362477585) (lf 936853181466918920) (lf 4362477585) (lf 4362477585)) (lf 14027448525) (lf 3375413)) (node (node (lf 10403094675) (lf 1144013269855305780) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 5903633724897170210836) (lf 105015642742935) (lf 105015642742935)) (lf 1876195) (lf 3539315)) (node (node (lf 4228112407) (lf 125358017347648) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751548590) (lf 7674566193072293806102) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 8523735119) (lf 98965375615028)) (node (node (lf 15503646887) (lf 882786895388639240) (lf 15503646887) (lf 15503646887)) (node (lf 127007486173379) (lf 7674728331454972461094) (lf 127007486173379) (lf 127007486173379)) (lf 1153061708850118878) (lf 15301959800)))) (node (node (node (node (lf 1138821) (lf 100060390408220) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 1044917583901540360) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486230763019452426) (lf 1044943977549987910) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3227913)) (node (node (lf 647199) (lf 11543707720) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 5903624713299868942348) (lf 12148170899) (lf 12148170899)) (lf 65426780905495) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 981884780365398070) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 6493974571253223391252) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 56631493189671) (lf 9060401163)) (node (node (lf 12953329809) (lf 126459138850888) (lf 12953329809) (lf 12953329809)) (node (lf 106115557105825) (lf 828750302701420570) (lf 106115557105825) (lf 106115557105825)) (lf 974947) (lf 981886982408585274))) (node (node (node (lf 1409359877) (lf 15301410844) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 101165807435784) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362968260748) (lf 7674737355146901635140) (lf 114362968260748) (lf 114362968260748)) (lf 3326231)) (node (node (lf 1695919) (lf 126455380901990) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 6272586616372495335436) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 3178833)) (node (node (lf 85232590831888008332066826) (lf 1026926280639512634) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 891813891221798932) (lf 12685058221) (lf 12685058221)) (lf 135805726941383) (lf 100067101294603)) (node (node (lf 1315079680977813508) (lf 1035947767908483158) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13624713411) (lf 8781650062872800903194) (lf 13624713411) (lf 13624713411)) (lf 8121147447) (lf 9060401224))) (node (node (node (lf 73735) (lf 139646433427484) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 891806189405683720) (lf 7449600047) (lf 7449600047)) (lf 14966989007) (lf 3326241)) (node (node (lf 11879587985) (lf 125358017249332) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 828755799320117260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1144036915530023070) (lf 3318163)) (node (node (lf 1279039888305635348) (lf 1144016568389910586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691372703) (lf 828747003898052630) (lf 106115691372703) (lf 106115691372703)) (lf 15638249700) (lf 11543707659)) (node (node (lf 1368103) (lf 693631310173929480) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1044936279626416164) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2097340) (lf 8053768203))) (node (node (node (lf 1269899) (lf 112162669690938) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 891820483057057800) (lf 12953460911) (lf 12953460911)) (lf 6107619411) (lf 3522869)) (node (node (lf 12013723795) (lf 8486340043499488362550) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 828744804740546580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504007363) (lf 3424633)) (node (node (lf 10805829783) (lf 105561170034752) (lf 10805829783) (lf 10805829783)) (node (lf 9371806279240076607646) (lf 7453250300183650320406) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16040911055) (lf 864791188308672523)) (node (node (lf 12416508069) (lf 999880487445102600) (lf 12416508069) (lf 12416508069)) (node (lf 126457663250566) (lf 999900283755282474) (lf 126457663250566) (lf 126457663250566)) (lf 1148553160883421374) (lf 126451891093515)))) (node (node (node (node (lf 1204359) (lf 864793387331960860) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 765696601867108360) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 1044957171689521246) (lf 120410282221763) (lf 120410282221763)) (lf 3195149)) (node (node (lf 1187975) (lf 15302492332) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 6493920523659648335884) (lf 12550824099) (lf 12550824099)) (lf 1794139) (lf 3342661)) (node (node (lf 100066162565254) (lf 1026940574022451254) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911276699) (lf 7305631310497920057364) (lf 105015911276699) (lf 105015911276699)) (lf 108203214782563847118798886) (lf 11543863324)) (node (node (lf 2886000675) (lf 1144040757645852744) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 828753601236353050) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 679987) (lf 102263642062906))) (node (node (node (lf 2483134469) (lf 15302492188) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123788) (lf 909815090625380360) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 8560226106682844512324) (lf 5436465227) (lf 5436465227)) (lf 3244315)) (node (node (lf 2214731789) (lf 918836590645035060) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 7453178237092054122508) (lf 103915996881045) (lf 103915996881045)) (lf 69825364418591) (lf 3359063)) (node (node (lf 120409073901723) (lf 112162668871738) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 7305793440084505690132) (lf 69823350956091) (lf 69823350956091)) (lf 9076870068535266394310) (lf 105564659515403)) (node (node (lf 15369281699) (lf 139653278580822) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 891813892027105312) (lf 14161633475) (lf 14161633475)) (lf 7986798679) (lf 9060679752))) (node (node (node (lf 1237127) (lf 125356406571060) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 107764488110088) (lf 16040468655) (lf 16040468655)) (lf 16040714443) (lf 3211559)) (node (node (lf 1204243) (lf 125356405866548) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 891813890684928012) (lf 105015777091751) (lf 105015777091751)) (lf 14966988961) (lf 3457383)) (node (node (lf 1302559) (lf 1035930176930496570) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 8781343815899115896854) (lf 105015911309487) (lf 105015911309487)) (lf 15235375275) (lf 864790088797028363)) (node (node (lf 10847144912192639614982) (lf 675621309442588680) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 882806693175001126) (lf 47834058006599) (lf 47834058006599)) (lf 1720444884563640382) (lf 1035947767908483083))) (node (node (node (lf 9887580933094851559428) (lf 105564659580992) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 909835981346619400) (lf 12953460881) (lf 12953460881)) (lf 1728659) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 8043645207327418089526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7674521155976508391444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 128108474425509) (lf 3539321)) (node (node (lf 12819095707) (lf 1144039662563606592) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 891813891356016662) (lf 175926223028256) (lf 175926223028256)) (lf 140203773452495) (lf 100064618528822)) (node (node (lf 15637880999) (lf 720658405899026440) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 936849889374634032) (lf 40136939708425) (lf 40136939708425)) (lf 3187075) (lf 102266124582940))))) (node (node (node (node (node (lf 286731) (lf 15302230044) (lf 286731) (lf 286731)) (node (lf 101166882275492) (lf 101165136265224) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120437257) (lf 936853188446388286) (lf 44535120437257) (lf 44535120437257)) (lf 3318163)) (node (node (lf 774698310208405636) (lf 105564659974208) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187619) (lf 999913472794427400) (lf 3557187619) (lf 3557187619)) (lf 14161584277) (lf 3522875)) (node (node (lf 12147925125) (lf 112162400436278) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 7010456383720266088468) (lf 12953526453) (lf 12953526453)) (lf 125909249589412) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 15302492232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389105) (lf 7674728322658879438870) (lf 106115691389105) (lf 106115691389105)) (lf 909361) (lf 100064887242806))) (node (node (node (lf 1597579) (lf 105557948629020) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 936833390257324040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 7674737351848366751806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211535)) (node (node (lf 1433739) (lf 11543707734) (lf 1433739) (lf 1433739)) (node (lf 169328347856932) (lf 7453151215494289850380) (lf 169328347856932) (lf 169328347856932)) (lf 12765570287405265141786) (lf 3293511)) (node (node (lf 2214764553) (lf 1035927977907241014) (lf 2214764553) (lf 2214764553)) (node (lf 846779546229620890) (lf 8781388850795878055956) (lf 846779546229620890) (lf 846779546229620890)) (lf 131407277777095) (lf 126450682527755)) (node (node (lf 12013838499) (lf 119860458618970) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 855785094605422618) (lf 4765294659) (lf 4765294659)) (lf 1859795) (lf 105562176667712))) (node (node (node (lf 11074117765) (lf 8053768220) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1044925280483049480) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 8781695123058330501190) (lf 6375989323) (lf 6375989323)) (lf 3391773)) (node (node (lf 5435957257) (lf 1026926280236859444) (lf 5435957257) (lf 5435957257)) (node (lf 846777897163456660) (lf 6272631652368769122316) (lf 846777897163456660) (lf 846777897163456660)) (lf 105785658223678075989245982) (lf 3391835)) (node (node (lf 981886983751221386) (lf 112162668986426) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96114251527134608588390430) (lf 7674755343157132083220) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 9076870067985174806694) (lf 11543830614)) (node (node (lf 12148056197) (lf 1035947769116541018) (lf 12148056197) (lf 12148056197)) (node (lf 13758931139) (lf 8191237162221244547104) (lf 13758931139) (lf 13758931139)) (lf 16577781943) (lf 126457528238091))) (node (node (node (lf 9740205138888510980100) (lf 112162401255478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 130854232637448) (lf 16040452263) (lf 16040452263)) (lf 5436465225) (lf 3195179)) (node (node (lf 3422740499) (lf 125356406145076) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 8781541968785162420236) (lf 135802102669463) (lf 135802102669463)) (lf 1859683) (lf 3482023)) (node (node (lf 2080595991) (lf 105561169920064) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833775) (lf 7010483406417541988374) (lf 140200551833775) (lf 140200551833775)) (lf 130857051963562) (lf 125356405587979)) (node (node (lf 15503515811) (lf 792714901499052040) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1044936279760633894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140204310388927) (lf 126459139154022)))) (node (node (node (node (lf 548899) (lf 98964099989532) (lf 548899) (lf 548899)) (node (lf 127555698294950) (lf 909809593067159560) (lf 127555698294950) (lf 127555698294950)) (node (lf 12101532526851584983048) (lf 936856486981271620) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3547567)) (node (node (lf 253969) (lf 119858310889544) (lf 253969) (lf 253969)) (node (lf 12282405043) (lf 1071984262045827080) (lf 12282405043) (lf 12282405043)) (lf 47834326425623) (lf 3309887)) (node (node (lf 5838659603) (lf 1144014369366540342) (lf 5838659603) (lf 5838659603)) (node (lf 1414164371814629418) (lf 8559982885914686996500) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 61029942616103) (lf 3539327)) (node (node (lf 4362346513) (lf 8053768264) (lf 4362346513) (lf 4362346513)) (node (lf 141300197744801) (lf 8781650060673777647638) (lf 141300197744801) (lf 141300197744801)) (lf 860209) (lf 112162668757003))) (node (node (node (lf 7158066364012550996100) (lf 1144019866924613660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 738678302235164680) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 8191291221909447508030) (lf 114912724033677) (lf 114912724033677)) (lf 3326223)) (node (node (lf 1695879) (lf 126459139424358) (lf 1695879) (lf 1695879)) (node (lf 101716973740181) (lf 8781316788803793485836) (lf 101716973740181) (lf 101716973740181)) (lf 122060489244826) (lf 3195211)) (node (node (lf 1269787) (lf 918839889582620730) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 7453250299084138692628) (lf 12685107373) (lf 12685107373)) (lf 131407143526599) (lf 139647037456412)) (node (node (lf 15235113123) (lf 1144040762880540774) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 8191246166121964421146) (lf 5570617411) (lf 5570617411)) (lf 8523817079) (lf 105562445381696))) (node (node (node (lf 13221798021) (lf 15301804060) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 936839987327189000) (lf 4228243499) (lf 4228243499)) (lf 7449862223) (lf 3211553)) (node (node (lf 10805715085) (lf 1035926877187407924) (lf 10805715085) (lf 10805715085)) (node (lf 65424633159703) (lf 7453232280287582666764) (lf 65424633159703) (lf 65424633159703)) (lf 17114587343) (lf 3162463)) (node (node (lf 15944730714125) (lf 1144026468021420090) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 5903651740395191353366) (lf 106115691405471) (lf 106115691405471)) (lf 66527500755017) (lf 15302230027)) (node (node (lf 125906229502117) (lf 1144040757646000230) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931077) (lf 8560181050895361425440) (lf 13758931077) (lf 13758931077)) (lf 25233924214) (lf 126452897726550))) (node (node (node (lf 352267) (lf 1144014372453990454) (lf 352267) (lf 352267)) (node (lf 1369129474381430800) (lf 999903577189629960) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14027432081) (lf 3391797)) (node (node (lf 12013707411) (lf 837769591081353270) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 6051207677487115059220) (lf 135802505322663) (lf 135802505322663)) (lf 15369789635) (lf 3252619)) (node (node (lf 6375596055) (lf 1035940077366984768) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588751548574) (lf 8191075027137100775446) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8523735087) (lf 1144013270459334708)) (node (node (lf 127005875298467) (lf 891794094777597960) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263053914246) (lf 855785095679164458) (lf 113263053914246) (lf 113263053914246)) (lf 1153061708850118846) (lf 139653278580743)))) (node (node (node (node (lf 1204357) (lf 125356539822108) (lf 1204357) (lf 1204357)) (node (lf 1342097980609806346) (lf 1071939182068416520) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1486237360290619402) (lf 1071965575314260038) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3260681)) (node (node (lf 647215) (lf 139649520484424) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 6051198665889813790732) (lf 12550856883) (lf 12550856883)) (lf 12618104422856248672326) (lf 3440961)) (node (node (lf 819742003734659206) (lf 125356540084278) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 828750302298767380) (lf 105016045559979) (lf 105016045559979)) (lf 61029808136231) (lf 126452897726475)) (node (node (lf 105563922088080) (lf 15301804104) (lf 105563922088080) (lf 105563922088080)) (node (lf 141300197695665) (lf 7010483408616565243930) (lf 141300197695665) (lf 141300197695665)) (lf 974899) (lf 125356808290315))) (node (node (node (lf 2483101701) (lf 126450682888220) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 855771894291628040) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713499443340) (lf 8191246189211708604484) (lf 112713499443340) (lf 112713499443340)) (lf 3490073)) (node (node (lf 7600842271574581133446) (lf 139649520484472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916265447589) (lf 828747003226963980) (lf 103916265447589) (lf 103916265447589)) (lf 52232909938767) (lf 3211601)) (node (node (lf 85232590957989897477251082) (lf 8486367067296275890234) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864795044787683500) (lf 936849887495585812) (lf 864795044787683500) (lf 864795044787683500)) (lf 135805726941351) (lf 100067101990966)) (node (node (lf 160531180961796) (lf 1144034160575987798) (lf 160531180961796) (lf 160531180961796)) (node (lf 13624729795) (lf 828753601639006240) (lf 13624729795) (lf 13624729795)) (lf 8523800679) (lf 15301926984))) (node (node (node (lf 188423) (lf 98967589814324) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 101166881308680) (lf 11879702699) (lf 11879702699)) (lf 16040730831) (lf 3195173)) (node (node (lf 14027071633) (lf 1035940076561678388) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 7305676342096147333132) (lf 105015777091763) (lf 105015777091763)) (lf 1827025) (lf 3342687)) (node (node (lf 1279039888305635340) (lf 1035953271103864890) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117047) (lf 7010456384819777716246) (lf 140200686117047) (lf 140200686117047)) (lf 16040878283) (lf 11543863416)) (node (node (lf 56628540137507) (lf 720652908340805640) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 7674728330355460833316) (lf 1630279) (lf 1630279)) (lf 2089087) (lf 139647037456470))) (node (node (node (lf 1400971) (lf 125356809224250) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 936856480001851400) (lf 12953460909) (lf 12953460909)) (lf 5839151171) (lf 3359031)) (node (node (lf 14161207443) (lf 837769594302578742) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7010438369321756573716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007331) (lf 3449251)) (node (node (lf 12819112095) (lf 1144019866924793920) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 828759098526138390) (lf 1581121) (lf 1581121)) (lf 16040911023) (lf 100064618414134)) (node (node (lf 15637733541) (lf 1044916484389896200) (lf 15637733541) (lf 15637733541)) (node (lf 1035941177349128326) (lf 1044936280029069354) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2105599) (lf 126453166309478)))) (node (node (node (node (lf 1335431) (lf 112162668757020) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 101165404733448) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1071984267011932264) (lf 13758980291) (lf 13758980291)) (lf 3244301)) (node (node (lf 1302673) (lf 126457528811622) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 828743704692031500) (lf 12550824083) (lf 12550824083)) (lf 52232909840411) (lf 3162439)) (node (node (lf 819742003734659206) (lf 981884782378696758) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 7674566191972782178324) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118569510) (lf 100064618266652)) (node (node (lf 3422871587) (lf 139646433427528) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545760) (lf 8191102050933888303130) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1666396739890462770) (lf 102263910498362))) (node (node (node (lf 4630618117) (lf 126457528238108) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 936836688792256520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 8560289157077627813956) (lf 5436465223) (lf 5436465223)) (lf 3277083)) (node (node (lf 3288473613) (lf 837768494790950964) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571364) (lf 8781343810401557757964) (lf 846777897163571364) (lf 846777897163571364)) (lf 12913148743045081579550) (lf 3408215)) (node (node (lf 120409073868947) (lf 981886979388538938) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 7674737328758622568468) (lf 69823350956087) (lf 69823350956087)) (lf 9076870068535266394278) (lf 11543314439)) (node (node (lf 125905692565667) (lf 126451891093590) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 1044936279357980704) (lf 15235375299) (lf 15235375299)) (lf 7986798647) (lf 9329115208))) (node (node (node (lf 1368199) (lf 98967590207540) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 108863999754248) (lf 11745452199) (lf 11745452199)) (lf 14966972615) (lf 3227943)) (node (node (lf 1543675923) (lf 98964100268084) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 936849886958714892) (lf 105015777091735) (lf 105015777091735)) (lf 2105553) (lf 3260783)) (node (node (lf 2214846491) (lf 9371981919621785370682) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 6051252714582900473878) (lf 105015911309471) (lf 105015911309471)) (lf 15973761226) (lf 98965106786356)) (node (node (lf 10847144912193109417990) (lf 693635708220506120) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 891813892429758502) (lf 56630151028807) (lf 56630151028807)) (lf 1720444884563509310) (lf 119855828107354))) (node (node (node (lf 1206973497100812292) (lf 112163072344128) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 864788446912544912) (lf 936857579513495560) (lf 864788446912544912) (lf 864788446912544912)) (lf 14698569923) (lf 3359035)) (node (node (lf 1220629) (lf 1026926280371077174) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8191029990041315360788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 125909316706469) (lf 3187075)) (node (node (lf 14966579355) (lf 1035933475465379904) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 936849887629803542) (lf 175926222913568) (lf 175926222913568)) (lf 140203773452463) (lf 981884783385329718)) (node (node (lf 12416589989) (lf 738672804676943880) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 1044936280431722544) (lf 57729796874311) (lf 57729796874311)) (lf 3195139) (lf 105564659515420))))))
set_option maxRecDepth 524288 in
private def p22829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94468d46e7888e333a371c0611a5d1b8621f8d148dbb01ac68c46d9849a3342033c05500cd076602c81d880ff01ac03f421780de085a09ac06d026904e6036813887cf016c1f3441580e210521f2c05b07c90fae02d83ea87d3016c1f4413780da04da0eec05903b9078602c81e083bf01640ef411580ae045220bc071082d01f6035807c810301ac040441980e21062360c6f70d8119ee37b867a8c8f1c0c32346018dde1802356c6ff1a151a6e37f86ac8d331a6c34c46878d361a1a33ac69b0ce9192e36c864a8db71b9c36e46ab8dce1aaa302c7070c091b5e38386da8d231a4436b46bb8d221aea34ec6910d391b5636a86e28da71b8436946538dc2194a2ffc7010bfd195e38086568b3f1bb42cf46058dd2167a008c6050021180630080108bff17fc0084d1d80b23472645c0771915321e03b8c8698d70184635442780f2109a046c0730119319e02f8c6683e3017c0f8422780ee089a634c07718d1047e02e811e811301cc044408780e6021a045c0730115046602e811898b301d462c414380ea050a0a0c0750281051e03a814687e701841f943f580c20fd263bc3b718ed313e02f8c4e9a6317dc2ea4d0782ea047602e811c822f017408b4d0589f200ba67ac0eb0237017408d466b8492032467a46678cd6199a1f8c01d00560fc210cc06f043112de25c84b71a0a0d2267ac37904dd32de2f885a10ac90fde03083f68d6705e426a468b8c621a2a347c0d708e1197e36a868e8747094402c81691a0e32dc32f86ef0d150e6e1d185d30735196634886b28c731bfc31c41b78dde19640db4663802233d43314cdf82ea02da10dccdf043533ce05f8cb483b701640ed4099813233cc369462b8c560262697c0d908a602da696c0d91a57115405b481d8c0e01fa408c811067e2072694c275016d349e03081189a4b1a7c3094d238c761a82313c0990d5e189a663ccc7013134761268cb68d5f1c0435746a380ee095c05b462580aa026431286ff0c26019c0018d088c53026431286290dfe1bbc30986a31a3a0f92176c2ed06e9348602f8259016d347e203846a9a3705a40368d1a9a3b00140334d1b81ca0b346654d19806601fa68bc0c5088a3432689c43d00aa0eb46894d1580aa344e20083e6996732cc04c462f8c5e0262688c5d90691343e04c86250dfe184c0334d0d8806180e02a86029a17189404c4d099972076a682cd0501311bae38186eb0b3d341e1868344998f331c0ef4d058c561a36370868c9983004404c8cc10bfd340e02e818302311aa634886a88c0f181c04c4d018c4e026267fccf706fd33f630a861e842b01bc10a4cfb867a0dea67cc7090d031c0c3404cf78dea1a5a67ac6d50c091986330819099e71b843154c9b8b5e1732386c7090d8f1c0c363467f993619fa37ac6f70de918b631680988d871b0c36c870c99e304841544cef850a0aa2349c37b0d2619fa676cca9054d33ae14282a699d305f41ba4ce78cea1a6c37e8c5699cb19d434d86fd0b9d338e0678cc48e0b1c1c3828caa99c3115c05b46e5813e02943724cdb850a336a66fc0991982199a332c6ff0cc93376377865e8c2b1bbc30a4ccb80ae0264665811499b70a9c64a831099b31c1c33f4cd79952173230ec7010c3933460378059033a334410b865d19931c043334cc79992197a32dc05919a1181e31286ff0c3517f632d86630bfa181c30986a7198d335631480988c07026431286290bfa180c30986a3198f331c0334cd38dde1a8a668c19d03b5333e1d6849307d519ae380866a999b114405b46318dde18c2665c63119931bbc3144cc7800a0f9a662c0730dc918fe370863e997f32fc32d4cc38dfe196a31dc7010c751a7e37f869e99831c043134cbd87160dc2358c63f0dc21ac2659ccbd0c59198604c8cb30c99051603a8144822f03ac08b46338c661b843304cbf8dfe184a65ec1d91977181c3314cb98cc60264303862c829301d40a44cb7833a07620a4c0f3029132d613780990cd232ce37f86248dcb0114043460b8c161b92631cc5f0b9519f603a814886df16bc631436d86de02c41b6460f8c1e19f264acc950cfd32c63088c9c995f16bc65586118c221c12656c13102a932ae2d785de99531bcc337c7030cdd182637a86090d2e0dea308c6110de2173a653c26b06f532962de83e1092d328e14782c0994303fc1544c9f8b5e173a349c6110d2532762dd85de99371844349837c8cef1c1c33b4c9988ea1282338c67106fa182434b4c978e0a3256383866c8d970a0c154463782260b4a306c60d0c6d1a1636586d90d091b1638386c4992704c44034c918c1219ec16946bd8e0e1af2324c649191f1bdc3384c8d82261262645c261044d09b6136818f06fd32261e68430990f06941178226990b0cbc1934c838bf2320619985d487df01841f74c7f8d4a31f6370863298f70fc4291c5230a5616b263cc32d05220afa0d4c0a9015e00ba0d3c1a7035216b263bc06108b20fba63ac463016d1b3e37f86ce98e7035413f4c7184ba1602636c079076a31b2637c06107660fc2636c42908a2109a635c45307dd31a60d5822698cf14e46274c658b5e150c2a385490ad2318e2e68c618bba317e3788c5d8e0e1c1262dc5b30b9d316607d814298af16d42e74c5588f611f40174c538b2e0a9a628c28b06760c3a627c1ab04be07c2206c3e10819) (ReplayFast.packedGroup 6 0x184c34f83e49cd310041ff8a8a9ccf0ce417f4e639cc2398c4f4805d1ccb04845034e6380ba28d4730ce61024a049c57a4e61962e048c5b24e5f942204844f94e5d82462dfa72dc2b90211396609181251641395e02e8a13148204844fa4e5586f61a643874e538cde0aa2728c125024e2bf2727c1251795393619685d49c970d4419583a09c93017c02e8361052e0bfa3e3c1cf0f8e0afa723c06100be391627585429c87017c02e835705e9390612387008bfb17f40ed4e3f8b4e16ac0d84e3d865e0c8a71dc25303b51ae62358d330d7138e623083f69c6f15d4279853c85db09941764e35885a38ce1da84269c6303840a781349c5f17142f74e2d893e04e2688c17104aa3442715c16701ca0452714c0cf010d0efe1df85ac9c4f09340f04e2587a6012c2834e2399ee1742710c19508de139270fc32b0ba9382e2e185ec990317ec6404d9d8b8a0d5c70547e589da354c3f2855e9aeb0a5408282c49ab701240464ce780f201dc6ad4b5594922f741fe8bde8f3301cc03b81cf047d1d5e0e082c68e7735d40334307860e1cea3a6c6bd09311d2626d85f08e6f01e403b8d528e3b2c5c582814d153d0c1e39b83071ba238343a680750e3a04c45aa81130e911cce379866f19dd0c1e3ab87991b3a1cdc18387330516339c38e4e1d99ca0aa270dc3331c1d1e6603980770e7609dc3cc8e19838a08ea70bc2831c2b04041544ce78202339c1544e138de619bc6754e1180f201d426584b09c1b01e403a8e0c8c6f170431b4e0f80e601dc11e4e0d88f212ca3abc75700e601dc7068757066601cc03b81ff0479383613b823a9c1717e42f845218a4216b255cc33515713676199807300ee2b0a58cc4451b392b0e13b823c9573070411f45999572166458c814f15853246648870a95732ae45cb4e0985a6183c37e4dd18046029408f4b078666374255ccb0702a22ae22ccc14b029a2a822cac5950b32125a703c1ad035e16b2702c25102e23352701c0bf0192275a700c17d063e05026ffc5b70bb937f606a8dfb82ee02da6fcc4af18d937de06a8179016d37d623083f49be7095c1148df1834a089a6f7c17704b60e2c1b54ded81ca059c02b8d0119aa332c2ff8cdd07c60782382c7050de137ae6f180b700ea0c9a6f4ccf718ad1c3638684a09bcf035c0678aa89bcb127c20c4de380ee098405b4de18bee17b26efc4f51bbb171c2d6466784f60ccc041823c84df091413786670429376e226850d07cd37660bd80f3023d375e22f83f48fbb11643ee4dd582fa0c7c130836a9ba70c7c6454cb1868632c26e8c2770749373e0e082be8feb03b40a046cd8d9a1fd26e6c26106e51f961318c868fbb0edc1fb47c78b52141a393c291064d1b3636687e4894f12e425346cd8e4e1b3437986c70f8e1f746e24dcb88f2122a6e4c33d0625371e0e782c49b8b0f342454dc3866217526e0c28f058536fe1e685069b7b08846424dbb89da157a3fcc42109591f76036807108e611e43ee472781fe01b403586cd0de6191c0ac87268d9b1b3464f87f89b7309841b84db783820b12366c5f70d991da63b482a88fa313c4277802e8ed3165c2e7475188f212b2366c7d10d9a1a1c3a885d500da01bc19783350ed136d619785d48fbb12943ee4cf799ee0df26d9c6f518ad1f463e887dd0f8e132c3a884210baa12c4256832f1b16168c0be85f08fa301b403884a508ea1f426d8ccd90c8936be11085609b5b13b4282479b84420c823b4c79b0ed236ae14283149b5309dc1ce4ce984c20c7c6744da780b21a9c6698cbb19aa001c0ed4da580e6033c05b4da387660fba6d0c0490111367e18683489b3b0eb42018d9b87ce34940334d2b82f2035c6954c7f80ae124c3738c7f022936660a8807c9b2f13cc2af434584920de4316865f0689365603a84cf099602dc6c9c01d028536460bd80f30281363e0768d8d82e605026c5c141028a03ec25646638cc6076a659c06d00b209440b48cb29b1311841e042db82360b6c6354d8783020462682c4fb1a0914be29785350b59361606a81969b0708d42ea4d8181d6340a6bfc65b061a35f66bb865c9af7096c13f4d798b8a17b216dc2db05ce0eee1dd83b90b59086e037824f061a086a6bbccc9042935d665f81da87330e641ca85d49ae732fc0ec4d71851e0afa6b7c3b318d535b60688cc49ad701740c080b69ad30e442ea4d6784ba09fa6b2c5790bd9358e1c3836a9ac313b42814cdf80ba337a6afc0b1032d0d3e1a780b698eb061463a4d5d8b02356e27985649ab304646abc02b07dd35262318d489aab117c1fb4c7584d231d26a9c4ed0ac9354627985429a9f03ac08c4d4d8766352e22f83ee9a9317ac69f4d47824a28920dbc1b70c3d2b8e571851115d1351611b85d49a8700b41ea4d418926045269fc2690b0134f601481d29a37346c1b54d3b8aca13b427d81d29a730c2c1b54d3785be34d60c0811c9a6718540334d2f88c231ba68fc4e30ba9346e13485ec9a33114c1fb41178302045a68bc461016d345602380cf046e021a685c5eb04d20dca684c02901ea0b040e94cd18d320df22f1c2690bc60dca667c177032d331e6808c7b8c3a01f240ec0d3010d0bf666e81d885eb0bd42d282fc8e0f01ac679470380d62072380c0591a111bfe02c8cc68def018463d46ef80e2345a2fec05b0bf91bb60638d1e8dd3)) (q (ReplayFast.packedGroup 6 0x124c1e185490e0a104435586f90ecb17443e947058b2a00340cf846903ae124c0b7844b00be08143828761085e10b45958b31168e01c41d6800a8ec32aa4397c4e10e53049454a470583ae05bc102870509c2080c39480bb0066049402f80531626039c5884729824a2c52382c7051661075e02e89dd15fa100c21784e116022a44576816503ae081457941d780ba277405d803308062c0402f8af100a6039c1018aee8017091c062805319aa018c6698e9107d6002c0eb8cca872f0e5c6b44705817600cc02f8b2b00a6039c5924469879a11a21d8c05f13ca06641d8805d13ba05bc029862f0d22131438085d7015e02b4285856b0b0227e2234c19f080216541ff89f70762003402e89dd092605bc02f89e5089611a42aa850b0406369c4f183eb03320024380419f8b2a122403089ef00ba2bec0cf87038156027427185d50dd70e4c0cb468d8ad6146a32dc56b067e37fa2cac5950912196c2708b168cb7017457a812513d1165603084890a2727a459a8401166d125605680ab0bf617dc1b94477840600f44f14467803a004c19a8108881f067438043af849a196a1d5c24702c2014c166837903b21c4465c42cf8e0a326a165c32f0281039e123819901cd043e04e8013010d039e381807f07be187c66e81da802316d466b86ca801b003424a801109ae137c5a08a6280231254006801101ce2a1c1fc848914f1039e00684950022136407383f91682122452e40e9803a004c72d40e789b2003424a801d00261fa45304011892a00340308a7f002210142448a74802303a4073849500c22a0426d8a3b01961364006805f149a017450680af015613542448e8114ea004408787190fbe1dac08984750f0a1714724879d19de0a143368cd90d7a32943f982cb0ad2110c2f783af0672067418742cb80c215cc542410f8b66172c37986f10cde1af424b84750eca044c677877f0f2a03962e28e488023018454080ab015e135474080cb00ba28340b0805f149a297c056809d00a60aec6ca8a451446010c0cc806d01ca043c2d985cb0df21bc436d86bd092e11dc300801119aa32ec089844303c2165428d410f8e52044c0c6878506021eaa074c7d301ce12540308a5f1502136c51d80cb001a017c526805d141a02bc055805301d20b2416782cb059a172c53586f30df219bc355840f09aa1c5474085eb0bd22a14221810f0dd60eac23382bb148a010c0cc810c88cf1d841848cef06a21e42087c06100be139c28985470f9d03a603084db1476032c02e8a0d02c202bc05580e914d61354030805d141a02ac00e8e810bd617a438a877d150a3924221867d1996039451140e980c2136c51d80cb09b2017c526805d141a02ac00e833901d21df471785c51c921e4433e8a230dd20c3421e8a550ab629f2074c0af01561352073c49500c22a0426d8a3b01960174506816100be293402984cb171a043c3e987d70b5e326c37986f118ba177c2ed8251059a110c6658cd50016039c0748cdd0dd6144c0f0410f892a018402e8a0d1502136c51d8113021e1e1423387ab031a1ca2233c061060a297a087c49500c2003454084db1476122453a85b30b961bcc378866f18ba1af4744849708ee0184541805f149a297c0878247040a2962087c06100ba28340898a810996297c08785df0f12119c678876e88cf0c04397818d0f61043e030805d141a044c0878a81171a132c0658161001a014c5c484670c561a341a3818d0e5d2e260308a81171a032c2ed844317112e36030807100da29f42558a229713018402e8a0d02c2017c5268a5f00a633545a482bb148a010c0cc8600969300740098108892b018402e8495080e0ff45a48c411716136c7274b4980c2017426b84e1171a04945e64495892a00325a0c01d00261fa672d85d48a33339467744958912018402e8495080230dc5c284db1d0d125624a8c3b170e136c0928bc4892b135c2708b89024a2f1a247c4ed0a0d0036006806113de2d0402e8afb09b6067e0928b1c801b0034200805d033e135c26d8e51163d067e02e8b4915fe138472c400d93ea017c4f2805d13ba27a405784db13c2058426b89f31cde39d421f83ff019600341f0848f092a067c1d883af00d601c403689d113e2277c2558e348763017c4f28247040a279a0cfc05f13ca06640cf89e30de214042e587e8875f0584380419f8342067c302400d80be279402e89dd00a61c543e983af076209441668cd51996334c00680e701d20fac28c85151d290ec674989f8875f145c1298cd519a60fac00683b1075e332c16782cb1d2b172c30286f09d2727ac1b785eb0fad29de1fd8a769d23091c029862d197604340ec45458cde0aaa2a0c5450b421502592c20316493a3e6098e8d87fa303a745c00907d52b167458b99029e2b12745c15102962aea744c59d0b2e125a743c12517852dae030805d16d6048c58e4e858b5e176a741c4210abd3a0602f8061149a094c1288a850bd629aa73fc1991c81189e31384189b2702ac6c94e7d815a02ac1c083728e671ccc2e84e7b9cf6275c0a78a189cf705440a589d49cf339b452f4e778ce233ba73ac06113ee0ffc4f74d9b801e000c6cd4e7380c2017450a83ff141939c60308a4307fe28ea737c0611cde10042038b3c9cdf01844f783f913d9398e02e8e62821b04440868cc09cdb10042038c0c9cd7) (q (ReplayFast.packedGroup 6 0xf8439140418042010c0cf805d14220ffc0068e7300160814502805f1402080c4ff8199015e175400f8041019a10fc029875301be1d1a00fc0ad00ba007c037806b00da280c4e989fb04620c6c11340af819a10fc02e805f1402138c2fd85f709b227f45098469015e142c72087190e22075c38d40af80ba017c50080af015a16042ca8a1681bf091c1f083d90b6639040ed85cb0cba1bc437d85ff0d7a1834071812b02ca1262021c19f00420174006800b01fe10043818e5116d90086005812305fa002c06f800d033e03fc090848b08f200843818042804302bc01084e109ae29043be849314661f2c6c98a19093e28f4213842b13ae380c1d542fd8f120034375800b033e198c17e800b02461bac27085490cc60f0c0cf84110d561be426d8a8709261d9217ec05f00a6048c5188a3f085e08144eb8a330076380c17e43ab80be28c4123806b00a6119c26b8e5702de112c24983ab19961a4416482cd098a28dc2eb8e7c8dd7198c006819f001603fc02f878902461e54375871f146228fc28884d70f9e124c72b471f80be138452785110aa21fca375c1230f3a048c055809d00be008400e80130baa1bac1ea84eb1c8e14142e185c7056e39f41848393065628c451b808902820b3473d871e8dd7048c2ea80df01fe018402f8d510a1602ac04e85c30b8e39f4375805f146228fc51b842909ae05b41668a3d18fe395a3cec4df09c628fa3caca8909c2290a3c4c1210015184630885da8cc7002c0908795033e003400587030802027400989d701121004738866300821e22331c40113ae10b451e83ad1ce2119406f8c8900e2017c51882051466091c02f8a3100a6155428582030cc628ba3cac19f001a10043ca87031ce11e5600687030016067c006840100be28c4060803b00a6081451982fd840628bc0cc824700fe039c30f811105f9182630485d08cc706643314717840a1c5a3c8c4ab02851e261018a2e862f0c5c643478580da01ac03780ab003a1e144ea89d9063605023c2c06d00e2027400982cb011210ac512477f859237523beca3907f6081452147058b4616ac17f400d801603fc731819f00ba0034503840109c23972006c00b01fe398c055809d032e0ddc005812301fe398c2708a61033e10fc02f8a4909b6298c3be816f13b60e640068a56882b0eb420a419f80160174030870516fa048c0cf442f813a004c21780888efb02ac04e8013032e320404347058e061c123a2c745080e10246214745986a102c61c471783fe141238ac0ab013a065a382c00b0e0a03fc5b5819e8e0b002c093819e859702ac04e801d00260b2c04346a18242283224ac151017a01f21d8c3190281067e030800b00ba283452f81210e0628ea087c503021b169c24540e98a22091c0648da707d600240078e408087018451c8a3f07f228ea006c06b00a6091c679400b8016067c00680610e0a03a4086804314761c544f74043808627b438a8a3880870fec1d884e11486010c1028a32808701741d884e113fa124c4f083fb1486137c22582470baa080c0878e0300850ec61fc87170e2a28fa1d5c06b048e02fc317410d81d2002c0cf806114be297451a83f909c22982074c7050016067c006806102ca03a44f48a5f14ba112c1fc83a714c204341d589db021e119a1d5c62300a6007403580bd007e18bc128824d14b6294c03e814d1c02287a086c06114be01745038493089602bc05686a90d220fac262850b0a2e175c2c08a6681d31c14005819f001a01840868a7513de0ec454180e90756119c1018439040a09043a243ab80c201745068189096a043c23384e514fe17ec22080cb040608145228a5903320eac535849506062d22233c4df0ba9043e233810e8763018420286a114fd0436006819f00161c1408685d509be1df424983b08efb017450583f914211dbe1ff8a768763067c005800d0e0a04342ea85fb07611c5e73789f287631e9c0c68722821b017408683b101d22772086c3fb02190ec61d882b704062d244fb43b1892612d40c485d309ca112c04e80130ede1c5c1028089085603a44f189e713e2032403883b08edf27dc23387468e2f1c5c10280e913cd1c5e06482470086043607489ec808702ac029801d074e1d1c1978335169205044f189d113be0664021806b021a37b2382c00b033e018402f801d0026293452489e514960fe452784df0fd1002e005806100ba1c1427084df0e2e1dbc0928b7c8edf137c030805d16821dae0928afa8e2f018400e8013163a1fa45de47058e0a101c005806118262cfc02e806117161c5472747058016067c0308c0d167a1c145e1871581d2347a382c06100ba04945c241d78b1a0de41b7400b833e018402e83fd0802002c74781d716f5002e032840308020ff4006844b033e017c02e8705170e2fb461e816f09261c54101820500151c161fe819f00ba13843508af9024a2c6a350c4df16810f6e16486fe80172f5c60081990015075e09284e11775002e00583db1c81067e0eb8489001a067c057809d00ba1c1420084710d422bf2382c1d70912067c006805d13ba1a8624987c28b2b091c28b87170e0111a602e816502de27f20ebc489001a067c2ca846903ae1c143508403169613840928b228d43112c02f805313e627944fb84290a2227c437383ad0d421abc20a4705801a067c2ca846903ae) (ReplayFast.packedGroup 6 0xdba66dc17b0231334614882c0998f0ed40174cb9816a089a1dec3bd084d32ce24585a30b5611f462a81a319630bec6c382f69777027c5dd4ca992c20cec4954ca7867a0df2652c5af1c12327a634c5c7191216b261ccc3918d123be19e88ee99430bec64ac0f70b59312e6228e691895297e1ff840b14bd32361498295005d322614c829b005d2da62d78b688c2316bc3084c7f84ce07c2634c9390686240a631cd75058a0a4c0174799867a1e6418948f1867a0cfc4784c618b9216b261dc199196530e619f833d11ed24ce49984b9126103be07780f10b5930de14d82f6986b05dc1b84c0d9c26326a10dc19d0435300619e87c2938316c44e0434f8bce16b21a6c34d069d2fb62aa820a97af028404f8372979b0ecc1f944998b721262386c4b90e192f1e59a85ca978b17ec6e14bbd867e0dea386c47519191ade35786b68bb716e425c84750e1a176a5ddc0a309a92bd61b18af506412e36237846d016d067e27a819e89331af462e8475097212642ef810b1ccd2e2e1e3848a8d871b0c24c474d8e9a1bc25c4c11316c92e1e0dd81c7005d1a6e34d861a96bf2d7c33646c188ea1b0425046bf85521afc24c4b858b7211d425c870d0bbd1b06360849896f7018468b4b6b87760fda5b4cc610b9d2d8e07b811a96c3170c2f74b5f8d8a12825a4c3271b9a0c8a5a3c3390f852d062758ddc967b0a0c2da82d0966f2c441904b358b5e16d42d889289663046417a4b2b89e206f42834b2585ea172258dc39f03fe0e8258bc323064a01dc5884b1580ea01dc1924b11853a0a7c0174af986a20e7a57ac2630bdd2bc62ac85ac95df17e41a885f095db08042834a778b8e07b427585530a7d11ce239859d14ed2ac672a85dc950b12e47424a7d8a8614fc53cc46107dd29de650848a8d930a5c1b083228d7f19bc35f46c18d821b22338c101031a19c250cc297143203b41934a638b520c82329c2830202194c0ac4a5988f2013c025848a94af0dcc1904a55852e0ca2307c1ed0c1d22a643781131151286614b83271432050a527c3e10a9e293a09ec13d06ca12bc2d185f0949f293c2e746d78dae1bc2527c6f90db6146a526c2830b7e1812525c339194d29162e382fa9417282c62b4a41808e023251ec283054d0efe1de83be946f0cac14b834b0645183e2e3860e9467168c2574a31808e0222338c33f0ce128be240813f095d2896668870e8c7318e42f84a19852e0d7c1904a0f990a0c840be814294170a0c6764a0799de0aa414188f28a8b15142e745878b0e0dea375c079005e04243754a0381660dca500c18d13c927fe18282f493fb03b408440e7817e039a4fcc33b1bd127b600587bc8f47002c3d149e5867e37a24f1c17d06e1278667f85ce93b316ec19f85dc93af17e42f649d599de32a464d49d38b86151a3e3c54b0fbe1f1c38547f38aa2172a3f4c17b01e6050a338c6710d951f7e2db856b0bb515162a286f28faf36ac64a8cea8fa70cf44ac45058aa614123e7c3d10f97074428347c78dea326a3e1c56b1bfd1ec60b980b68f570cf466d475f80161d7a3d3c1c50a091e7600587208f3333e42ee46b9818e1ae23cac5bb1961086e0b4821a8f2303ac684468d8b6e1a323c4c0591c091e160b78c7e8efb093c6cf42cb88ca0b2a3b7c03d00fd1d96201876e8ea705ac716474784b637f2253c475094d1b9e02d86e681c710f4071472382fe1e4224ac03b09291c7e0ba811885db0604176471b830a342a38cc0d301111b7605d86dc8bfb17e42fe459f8522167a18bc261062d1c4619a87988e07097c63446eb876a122a358c6570f2d198e28b842e8caf01b40378daa8ca7192415446398b4a0c82307c29705ed17fe1a885ee8bfb0d5c717459f865a0c822cacd9b03b912462d48542891b0a44196832288d3034c045442f9b3617f21d8c19d1c4d0eae2fb85f085fb16f42d985b9139d0b4e2a6855113910b2e2008744851b171c275853c83af265c2a58994836b066412881d8834311e4257419f89ee00ba074c5af18c6176a071c3a9083103861ba837306560c9a06fc5271c7102be1b88d7906d5014e19a87c6808713e420f855e8083068c0f84035844208e2010c049010d007e6408196801b145c71d400b804200340cf800b003e010423384d709c200d4093805d015600745b7816b02e22d3c1d88b66806b100c1fe803509ae138402e805f00a6049c5b48b6116e22dbc217820508962ac45b1806b0176091c680861d0cae080c5af819900fa04040da4041803e135c270805d0042067c00589fd142611a423380430f0a01044e940438896017404e8013085e02241658a0b085627ec1d38a0f01c2052c24f84190d6204d2020c05d0042007c0cf800d08ce138426b8a1308d2112c4fe800b0156007401d80bd02a2010450a83fb1416010c1978d990282186c24189fb0c7237e4718849f141d010e010805d00be28040cf851108960034056809d008627fc73f8a05072e09fa021c02100ba017c500819f0a22112c006805303fe281407482471c821244246862b0dfe0a340d0859f0ca6183c0c8837905a5010602e805f1402014c1028a05048e331a00fc05d0042010c508800d033e39cc0058205140a033402f8a01048e0ffc21f80ab013a007410189ff033202bc2ea801f008232041978335032e050418489fd13f60b240a5815f0dfe)))) (q (q (ReplayFast.packedGroup 6 0xcec349461d8bf237fc2f8456f954a2c740a68b088a332b040a58ab6897f053c5ca41b7807a06dc3b740818912020224ac029021111de0778108831715dc1118560817b381c1134081810202f40c5803b06ee048423b806b097e135c6a6849519b63a5428c8a23143e289c02d843f05be0b8c5108a1b02c609443304495817a01ec0c48377142228344f4843f0ade058c0af8a0913f60e1c03a80db140a125431186bb08d6002c2c68c75142d15be01d80bd0add12fe04080bd031600ec1bb812108ee12fc3838a128b0705f418f8d8a897f020405e818b00760ddc25f851982be15ba25fc0bd19b6020423b803b03160ddc3838a2888ef049c040c189017a062c2fd8377097e13946a68519010200cc2b7815f02c2160c66d88a915f906465a584011685020605e818b031212fc2fd851909ca35341bb89f313de0ffc4fb808113ba058423b81908103353405e837719b6160c0af81910c9e18740404477956a193c30e847700f914662fd818909ca12d41bb8831107214644f9864d13ba2ad40898305102919366a689ef087e02f466d89df02be064432a86bb08d5153e22d8e328a3302f401981250c9a16cc0c48163195e20ec6fe883308ea1d3225fc4d7097e057c0b2851919b62c3225fc0bd031612fc2a7803306ee19360c88d330ca1153e26b89f5090635bc41889ef0926277466d89df034237e44f38832897f119405e818b06ee0f0c4658cdb09ae1dac28c8191134a194432689dd13ea334c367844b0926131442384bf0b5e12742e78c6d0df227c435586e70a9e10424d2c033017a0ddc2b7476b99b635bc3b548cb9ade02f40c583771196057c0c8864f0c3a26bc4d289ee935f0ddc05e818b1196057c0c8864f0d5e26bc26b81a113ea31b422589f113d70eb46f249af86ee02f40c589af1195279e24f89f0935f057c0c8864f0c3a2696019807c919702f41bb89df0066135c586870782ca15be0c88c7b0c9d14660b2816115fd062e0c584890a3205340a8856f0702119a28cc4890a3205440a6856e8c4f11442384519872e189c0c58519091235bc465815106ee1c1a4c2c12516011c1e66d8d6f09121c1c4f5812515ed1c1e3b58af30e0e112c72e89f48e0f092402d81630e0d1dae3b589ee919705340a8807b03120ddc58689df0b322c240b2844b00aa100c58788cb040a1c1c58148cb84920814581462789ae062a2b6c16316ad14662fd8e1f1902370c28c83cd112114660a88985112a24f428c88ca8723027c0598470831712242b68151031217ec2728d4d029a02f40358e1f0baa320444a858302fe336c0a2849d0956062c2b78b0b07220e044f789f313e2279c4f5805b087e0eb412486269153100457d456d831217ec244848309ca35342b68e1f0baa3204582815100f606240bf8cdb028a05046fe84ab002e00ac07c843507aa225c74989ef13ba22a45a089a507c226ba749c15116173944200876a960b05440a680bd00f601ac0c48b091616277c5828583087e00cc1c883811606166412481631a1d18460a08585802e3a4a2c1cb09161610044ef431185160c422b7cab519b62c122b6c1890bf6122427284b50ada06242fd84e5096a160c308456d82a202f403582cf01d2058c2b7856d0b0a27cc36e80550c0d3a5e0bf81409d2b060c08e4af395e628144f34ab5831227a2137c06f00da2ad20cdc19b04dd3a4e01583d4835f06bc2b14e9182422a7a34ec69d0c45336e0798cda9d1f369c1f38e8780123a1600787008ae3113c2b84e81899612ba027c04f03a539fe19682c49cfb116c2134e7b897618aa73ac355073539c61988e709ce709dc01a450589da1412651c42509590c061808ca29ce30c046b84c91809e331a58bc05d162e03cc01745bb8b76324464e4ccd82e601d406b8ccc997b05dc65e4d0f80aa343a737c52d18dd06be11381af0abd399e21584690112011c01a438f871e0e142ea4d4182de3502579c127024a2bca732c4ed0f4d398e27685609cc3031403345198b66146272bc3391c752dbe2798dae9643017472b8b6f164239760928afe96df048c0938b6e9cb710842594e598506380272ac28506211d363a68c5a987b0ff461e4e4f824604845214e4980be01742d485a105f5181614286049c8f0a2c19d82d09c8316b424282c49c77018402f805d0b8e345c2d482fe8f370cbc3cd477d82d21df257cc5f915f100d619780348edf02fc3b74cd1865a3342718c0eb0e3d039e02d80e6868b058c1a2427384f609cc05b4dfd8bee37f227ac4f507dd373e19a8dce8aff170c2bf85ee9c5b0cd42ea4e2789a2139270ec0d719c1382665686498c9233ba57ac5ef04c62bd419280f9028538160ca8dfe99ef33dc2e64e03850a38060808e1c9bef09746fb4dff86b60d6405b4dfd8996139257cc32b15f137b62b087030a8d37760398079086d34663ee8d190861373617c81f505fd367e17085ac9b37168c2d280fc9b330f342814d958b8e07b453e4d9389de0f2c2814a05824e04845024d8783f20bfa6bcc5a90b420be26b4c1e5036114de29b85ac9aa306141b84d178b8e150a654cca91305270617e89c09a170a3c6ef4a3585ce16b24f4ce61146a39944f4440d88ca1032684c3cb08f6122a67fc07500ee0c9a663c079198d218619f833d10c133e62d18a7c99e3095c12e856099db095c1134ce58672) (q (ReplayFast.packedGroup 6 0x2aa42358aa50166101c75d462585b62aa4312843d154e11ac642462593a21cbc54a862500da2a4c0bd8ebc8c4b3b3454c8ebf05b62aa435a86691d9a2a640ae86248e5f0b6c55486b50cd23b3454c815d02e605dc4e88a93154201b412886248d6b031c4e8466993a2142c2358aa502ba02cc35a83f70fba0ecc5538aa300e219a235acecd1d7e2a62335c06f00e23b7454d46698072343a235c2db155219a45488175152a032c21f817b152601b40ae8ecd153201640c08aa104a21ab435a89d1080211aa334cec905b62aa421f8ecd153205cc0bc817713a22a4c5558aa1018e124c37442db93a231ec3978a9102ea2a54061817b152601b40c18aab1d9a2a6412882db155a01640ae80b3153e3b5c552844b0d5a19a4102866b15390b6e16d8e8f8186257e2708a9485b7257c7668a9902ba0b6c552851108063a3c75fc25118f73b0455042db9d9a2a644af815d18ee2a9c0388c7b155e3b045508ebf152229e401582db153d3afe12882cd0dfe142c6fa495f9d7e2aac225895f15493afe0c181791d7d257e223895e9dbb156c5534ecd82ba3b7c54a817302f205dc4e88a9315562a8463d806d155e2a7c0fe81f903ea2ab454e8a97018a092401b8edd08163b3276fc9d102ba049463d80c315222abc54f818102f6060c0fe81f503f22a845498aab155a2a5c54e824900da00dc2c88edd95523b7455284030896343a76ec5390c993b6e06289d09db3368c5524ed19a462a82766c4411a1d31ee7698c7b155a3b4454a8ecd153d3b467698c7b155a2a7c76881fd15313b460598ed3024a2a44061815d00aa0604550825502f62a4c036862d0daa060c55585d91da215c276bcda307de3b561dc848a9da3142c28b83f5154931ee0ae8eb71532094c2878c7b1522049454a817302ee2a4c550806d059a1bfc0638eca98f7094c0ae8175152a030c7688c7a9d6f3adc54f4ed3889a11244af8aa49da3100c204840b154a2a8c6b78aa89d9f124c1f44ecd840a2a742c68ecb89c22aa2764cea915293b1e7618a9c9d8b21ec5564ec383f22a7a75bc1f91d6d3b060bb81811d7f2a5475ec12515213aee6d18aa29d73018451080b704b63ade2c58a9c9d6b031c6874595880614442ca4eb381aa337a758c205153d3abe2048e2b87ee0ecc55141e183c218cc7154c9581ea325265fccbf00cd3ab64e88eab81aa1ca2754c12513a13a9e55387dd15493a961c3871a9d4704946b84ea1892635c274fc69f1a46319c6278aa50a1614a41f4840315593a760c285eb0ab612cc26a4d639ac62a7a74dca9f03ea2a5a74cc4011d2f135c5544e9380de093c66a4e5d8126025421f843d0882110c5528aa715562abc03c87dd0ede24d454e4df9953e0b8c5484df78b1a2aba6d4cde713a234ac01b8d329ae3047c5484d4389b62aaa69fc591153934ce06380669a5710044e84d2585c62a7a691c2dd153d33fe02c862f0e02196400784188453028c130822904fd103e037840e99af32a44e84caf801e0032654c0cd04a610043284c7b8a1e1cec63d4c8598ee2a9239dc001000e1cea49ac50b00c214e42938a99155a091c51085771a562aa44e8840b126a257e63b8aa6926b01c421e8624925307d454f48f5953a23d42c48aac91eb092c06684010ca22a6443dc1fd153d1c760ae811c8a4b003455245218a4a148225fc4bf0e391f4e3e9897a8cab19544af833b125121c6492897d0676256a437c86f11fe0d0c49a486f867e0cf447948638caa0cfc19e88f490c32184431887106862222430c86110de0cec43d40418082084261ccc39195131b61978c6c98f7094c3124c6d990a05f41904c4181f20502477c33f11dd25564aa891b067625da53dc40107f229ea543ca87080631025dcc1ed041d2de60e48504957301cc03b8ab896af0f346ee4b4b80f201cc21a4b4180e601dc2e9823e961f0cac67f4b0d806634943274b0b8b4a16a429e4b098e6e1fb2582c33306560c1a562cbb9024a2de23a2c54908061d122b7cac50add288639b8a2096070d4413b83069603029c052830706d512462d2849095ff339c05380a90b0201e403b856295fb190c32c841895ef01e403b8564958701cc03b8ab5060e0ccc5614ab580ee01d455a4af3866636a255ac32b06491c9e03b8075065a1c9a514c6e71a461d4a419c5c309e620ca510cce71441289e27985ac94431f9c2a687b8942f35742b14a13805a00ac150410d879a04346df4a11805611fc506c4b31d2e12b2504c32f045a096c193817d016d2816276802b04420a7c6d78d53190a117409f84268f970f4c3e549fb84420cbc01a823f01a202224fac4f1037e36fa4f8c1c51b7d279e19a81c10471277e22e8d3e93bb152c47241dd833207724d7c5b519ae28f2313c42b01a6189a4d2c1f1040d26062da8cf6926f171c17f490189e61582465c4f30ae61582454c2f705f60604650811890770d441ce48338ae614f2418c0191a852056022808c8edf118c6fb476b861208223a6c46308b6365a383c5c30ae614fa35dc0550d751b3e14382a88d8722243e188848d77015c02d8a0c8d2711e472d45df8b721b0c2ef466186860a2c187451984420c9419085a901f21c8c2b244bf8cc212fc28c40f181da03c42574663860635c2330c1510a3119564c0893706862402328c44d0cc5193e05d80668c9b114c1fa462398a2) (ReplayFast.packedGroup 6 0x24468689d08453366c585853d0b4e03f20efc52503be2a6429c852d155e3adc55641df811e2a4401581df02de352c55541df8056008c0478a9103be0b3455080910a4a142c36a86df05920b6c54f82f1153a0e1c3718aa90d6a103c54d8dd5152601b43808199152e08a41f742f185e211846ab42f1955e00ac2c682f08dbf096c1308a9d15363b6c20746d58876355a328caa11bc62a6a319c091189e2a6c0378d0e8a4b00ac1f941df80560fcc6ab845f1556023c548843b02de114c55486b501221164553807100ae18b465d8461155e142c2c48aad0a5a077c54c44159cde2ab21d8c3b100cd0fc673083b180060762121c73b0dfd066e31983b081e73b0c54c4093859a0762047c093011e2abc1338a9901e6098c54d8d1d0592090a079c093011e2abc1338a9901e62a4c1348aa104c62a6c186819d012235f2047c093011e2a7412b825915362a640cd865d07e2142c1d743f183361974049808f153a096454c8257153606742928093016a0fc20cdc0f31526024c0478a9d04b62a8412b8a9b061a096454c819d012235da047c08f153203cc549809304ca2a8412f8a9b061a028416d819b06ee0de40cb8a9483373b6c0cd858b0e5d03de01c8e2a811f00ac0478443089a2aa46358aa4811f3b6c04780f3152601b40488093016a00ac16d83ef154a145c37f82c90239023e04980b5014203cc54980f701ea0244015801d0046023c0b5816915562a8463a8265155e274454c8415154a3a64328441585b63ae437b8aac812700ac20a809307de2a92178cc6b1551024e1788aaf0046007416d8415016e02e40498aa10ea62a640798a930122145c22686d5152a057c36f46d58172379c695865113a10bc636a84150b020b6c07980f501ee024c55082f1154e142c29786e115490bc62ab855b05e216b2370c023003a0b6c20a80b70172024c5508753153203cc5498091088a1b7c0af8a951bce34ac21789d08dbf01b437f82c91a691b56011801d05b6105405b80b901262a843a98a9900b203cc549806d01ee03d4048802b0bce17ac2d68aab02d6155c5538447093e18bc32c84f30dbd0bc62f382f101c1105620a85598d6a2aa474789d0882b024c5508415153e0b7c38e441588761d4c54c805901e62a4c03680910c5a33543178cbb19a6196410d8aaf082a11642288aa51552145c65786e113a110560798a930ea62a64553843b00da024402c862f0cb2156424f8aab08be105455245598876105a10dc43b08c2118c22e8aa5155627ac55340938ea62a6402c80f3152601b4048816901260f6c10d843b08c2118c22e862f154a2aac553865913d5086e04983db01e62a4c0b48753153201b407b80f501220b6c10d850b0a5e2a9436a8a9b0ab2156c5558aa70896127c67f46d5812206746bf45598ab2156c2d684b31469086e04983db01e62a4c3a98a9901ee03d401586d5043623d4553421b8056024c5138e39154a0f6c0798a9300da02440b487531532016407a80f70daa18bc32c83ad00b20b6c20c849d146a16b42ac821a946b179426a4a2781260f6c0798a9300da02440b487531532016401580f501ee1b5431786591556289c553849f0dbf10641d686de944f2a4c47ac0590ab6086e10d8a9a8dab1b54555844b0dbf38e455246d59c722a9436a8445154d1b562c085570ae317942d643db803a008c16d80b90d6a02dc22b8aa8812703cc54981690ea62a64048801d00460b6c55783db01721ad405b8aa908a611545528aab0a2e176404986df0ae1024e35a8aa908aa2aac2288aa7093e024c36984c287b72abc47a83da88933a141f543db81e62a4c036809102d21d4c54c8059089218b436a802b07b62aac513851707e62a92513c5d9012215c21edc449005635545528e950ea62a6428b80f3152601b4048816907b5112622684491d4d23d616d88f50b8e047247ac0f701ea289a3a9cd250485180e22689d111ea10040fd86030a1a2ab2299c5330a7616b2397caad03ee2a5a121c2db0239024601482430e5e1d4c5578af103e2024454880f501ee14c2048c0230486007416d8753155e00a43978af103e215d405b8529155a142c51a8aa5012e0374048861713a2100c089812507d22a7c54a86a903ea18646d48a968c2f350455583e789b63b22048c0230486007416d8753155e00a43978af103e215d405b8529155a142c51a8aa5012e024431a8c7d0d52185c63d83ff07ce001403389d098f7379c7644af18e5e3b0c54e82491da128d63978a350ea62aba51ac02b14691d4e3a9872e946b14e471c475384963b1a29bc753154d14c629885368e5f2a641268a9b04a22a84397831f146a094c55782db15e22aac57ec5eb1d3a120426a4af19532093454d8253155e156c553825115421cbc18f8a930616025c06e849f0ea6190c32c84168e5f2a641238a9d05b6008c1218a3513a20944550801d0e8e2a5405b824d1536094c5578029191609ec1b58db905361cbc07b8ebc946b2a641268a9b048e2a741288aa104a62abc12182db146a2bc41ba8cbd06e20a6c54a83870ab232841788e9115212bc61298aaf08ba2a9c2308aa5075a118c555824d15360944550809701ba0c2c18f8a93093e2bf43a94a3584a615e4557472f8bce2bc2334cead016d078612984930a2e0782312c29b01ee28d2235c25d19c10b6e4e8862505b6))) (q (ReplayFast.packedGroup 6 0x2461d889d0811f0244555808f07ce2a42048c19b1532024476d8ec68123038454984b5043608a4164802903362a6413281f101f603e4298825f153601bc557850b011e2a440b781df154a015c048801d0c5e180c3548aa91d9e1b9c0f08aa71d22333454a425f9baa33a42fc8e0a8453066c54c821b04ca023c548816f03be2a9424980e1152603ec07c809101ba00a46a086350d5208a4665806f00e2002454d8aa707d6142c0f8855d05de16b2114c1df154a3b6c1ed8345153a097c557421b83362a640ef8aa5003a008c16d821b045202e435a8edb15522a742358259155e0d1412fc50d03f62ab2114caa10452077c55280dd011e2a4410d8d410c6a1aa4318819b153205bc24980e1152603e402b80910052332c749800915360fac12f850b0cd607c455782f90b8a17643ec42298436077c55280dd011e2a446a086350d52066c54c816f092602440fc81e1153a0f9476d80091995086e0cd8a99011e2a440b781df154a124c04882c91d862a7454f8edb03ea07844e88a97006e019c30c86331a1e1aa42858e8a83c307f4556840313a1066e0cd82291529066e10d8a9d03be2a941a38aaf0a2e066c0478a9105b611140f0834505920b346b18aa08337077c552808f1522037412b825b15362a84166819b1a8111161a38aaf04362a740ef8aa5011e2a4406e830b088a096c55082cd1a221a2c6a0444584362a7406a81df154a0d1c5578517011e2a4416d81e1068a0b345508a9f070e065a0f0c1df154a0d1c5578517011e2a440b78493012207821a3c21b153a023c548816f03be2a94249809101ba0b6c12e83db0cd6332c11482cd152a2a841c58d848453023c7548a908437274476d808f152205bc0ef8aa5092602440f085170a222abc556866b011e2a44048816f153e077c552849301c22a4c07c80dd05b6332c09282c9059a2a545508389061209a41b582031cfd07866d38e8707d503860ef8aa5011e2a4402b809100da059c1148a99088a2a740708edb0a1607845558493089618bc354844883c3008c2228a9d0a72007416d8edb068e02dc04781df154a2a440f0843f18f507860f08aaf04362a842f58023088a2a7429c801d05b63b6c1a380b7011e2a440b3806d00ae024406e8d010c76131c1648375061604e424e8bba898f01b41148a99011e2a440b38445153a3b6c070850b01221bfa10dc445153a08a454c808f15220b3410d444583c22abc0478a91003a008c16d825d07b619a41a3c1e1155e023c548816700da077c5528057012210ec22e846308ae18bc5538aab15521aa41a340e183c22abc0478a9102ce01b40ef8aa500ae024454e8edb088a18bc35480e108ba118c22b8aa715562aa41a3c3ad092634ac1f240e1953a3b6c0478a9102ce02440368057088a18bc348822915320d1c54f82cd15420b2429c81e1155e04bc0158017003a008c16d85251556131c07081df154a023c548849302ce175c26244c783be2a940478a9105b604bc0f08aaf153a14e41a382c904522a641668aa1153e149455584931db6059c048806d00ae111431786911a0218ec06e85370bae131c24f8edc8a6f0b6c1ba855b061614da292c023003a00ac00b85eb0e360dd41c08b1115fa0c9a222c08f152208a454c8347059a2a841648a9d0a720784557812f03be2a940158017003a008c16d844b088a2aac55385eb0ab603861ba8b1101c10d1e54e853903be2a940478a91003a008c16d8525153a086c5508edb03c22abc0478a9102ce01b40ef8aa501220374665849305e33524555421b8a723b6c0f08aaf04522a640478a9102ce01b40ef8aa500ae024400e802305b6185c680862d0dd20bc4357865f09262a6c555821b016e156c55383ad083212745dd85d709b60d1c1bc8a948c2f077c552808f1522007401182db0a4914e676d81e1155e08a454c808f1522077c552826904c62a8454d82cd05e21156225843f1d2e2aaa0f0c2291532023c548816703be2a940488517089a11540f08a9d1db6185c16686df1541078622a81df154a08a454c808f1522095c12d8a9b1542067416681e10c2e2aac35a8e9688ab077c55282291532145c0478a9101ba007401182db0a721b5405c86b51db60d1405b8aa9153a0b3422a845115422a7c5558aa7070e34e451446d583be2a9422682291532145c0478a9102ce01b402b80910c5a18bc65d86a90c2e0034007811307d5185e0ef8aa5089a023c5488167012201b41148a990a2e1bfa29cc1df154a11341148a990a2e023c548816700da024416486ff068b077c552808f1522037400e802305b602e435a80b7155211542288aab0f0a2a9a114c1df154a023c54880dd003a008c01482db04520d1405c86b51db62aa454e82591a4211ac69681f108a22abc55582c903f62a9c556850d0f090d161a2808f1522059c03681df154a024429c8aaf153e07f455689d10a1a343229cc06d011e2a440b3809100ae08a41a2862b18fa077c55280dd0052099c0f882c90c2d0d160ef8aa5011e2a4400e802305b6113421f8aaf1552099c70e8ec8845308a476242f183be2a940478a9100da059c06e80911996124c5558057061a0d1426d8a94845304bc0ef8aa5011e2a4400e802305b61524114826705e2149621d843f18f602da178c08f03be04bc2a4822904ce0f6c285808f1522059c03681df154a) (q (ReplayFast.packedGroup 6 0x19e00680d5153a00e45528007048e2a646d48e9a8073001c1248aa1048a2a6c1258aaf048e2a646918c66800f077c548800d13a23aac00381db08ca003404e8e5d01b5003e1488e7e800f019c0ef8a9100722a5c0cc808f0c26330c0ec8a9f001e003405c89d100aa04940488a950d5a0e24003408f80722a5c4e8803703be2a4400680a3024a2a546f3813301e63b645514039801a077c54889d1024a2a546f380d5153a2a7c1018346800f01bc036800715362a4c3bf81d8801f077c548800d13a203dc00680b913a201540ef8a91154205b40498cd519ba1ab4309800f014602b4551803915320b3437f83f103b6142c03180f318de2a9201cc00f03be2a44550816d13a2015400680b901261ab430980ad154600e40188037152e068c00680a1013a026c4e8808f03e2142c0178cc707662a9c0fb8aa50dde2ab201cc00f03be2a44550816d13a2015400680b901261ab430980ad1546023c16d8ea3152a2a7c6f381f500722a5a049c00f1542077c548800d013a023c0378071000e2a6c5538095152e06946488aa3015a184c661809312522a62056c00d13a2023c16d81331bce02b204ac071154e077c5488aa1001a03ec54a809515320b340da8cc30c2636a464240fb84362742007c00f00cf03ec54c403993a2003405c80a300ce36a401c40fb83be2a4400689d1012a03de7558a9c812b077c548800d13a203dc6f3872880732a942058414801f0b240ef8a91154205b400680b9014627440928a951bce035454e800f1546368c5528401000600040038d731cc1003e01c8133080e343c309800719860762006c00f154a003404a8111152205b45508167152601d4030816f155631d455780fb0b1a2aa204ac0fb155202540078aa500c200340cd8a99048e274476d808f05b6077454d81e1154600e420381331a1e184c038800719862a9c0ec84590592378c1d68aa083c3003c55283b3001e2a941f780fb1552003c552800d08c237da0eec0fb155202540078aa5001a066c54c824713a23b6c02a806f081e3354285861502662a8c1d98e391bed04ce01c84071a6503ee0078aa504860774553800f154a114c16d8061045207846f18a9b03362a640ce8095001a091c04783af0cba332435782150616105c24e813301f508a60ee8aa700e2003c5528453012a0184006819b1532091c76d82db04a6103c114865084a7003c55282438a161932114c095001a066c54c82471db6023c16d83b10dfd0786550817102c62aac26e8a9483bb003c642409582222a444e88095155611043b040959da62abc0888a91012a003c552800d1db63b2449a8df48223003c552808f05b6349a048c2c9011e0b6c0888d70801f076c1eb800d03362a6412389d11db60b6c654800f080210fc557842f0a16024454d807704c602dc02e8a9103ba0994001c05519aa343c3148cdd0006044c0ec41dd82da08a4550409183362a644e8800d048e10fc76d8401085e142c6548aaf07ae003c04781dd154209a40f08229152235ac03a8a9302d60242114c16f05e107860cd8a99033a01bc21f89d1080200341238edb00aa023c16d8cd50c5233740ec811304bd07760cd8a99033a01bc21f89d1001a091c76d8055011e0b6c0ee8cd519ba0ec40ec41dd811e0b6c0b6825e8337066c0edc2291551066e00680f784d621ec69f8aac801b003454e40f3880234ca006c00d03c102b67518a94801b03cc0068a2105b6143c2888aaf154a09745bd400d93a203dc02e805f00c22a440cd8a99154a100c05681dd0f060b345508a9f03fe2a5c0cc803700ce184c34f8cc3001a076c55780971d4a3b3c55541dd81ee27440308aa50806017c54c819b0592077454b81ff153d02b64e880f700c22a94201805f153201740cd8549092202b416485c705f607fc54b81dd83ba00dc65f40ad953e03dc121806100be15242a089d1154a100c02e8a91015a023c16d8ea5070e2aac1b9844b1d9e3a840b785d70d4a1b4c262424393a2017c54c8061154a066c2a4808f05b62a8471d825107b610fc751895f155103de1c58aaf144215244e882db01ee0f9c54c854104a60fac35180b71536156412d806f075e2a8466e83e903be2a440b682cd1da6090a1f4c9d108122a8c6a68ed30f122aaa1f3c38b155e28844e882db1a420f9c55281f3152e066c1f443e784b2288416d83e681ef03dc07943e993a2100c01b843b011e0b6c58c8067154e184c22d869f15560fa47678df91d4103de1c58aaf13a20b6c12983eb0d462a6c2ac83af1986184c07b8aa5089a0f6a07bc9d11d5e274407b806687d7094c51089d105b602d421d855907b62a941f3c6e30b122aa21edc403085d0e2e51089d105b6038412e8aa9016e1ad421d846108ba118c5528aa71556344c03886a719a632ec58c8037152e07cc54c857913a2023c16d87890b2a2a841648ea306e60e2c54a43b185920eb61668d70868f164455640919a062aaa007caa51532091c02d86b50876023c16d8cd7155e11742318aa7155601c41d68d2b001e18b43568cd51976184c66983e51d420b24048400f82de077c548400d99861a7c006800f1bb50d163ee855e84cb156c0388aa684bf0464548422993a2138454a821b83be3af20f0ceb11559077e04782db0231066e0618a950d6a3b2a07dc67d1525038606c846a811f077c5528455011d) (ReplayFast.packedGroup 6 0x12a46b2475f8442298c07b474187a638942454721811a356c023848e863f1c8418f8e5a8e431084056856309e63522389c7f90b4e1084056858309611afe001847f194600ba2abc4cb0b4e16842568557031d18862d684bd800634121f4c1c91b590b362b98b6e831f132c6f0405f865634c202ec5731c15002e64a811880070174001800b04ee1d0202ec9ed059a000c02f805d00161d7c3da818f0eee0c144ff8e430696081c3e0878d03660fa20c7c5b3031d0b365e28002831f39643ce40e580260b12055cc5d0c41027608982830d7d0186038806d16b5000e166800b0f46000c18187770f7a1e740c68de913ca0cec3e0878d003b0cb469840138b56122a001c00b0ebe000c080872080070b3400587890f760c243de85b10b9e1bcc337875f19de1e3407287c10f6a000c25a87c680071e8c166875f00161e243dd87bd061216c42e786fd0d321bcc33782a9050233bc3c687b10b4203943e086fb0c1a063c38980ab013a018402f801d0026065c3ce81091642063425e84bb0f2204a458e8b13025a0d0400147b180161e8c02f805d05fe0ce41be818d0e411e264f6800b0f6e1ec43c487c08f6f002c28587b70aa61eea3d8c05f00c215042b4800b0f461ca45b48e570eed1c562fb8b60859b1e8c02f805d001627b438a879d031a0fc45b287b10eee0b346f448118b560b023d8c05f00ba0bd472483390f23002c030805f06fa388c34b85490dea345c2e785b10f751e26030805f09e615cc4e9478588f231621e2c32b06a22c541e2478398e215823becdff07ad0b2e1658a89187a310a301c55f0aca098c05e42cb8596180c541418f831e2784062812c821f0f3408740cd977e2e040928a64818301d43d840bf817e2b7c0668ada817f02fc0608bfc82a32b840a88bbe8e4701ac0388abc895312a422d83bc8d1304c45c24371814a1c9c1b846198b66186231dcc55091505a60b4877d061a1a2431d8136890300ac391447f890211fc017477f89aa17dc2f7476981ee11746d7476182021cca3abc3e10add1d4e27d821f0ac115b62b6816702c205b45cb456d8ada057c0b48b668adb15b45a7473b989e1582397c32f044208f234ec3350ead0c760be831d188119a634e866910491ca662b8c5f13b11c6e211871a8e3b32246cf471b899212c2386c5ef0ede17c2383c06f00d62b5a380c2211cc51bde51287c2804310d401084308ddf06cc67546e38dc62102374c21f09f635a2373c5c509960eaa371c6d5109d1b861d885468dbf071424746d589da27c235ac1310cfd1abe0bf81448cff0cec33f866a8d5b104c6a9437f86fe278434a85971ca51aa64778944842f13ac28341cd810607320cec24d033a085a353cd531cc6117421346a58aee365a34fc13116be33ba34ec66910211a460dc81c3005d19a6334882f0686204a324c131020219240aa468b86fa1a5434b866f0dea1da233ecbeb0db22fe2335c33b062119a619e833b103519765918e4f16e119666038bfb0b1a302a328cb9316a6049450e425184a2093c5ec464f9c0620a2321cda1047518d662781f104ce398a319c14b194d18be43788708c5b0cf472a462981f2051a24bc4750972125a310c343193918662da85af1235185e5818ac28c070ffc53d441d883a284228cc32f0a31034e0698e668afb169c2be4097866a025a2cac4f30e0d062e27b818a87b700cc327425b84b632f2137c5f707b505ee035826e829305ec0a4459186c62bd22bec47f19f115662dc870c8a73005c3c844d38b5e270209ec4d3027914de2fd8e208a4b0ecc76a44c798ee35bc21a40418082083a248c0cf1b4111ae02483b5085a0f521c6c383071a1752230ce79182509962d085a904c9115619d844887af17e41eb41ef83de06c2224c28b0c6d11160c68ca6885f07b44ff4419958a296a20bc5731b2d10562b2855f04c61602207c22503610fc65db8b73024a29221f5c131031a0cec6568db106210f5e1eb85f0878b0d441eb8aee825717e4195883a807f00fc1e2869d00f9015e02b805502550fa67098c9e87cf09f41d243db8b86133c2be85ec87af17e41cf839d0ede17ba1d8c3bb07dd0ebe0508d5e875b033c045438b8bf6387a1c4cd1b0be10e1e19d834312d10d1e2238de4866303cc21f8e6a86030cbc1108a05141d0bc63e881cf0a0d0b6e19a81cf18c50b4e0768173028502260678045011109961dd83f284bf23c447d42538aca08fc22e8e3483af0b4c0eb424b805a089c1318042848f0884197823e84870cec0c68980845311ec6ca421b947a325c4ec4215866a318a0f0c3cf091507760c68e22836b16d42d981b5122a16c44da8a77136506d60da81dc83bf30245fb830d175907762d785b3136d076e19a8dc683b30cd40e08662839b08ec2ad8434836b16cc2d885731369068e015801b0211066e195839e83332e3c5468123169905be27984ed0aa904d6126840e826710942af411186860a2c0898ca481f706cc6df40f784421592056c4210ac9025e0e6810705890256218881d086d024e2d485a105ed02460e28504811f09a46fd40058882030424f81350c8618fc32c86210832001403e406786620c0201cc58108ba1592006c41b1b2d001e0ef8a9113a21ca4003800d01aa2a741248aa1048a2a6c1258aaf048e2a6404b81df1522274401c8aa500ce184c74f84931a85))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc6fa8dba953f2a7c52448119022122a551c48f1076354a550cdf50acd2a7e5ef840117c500e601c8560953b31dc2938dba891b34dc246426384c6089a54dc5610ac601e425e4a998bce172205dc0bb01862b0254bcdf507811d1629583bb03520ec2165c7450595297615d848b0a4a168c2d383f303ea29f2202c40118990b6e16d8a970816101452e4a9794ca101c6084a619376271425c89cc8efb1df454c446188c22a5c7468a609533299460c840118292a5e73683f914b91636089858c85b730645308409181d014e16d80528b1b2e0c5bf858d16ed1b5e36b85cc952b0d8437349158b8a063a319cddf033e2452316c62d0c6633ba549c3430f8527d608683cd13ea07440014a4d9baa17ca4c0cd0901ca0f4c409471188ea29320edc33b0cd6052c4c041cf863a16b204bc711039e025c0ed8d0907a62092548c3cb10492a3608d89e89517168c1d548f987fa299212cc25903e113c66df8b5709e20432178c845105a11544104097866a35d417885070b52025a16dc3cb07a6122416d487186a221c224bc5b9092d0c762d2831c8ebf0cbc3af478d8bee1e32277c4ef11f11c8e0368722923711ec5c5425384a615822c8c0731235039e0588590807b00f4073433188020cc216dc71105b505ae2da8e58800b05ac0024a83962a2c5a178c71105e121ee58a887a8ecb154c3b24a7f8202205a52bc32f14ad1b862d186e094f707ac138820694ef119c21c4a5798da295a53acc3f188a0ff45454a63985629c41fe8c24863b16ac18e8e8094bf121c2d64a358b5611f423d87c1058524ee40d84e486e3029c1b8492192fa077442843658b562e2c1b247bb85f61f04163436585260bec0f0882486c70d941b187ba9233044c24d43d78b8609bc1eb45e382fa178a431c5b50b62248232ac8630ca924162d88918889324144bb8449127524662d985b5123127ae4f58238906f152c41b490b80ce152c485431d89960c741d5476589d636623a2c7450eca29d42028a7e8efb297c530840318250f9e2d785dc87af0f5c3be886f07cd28c63e0800e89ff13fc4f64a2999b63732005c0930015289e7318d530af2109a500c3cb1401289623d8a1d88fa283a033ca1d00ce152427687a70aa2152c4494a1d80ce15246b085c703da28464778da31c89198e0e48662941f072c0de802e94130d4c17a44f189de13c417d4a0189d60f4c1af49f38166118c0cb84e493e3100c1ff89f293db120c2d649eb946208f247cc3c90a051e362e2836909a217c2308ce3f0005183e6e58611034114fe2d384ac89eb11e42d6435f8f6a24521aec367016d0bfe1ae835f016d0bee08382fe85ef150429f845f09e9060617b82fb030213cc005457d9b3a118c2fe42ff820a00ba033c06703ad066e0ca830504fa0e6a033c55100ce2632085c34b0335019e2d982ff0b8e1544510854903da0c1430789e5106a250470188cd051e019c2be810b132115f62be8d0a8bbf23a4701895a85ff171c0f6855112ca27943c6829711f20ce417f889119b638f2085c4b908ea0bdc17d83390216177a4ccccdb05fd2656279891491f3327c37e869916d2162c1bd460f86960c143074067851e019c47c80eb05f523e63e08e708f2b165438188ca812b107c04a459f8b3e0c44088889103ae1ee41958277130e088401a8b6f09e6159433381c30aea107c1a6887a8b3f0444188859f112223344e988f90de619bc4848283054e06cc739459f93a6279447c811111221bc462e82210f2a167c5a389948f2b08845b7856919ca167a188c9e5062224220aac15501020562188c83514022592088c111132d0b461a18c5d19b2327425a8311025e0682088c9411212274c4cc8111131903261a1828b0b5e1ca462b89f90de61bc437e879502ca1a0433b8699089e19841688cfb019204d24f2c9d3133123e62e68c9b0b6a243a354c5750aee02da1c3c6a911f21aa41c3892c91df15d471b84591b2d1aa6354833b11de243a3d1c7a31b2d123666d848c878b170c1e249d393a6320c44849d38f1a17dc6da889093a306345c4478d9282265c4b28835131a316c0c689d10dfa1a641be889106761e324e8c997106a263446685b31c0525a62b98968938303f40f0802e936f09c44dac279016d26ce1c884e484cf099c105496980860fbc41940af8be605dc057495f814602cc0cb4935866a36da174c2e9040d21c61ab8b0110e102762e0809c91eb155410642298b4e08a2370c5a70b561b8231dc27d11e9000e001863a8183000c060477d80061df223fc00308fd0f1600183c48e1b000c386469180061a4238ec0030e390f5e00183d685b7000c16d421580060852178c00305e1067e001819e9253000c64840e180060382047c003011d246e0018a08922b000c63447d180061f4247ac0031a511876001861c90f7000c59b4273800609ca438c0031bfd21be0018e048edf000c3b7483b8006331a417c00319650d36001834c904b000c646481b80062e32409c00318c51f1e0018c888f83000c5c347bd80062c42375c0030dd51a8e00186a28f77000c6f5474780061d1a3dbc0031b4902de00180b6805f000c01747b5800631523d8c4bd1b5d1e8e63b85468f3b06340808e768f23362c2584583899610842ab87f9096202b42d1858307551e360ec89088f1313cc6f647779cfa157a254c5a3077a) (q (ReplayFast.packedGroup 6 0x2f141b6831307da24d443040e589e6372c24585a308f629f40f381f503d6039419a8ce711de1c0c00183ef0ac2357402882cb08560ef21b2c117178a0c440648025091a0cb42ea84e30aa214c208bc489022d0c4e63b852f1b2d045e01282af178a0ae418880c901bf119c27982cb090a31dc297855e8193009410181170192037c4d4891b079e339c10a88b081bf19a407240c9822e2f140128203001e18bc0128bc50a92174437886770de61a041018117001e04440fe80df09060c4c48d83cf0192339c4128429154d0c4e1dd80250a921744379868109e6080c00781fd040a0b1414085a50626319444e89e704260c3c4ad431389e6149c3d140c989e6003c2a4850b12360f3c6738813042a0d942e985ad0a4214ac6cb85611d0610b420d82130caa089c014814706260322178c2f1102d0c4e1b6859903121acc71183b7089224cc1898661026223f206fc4f3001e0db46e5848b01ca168c23d847d066a046c0a3889d0f46339c06f857707f2067e26b819e8cd30cd4458419f89c2061c40d4117804a080c5e282af0572045c2798e410a5604441b6848908ce18bc1fc4117804a081410181fd090a041408382af0e4e14840cf8025020a0abc01a840f0f76045a32eca77113914ce5eb87c108e114c632e8a1513ed0b0e538818b9782049c59d41178e4e0bec518402d805a298a053c84507c22132016c02d14d2100c610402d88120fec535402789f6029a012c02d004a0cb4013811103920b0a016c025065a009c2b38110804f009401682bd03162f1419683350376071c3348bcd056207242e98533022e172429880a70aaa009c08e80fd028a1fe426b877c8a63180c56b84290836108432a402d858600b2243c3d315210b0e0c5853102de155457b83d307962094161848718c114c60c58531058f1224161402d8316009419a832d178a159c2aa81d7058e2c6401687568a63009419a832d178a16a41498ad7014233c43e8873b04110b1e1b6862f14c50b066ec8e950341004e00982c2819320b442888210192205a0c5cb79004a339c2798bc5065a0db419a85d30222062c51a848b058206ec15888610d4a24a463b85850836108421486551be215842988b17058d195605883af16410b1e279850b0ac2148433e42c1804a062c6738a35178a0cb427983350586169414a8603023631dc3c482c70aee31cc4f4418b804a0cd415982bd178a0cb408388110316079c32a836d11e20b044aa4655978a122432a49559062300a160c025065a0cd416048f1804a0af4083832d066a0acc40881e703162f141e1889d0cab1954103481189e6339c3da88110ac21c0c6768206902314c4290820c8eaf2c6427c8b0a8cd3045c245453387aa161441d84f90a6519566b6827f01b210e212fc669070e097c3ab8654814f029c25e43bb866a22720d5c0b5014600e413f81ab040d06a61dd81a916d51f466b38c7f04111f0605a8a028f77010c44e4745985a30cc2008a728acf0724247453b89f2092e1258ada8a67105405a8ad68a5b0284051858084bf255412f834311e224c2294ca87081639a454043c1884a0f021f6ca711862100461543b794de30a42008c2e85a716a42d5855b1b121602163c5290421029e03b80a715e10b065e28860857f1594131855e856b14cc24742599c1a2c543dd421795ea273208bc5a715ee1ed2020cdcf1139009e0588b13008100965e2821717ae333c012829119a2045c63c81c9178a009c1888967131e20e44e8890c842f00941488cd1022e31e40e381c903762f1419182170832009c029421799a2041439384db0d7e0b4a029c31112ce243419f899e804f00941488cd1091231e439381bb05f6009c26b84611bae0afc1dd402799a212245918cd1020a1c9c63c81bb05f60a446e78bc5076e0eec3a885c90a762c442958b13041d00960298ab9178a014c052809b032e2c7424480a7004a009c0e482171349009e029802701522f14052809b032e2c741f7848900f201cc0888461086e11c2020c5550081014e15a8dcf05260704029811104b20b042718e2c8583070453d869d19ea12246e7829305f60a542d58bc506da2c540a385d508ce136423081870a5a0fb44da42b5856a0b1c16088110376071c2d585a50b520a54299c83b0c050ad62448107020a0ad40e487d10a0d0afe29582da856b041415f87c1056a06ec0888489090a041c25e85ad0b922c8c2d683b70a6a14cc3a285671be6083a15fcafd057d2c8e233846095fb041c57e889c964313542724b1d9ba227a257ec291104a092c57e4b1987ee38e43ee80b5035d2c5e60283ff180d02561e38094962b00ac2128a0c962702c404f827e9623050c5a441179bb2045c19149a584fe2692585c3f519722a8212cc55504b20832581c5790be52bf62d48adb10492bd62a589ca88b311642b34af189f22a6c0d4858095b7107c2b24aa989f2159a352c4f30d4a2aa2219c43311392b5e1138038958b167c4cb4a8f883e354a296c2110a5a081a202cc47080a2a3a560c5550ef92af624482ca930b2f442008bce8cbb1974093898487f32af41fc83fd080e309a55ecc2314d210046104aaf87ee0b2a556ce3308292aae21887dd0595096612c8210942b393c50a43f994d60fe45364aa99be2159251bca370696336c17a45298a52081a553c5211b2d2a8663b8aa0954b) (ReplayFast.packedGroup 6 0x2f1413280ff019205bc13f4265801e0abc14985a5003a1a740e389a904ca289a157c00f135200740e482c70acd01060e48040855b394472f401d801e26a400e83e884af13441b541a982ee17c204bc5d31d2a04740ba89b2803b003c00e8335040a383c4f3821f012e05bc4d44097801e26a404b801c82df095c2b3401d84fe06a4101801d058a16940b7855484ff003c4d442658796159a0e3c227191602c405a857b0efe17d20b7c01d0ace13b40b782af14bd05be101873713010326396879f0f0e1ebc1f587e2803b0324156801d02de13d200ec303065a003c5e2801c828b05140be817f0be106c62e98a4d095d0326181802d0b460cb40078bc5003a3a040978887019221e433f886c803b00740648886803b221c43c886d10161ad4456400f801e076419a8d310059003e00e8b79003a072400784f103570a3c0e483031b82159c2768a5f0b8a1cdc5e281b107960bec0d58aac801f00740e484f1003a07242768dad0ace1cdc0e3829118f2003c0fe840f04af0f2c17d41c7803a2f140e481c71b59090e2bd85f2838f15242e886f10cee090c3ff81c70ff9090e4338875048621fa125c5f70b56169430183b5063a109c2a780b3071109062f287768447109c2a78b02842b05240f141e788fe0f020d8cdc1020a041c25e828f18f22f1423c8b1505f607940d8822303222cc417a81831b2206820f1c4bd049600ba0c8c9e31aa212ba099ca9b00ee12f4099802e829302941b88af7023235e200ec01d051e079c0a485c7030307b40c0414983ce05246688c79037606420a4cbc50292078a0f5cdc104960bec0f288f48293007414781e702920cb410a8c78829300742e281e700ce0a3c44e88770b0615540f58bad02920be41b48144845b16cc2d889b881cb383407242158b8a1b241b08a2883c7007403388830ba21bc462e887711663004457401d803a2f140f141eb992622aa0f3c30303ce007600e802c83cf2f1418181e3805a077448288830b9e1bc433b82f110ee06344fc886a83bb170c2b98d9718ee1e220e3c7fb08aa200a0e0c4cb145e1afa0c8c89d0e4e041c04a82fa822f06444fb40e5897a13d2026c4ed03622a8a016cbc5009a00b401281c91b5a081408b8c3901ca25844c1892b051622dc4f38213061e1a0434a837d031a2152072cbc5009a045c0168b790ace07042448097116a039440541c1987225fc48189390f860a2c385867b0c6e25d208bc1c1022e2f140168b79166a07246d685490b9a1bf434c804d0ace122404b81c68383045c5e2802d16f207240268567166a36b42a485cd0de23174244809710c21f0c0ee8808822f2f140168b79039201340e08b351b5a15242e686f118ba025c08b41c1805a06a62448566822f2184361404d978a00b45bc856703520724007832d09da0a4408b8dad0a92013427888a0809b013439b8b350b9a1bf434c81e31112070401783c911450706148832d01da0c8c19c81c083c72cd42e686f118ba0134148832d0e6e078c0f3836f13b20ce419180ed10ce0f2401741e7966a078c2e686fd0d320134148832d0ad236ec41d80ed06460ce42c341e3809a0a44196873703c60dbc19c832301da0f2c01741e38ad62212072c86d067e03920e3c86103830df40c6880c83530a445e281c1044200d41388a56822f103c11281e3011903260c6880a811b0c841b98053864205f4193402d978a03240468ac503ae1554016805303820cd400782c506da16a406f862f08ce0fb206fc7dd1a5e157a029cbc5004a03240468ac5005a014c06f8025056e119a06fcbcd00a62b140eb855501be0db443083ec81bf15540eb82b70baa138c246853080a72b140eb8555001e0db44308a7116762f341f684e1062500b604680c903ae15545e2805303820cd400782c506da16a4317802d01be1f74229841480a7014c04680c90aaa2f1408b8469103a11b400d81c707ee003c1b681a8822f1554555889c80a703245e28053011a03242aa8bc5022e070419a8051058a2ae4120823f042a16a4138846705a60d141654117822e079c196865c83cf15541b6864d035318bc01641178aaa0b2c3ee843281bf29c461284071861023601282b9055e03242aa8bc501be07e46278117008a279c0298087011a20742968aab08d6158a08bcc4f0aaa08f40298489189e29dc08b8abd0a660c84430802c822f313c1328aa081bf009415d80c90aaa082c06f80731ada08b4138803909f213ec17d40df804a03242aa82bb04160ae41578bc501be122411f821f048e04442aa8467059635d408385c90351037e2aa80df00a7167c0298967133e266c41c80e5831a1bda06fc0df08ce2af206fc0df01460fd206fc7dd1ace09fc05a825715520fda064c0c903ce0cd423340c981be13cc08b80c9004a2f140f381c1066a38b41b28d7506da044461c8489058a120c26c85a503d614f42a183b703f229844f3855b1419037e06480250622044407282af0572037a188c32d08ce0c421b2c2910e4e13cc0e080351b5e088413c8c6d0d510c4608b80c9132e0094148832d09e60b2c52e8c771c8214d42af41e7822e22c20c5c1c11161045e5e28025022e186418883650aa2173437c86ab019203940f3846507860db426f84e10822062c71688608627049c5e041e7804a079c14a82ad0236347c29841eb876623bc1f741e78906))) (q (ReplayFast.packedGroup 6 0x8760f7883d11aa05ac4884143843a07bc4b6883d0ce224440338c9b05f2050c4a4429d853a0aea17cc6f30dfa19bc34086990c5905f62fb878d0b8a041c2f68e2f099e0d720a1c297113a091c4fd8dbd0f3600d4068801702fa050c3b484c9084614fa166c79b149600d20e7c4790aae073a013c2cd004d087610e81ef19062272167c85102d6249210ec21d03de26aa10ec2cf04ee003c0f788d5006a0872178c57b0bf90b4e18281ed085e30dc68142cf83de2272163c27d04ea185c05b42c58bee389a15dc4fb081d0ae623c8b14839313dc0e442b789f22b6a15ac91b13810ace007876a856317e41eb4293814627ca133c25d04cd0a4618f871281a303442c8425f89160144308425783421fd430742539466275a125c2210a3218e2111c5730e2908762d789491c0620f20ecc0f70ed2109a045cd5b08d20eb440a808b1b96076210aca13077d07be2828024828f0a5c4cc8322804b00940a385c50e6e123c27683d307961f1c4f6414789a6003c0a3884303de085446d8e03129d07be451814789a606c40a385cd0de23174007821d042a07bc111893d18022622111c8c1125a380c41341ef83de173437e86990de2317437c86db0de61a0433782230496252c46b862d107d092e1f08c010d1a22f440f859b1c01088e497864f118507be2e686f118ba07ba10ec4d30362051c2e686f118ba003c44c888b043a227c1118c0110e908760d8848f004a13b439b83cb07a61f1c269888b1132087401785cd0de21af462e889f07c2125c44d87df096a28ba111c8c3105225bc2b58e010b36293a10ec1e5081d0856024848e83df25ac4d08c01128d07ae23a860483b317ec5dd84e483930a640f741c1986e340c17a4147804a07041828505091e0f2c1c585fb0baa3204276814704ca2ab414981c9016600a41c18b30828f0c141ab814683930c141328206838300941828505091e0f4c39b83cb0f8e0e2c2fd85d5190213b427a85c504ca07640e08cf1070609f44ff8d9103421c6c26680b6838306c4276848f07a61cdc01283cb0f8e13d428285c5060a1c840078e7507360ce41a98ad7005205040d084b5059e042425f884281930e440a0409787861032012c025190200942478dad0aa6032404b85c9071613b423c84f507a607047318e07056a03e40d084b50362228c074856b113d07066d68553004a123c06480970b920e2c27684790c06108c27a85690b0202c462081b1034212d407488a2812f0e2c2768097039103260648dad0aa607020ecc395040d070623c8e81025e123c40089050362172c3798647004a003c0aa810110b1037e1a8832b0bf213b457c87170741032601285f90baa00942478dad0aa60324627800f0362037c24783cb028e0e341034147819217e41118dbb0af2051c1cd827d0d4611c47134147832606540c540df8aa60cac1e983cb019217e427680df0e420ddc38b83810726088c6dd85690af615e411380290212051c08d87230ada1aec0ec81c10b3220020ecc0db1c4e062a0e0c46508e202e448285cb0df2182c44f8593049232d4400888b07be15ba0ddc4211d0603dc20a846301661e420d6c32f0442094a026c4211d0602b410f802f08fe12cc3fc80f90ae10096012802d879a123a012c04d091e13b4016800f004a1cdc28285c909ea06b401480f90c6a068438d8309099a26dc10341ad88f201241508a0d043e1d4c211852d18e2190a05acc05180e100452d404d891e0f2c353800f005a087c27687cb091e0f2c39b8309005e0094024848f09120db4276850501be2ab40e480a312be18a407a8da104be1062024c9fb0092091a012c02d016a11e427687cb1b5a123c39b8d31063a132c7408751004a108c2ad81ad047607ec4db813b009906b638c84911bf902d66d68553005a123c1e58a27001e313c69883090456081a016cdad0aa613b40d88dbf005a06ea04bcaad052602d40d68038805b025c276848f07a61cdc1e587bd1b7e00b204bc4ed091e025c0e441bb978e1bc462e889f114621fc32d8866812f34c427681bb091e36fc1e983cb0e6e120c244809703b2289c0e0840f03aa398c2b484ed1b7e06c42e886f90db6241444f851f11320f8444541d9844a0c6c07e802e837713b424781bb0393120c63041bb801e0cdc69841b18a9236b20d5c5731cc5062e39b81068303135c40d83670755052627987a2820f15ec2bc80b6820b17e41ac857e805b16a4125848e804b06c4731401381d632c2007c00f0026171c14780250301003e009802d0bee38b40078b791161009e2fb85731202017438a821d04ad009600780250392062a012c00f060600b42fb8e2d11621414009c013065a009433181d903550096012802c802700941488013005a0c0c0ec8bc5020a041c0a48027042a06ec27881ea8523009401683031b82076414842af982a23e4608429587a2141a012c025066a34c2148c1c9035500960078025039222c2012c0250357003c45840419af617ca012c4f10025007656089d28027004c148801d008231e2009c01d002600940ec889d003a004c01281d903550a4e56b80b5155909fe3e989cc84cb07940f48ad683cf079c01742598b4e13e41ea848a82df15942af857b1be1032651383b51aa5004e1578295052616ac00e80c904b2383419a82b10566004c243889c81930abc1478293001e) (q (ReplayFast.packedGroup 6 0x1b9c493435386ce0d4a1b9c47907410d9e151836112fe0cf4475879d10a50d963428e5486c3320445a435584261ab42524353801e23aa1a7c5bf0b6e24aa1a3c441088e312212dc4ab1cf907ce1d483470d3601f207ec5a70b5203f20d7c00f11d102a600c849480ef07cc03b840307fe28fa03bcbcb081628ea03acc1b14ce100460b4073801e1cdc0124015801e00941a7800f060600540118737021201cc70d8303069e0d4c1ab807680e701cc03a8357060a096c25f872480ef02a403c80771aba06ba1a7c305001e009403b802300f2029408c8d790ac90d2e2aa81d716710c0e14b8b0f001e009217dca250b5902b627687cf065e0a441108daf01ee2a3c43d87bd13be36f41818c6d05f631644ca404989da088424781ad015a0122196c98f111a2634193c4ed06470714179cdbf03dd0bb61a2808c85af0ec42a142bf85ae0c2213ec6990cea1a1c316426591a633ac4a242458b9a326c122424d92ce264c4cf88d11072250c09887aa8497267c4b3833d128509162d8899c844f28bc50741f3930a290a0f1c5a10b52361c6bc40f98b5a069c07c8928818b03141fd84091475074e0d2800f03a5070619785f904950586491816110d906ee6de85a901ed059e63b864d179a10c20b0c78702150236197829109da1c0411087cf056e21ec3de82691b7a31b40468c59069d042e36f83c9012213b402681ba81c7042c35b80e282bf028404f836a82bb171426a410b887a1bb2066c4db1b1a12ba063c573029103165e18403147102c620583ff14d5022e58f8a3f02462db2040ca1f175610045d4405995ba276c2008ade804b0c1402c80b100ce002c51b80c519020e0401280cd17ce072c164820f14ca37cc5fb8d1d1986184c063808b15c20f6c040882f06ce0aba040c08107322efa063c0c71b31033618281cb040213f4280832d04ca20ba012c305040e00946df80c7871a024a058c3050162002a062c5c506ae07046ce40b199020e041da4059860a002c0f6810b00ce32041c58703033601640f480b1019a07cc06280c6819b00941e68508818f299402a8bf706ee0cb45ff8d4f0fea09145c08bad02ce031c67180cc81630c140f68c8103ee02c4012405983da079400583051a12042c0338135039607dc00187c709fe0bcc02c4135821a0092085c00b03da0c1464083b4818f2ffc0bd8cf315c102ee2d1836080b329945c08123167100de0a189a88017066c18280590bf600dc58381ed00160d541a985c7064e0d2c64580bb04fa0dca05dc3050bf62c1c2e3832703da081c0e9801700960d9202cc00b006e02ec1a58355060a0b24063863b0aaa075c21d8be7041a29945df80591be6030c5fb806f1a3a093466e8cd502c2057c5c08cdb1759031e2aa820e81770d2c18282ed0aaa075c0664037871e002a018c029002e074a005c5fb060a2bcc1bb800b02160e6c13a80370a16171c0f682d3085e0c9c61b84e519b6089c08c83910166057417881e3057e0fbc01883cf0c4e05ec09a80bb018e058c36c8bf508962fc20b1cbdf08962f9209ac2c91492296c50f83a314a5031e16480c70dfe04d41288bee818f2d545248bdb04a2343a01bc305073609d42fd839f02162bcc2aa81d7177e03141828c0904ea0ddc164803705ea08345f38cdb190e2eb41d18bf6818b10ec1fa8581182a113460f40378e062fdc127806f14ca07cc5ea80370186058c0638d0f0c9a049c1918b3880170c140c984db09c203142e381ed001610ba062c1930bf60c1457980c50c760e542aa81d70876302460e8171073a0e2c063439d85ea083429c8118818f299402a8c19018e1c0c0f98bf717aa01bc1278e93006e18540798eb5182a2f3416d40c58bf60c145798377073a0cac2aa81d718122ffc1078c1d1832299412480c50e0605c4220805517ee01bc65a43bf80ce0dba1ddc0fd0c4109fe4e6827f0d1225621dcc6910475013627687cf00990ede6eb87dd07e60ee425642658212353c0148264876b2284058c3cd16560e2c0cd84ed091e2b5c13281cb0162353c417426584ca282456b43ad89da00e21d0c4211419011e0238e28872714a462543838aa613ac2778d948703171c2a981ed1422358215cc47909da13d415c87410f8d004e2e3801281b7020c06d437389e61aa405b84590a8d0dc60d1852486db04044054369826239521b3c1a307e50d9608c89e885e3068c48d429985320bc21b1c0a3083611b401043618b4e16ac4544341868233021aec2970f350d3663b84c7086d0d1614b83610f350bc60dc86e883370d5c2be878d03360bc405b40138026291215fc5c709e60c9c15f433591de25a20c0c78d0b8a0602196c1931ce9010e1e38043083e2a5a193c02905320794658432389120aba190c1d3034a34ea18fccfd07b50c762aa8aaa8637010c2b08225005d0c4e568851715c9091e1978221006a0bec15b829f0d2103461978221048e021404182b700e61ef443d805306c6041c20d8562806b0cbc1108035048e0adc03980850f7a21ec3e080d0862316d42e686f30cde385a166c247059a02143de408d84420232125c35104950c3e2b48b6e8523108407b875f0b4e0a42181c2210f361da4333834c85f708845b7857701190aee245821d809634f4084404f9062013a0a1c00f03de235410e81ef028626ac033883d1a62227419787611291) (ReplayFast.packedGroup 6 0x19c64d400b817a24240598965178a1ee400540bd85922b12059cac5001e23344f28891130e02f40598940817b279414b829106ba36f44c88339025e2e1419640b3867a1e7441a40338ae6170c01980bc80bf030c02440418a620b7c161401d92be138455740198bee132c02e800f008200746fe801900be384426580b30f1a171437380e10aae11e40d087511b9613d407c82bf05d102ce007805f0612007400c82c113d1027e1898aea811f130c26083dd089e311a00cc4cb003a37f40788583003203240d0401988f217dc02084cb1c9a00746fe8e11027a03842bd8a950aae03c42448109026e00643a081f117d90106265805f0aae17dc48a818f0be6168c7408dd50ac1007600e85c5039d0076047801d099617dc2f983ab0b463a040b98e11020d007604784cb0756168c25687dd001e010402f80d706120072047c041011e017c04f80cf02be160c397889c811f017c06a8ccf011d027e0bb805f032d023e06a84cb0bee0eac2f985a304ba12b422e808e8083017c26585f7013e035402085d5065e37bc2f9825d12be023a020cd670081027e02f84cb0bee027c25884ad02e6168c2f883890632175204fc4cb013e017c2fb85f3031e168c7408dd51cc5027e22e855b0af6109404780cf0bee17542c1809f03de071402f800f1c22132c1138336813f160c70c88a0811f384426580c1011e2a2c740405f9c22132c2fb80b300be064c4378195048602da02fc0b31906132c02f85f7013e063c12985f30b460d6c43884ad02821fd429b80291ba6398c015409f899617dc02e816300be0edc265809f178a14dc06c8c831b3a0b040d081cf0fea179c1cd81650a62080c0a188b510be229c436889506da0f840898afa82cb05942a8854b106e242c0b588ce82cb22d42a6898a82c7160c05984711bf903666fe80b301b2160c23840b38996017c05981631bfa11443c841638bee02cc265805f0f2211741c785f282c32f3c5e483fd1485053e012897a829b17e4725413788f212bc6e58a5913f9048e00788d0823716dc2de89c28233046419b408180b202040a7851281d321f444b836f01d22a1419e84b5111e21cc51781e680ab093412286f30de219bc62e826507ce2a141c3896300aa24fa08cc2ff14a903f60ca8193020a09bc05b40f799ea2d8c24540f582c2247a058c3ed0162309c2018a6c81c7120412d40bd8bf215cc082805d0b8602f206ec1c50091030e27680f7037e07445028425005d02f60d5874d0e061b8405e40a58b621b5c28e408987c613a428d407d93ba239a02ac33d077d00fe37e86990b0d00ce2fc85fe804716c41a7401f814a05fc07e802e8027005c14f8dbd010d00160098bb7000a13845f1400586c2004c5db801f000a065a00fc02317be004c5db817516e605e45f2849308ca2a7c1964005800a004c5db81931492007c6718e291652005c091811916e5007e1b08013176e064c00f4023800a11940098bb71492008c0198b2918ee10c404440339492008c5ee8013176e048c5b9817519b62e7463b8d5917c2117c5f2849f01c5008e0028013176e0d841d980231652048c5b9817501ea047405d8a79179a2fa4291858917cd008e671801f0166368a002c07d17ba00145b98a4902461224594400580aa29240028465153e004c5db8acb02ea0464011803f006500160098bb71c622ca45658cdb173a053c0ba811901ba01f45ee8d4d18ee2f940028be080ab01f45ee820f1492030c5658013176e1224594812316e601545ef843f006700cc35c4055876603d42418054818711940098bb7041e292454f83b309061224594812316e603d402a407d8722292418f8aca80ab148c1f9403f888611045f4876f17c9004e5248189024e0fc459480eb00aa00fc08d8119002602cc1fa403f8312049c59483f101d6030c5ef807d173a12245ee8b55074e003c08480451596053401f407d8312336c1f8405583120d9c5f2812716520fc40618169159600cc1b282c905d60a5c147848917ba0e041ca8bdf02c601546c88b9c80ab00cc5f28165018605340f98be117b600cc5f28055061a01f45ec8251026d01f6035855b17d201f412a8606872b336c5ce814d03e631dc5f0438189122f745aa840717c6068c63543658312049c5948cf507e10c36186848917b90c361d38b0d07c905a60c4812716520fc467a804501d60d9209bc30d00da12dc186806d026e05a431f8e7a86cb0a3c08440f581ea1c7a1b0c365013e0284051836086cf2edc1b38a4886c31edc5658a4906c20c7e18f86dc86cb027c1b243618702028c1b08da317b90d861b08be30723101c5244381953e0d8652480d7176e027c1b0436787e2049c6c08b2886cb29245db836187e2049c6a78b2886a706cc0d8402b805616146e58426809b272445a804d12ba0d843fb835305da26b21a9c9c9116a01344ae87f7015a26b219dccf113d50136429836112fe01344938353139e0d94335812f0262271c26581a0809b0cec19c8853001e23ac026836506d2271a026c8b506a6273c18587f7139226b420e804c86cb003c4758683191e33bc67589ad01fe06cc08689c886770cec4298353139e171400788eb0dce0eac4df89c7096a11d4098836509410cee1a989cf0b8a214c1a989cf001e23ac19d83ab138e26fc25a847502021a7a19dc353139e0d844bf83390676)))) (q (q (ReplayFast.packedGroup 6 0x2fc3788c5d015e1ecc05c835d06720efc3e18092817302fc3798681017102be05f86f30d0201e40078345015d02fe02d80d700f301e439e82a30eea016c03487a902061a0c057808d0f4902e600780ae8163003c39840af8eba195c3c5409f801e1dc204cc1b30fad016e3aa805b00d21f2408587ea80b71cac02d87ad00da01ac3f08099031a055a04cc06d00e2191436284a508ea1f52049c30f0d99023e5da8b9f0a2e2eba045c51715750206036806f02f62e843db82df0ca101e6007875c80eb19ac3ac405b99021d5202cc6cd00d601bc02c805b15922b342ad850d15a50166366805900d601bc56c855b013d016e035850f0a222b9c2ad870680b301c40358ae3159d0156110875f0376178c2b1403d855a022a01cc36d10bd00de4de8951067a25ca002c3330ba638b44af800500570dc41f7401d937609fc4e2400580561b540158005003a105c19983af12be1554270843504621edc02d81608057001400e84170666257c197868f005608bc3f2856513a6155427c82cb03860f52015c01d0ba600641978e2d0312050c37188d9134e19244a6401d8666257c1d78005142e138400e822f046210d40a1804d012210d401b401d800a0ccc1d7895f0a1616042b18231003a138421a401d800a0ccc1d7895f0a1616042b1822f082a13b401b40058ba60ccc1d7895f065e38b403c800509da1f2c36f81c5064e14143d386d51c661b8c026868f08f200640c883ad0b020154109821f0266007409e81fd0c4a0ae4064895f1c66006401587450ad626c2015c95f1c66006407884910912366c09780e3136215ac0cc8171005604044648799117d00ae0038b4516662cb401e8b26803b174c1978005064e38b4199895f0daa1b7c7198019038a14142768055075e160434784790322013437184910cb2092c04080751b1e15ac05f8512800b0014199832f003a04f408884e10ef9007604980af08420074015800500f20ccc1d7895f011e00e402c408f86660cbc61a8eb303c6015202cc3330ba602bc04c8e2d05e2084410582d90b5a157411d846b00b100e62e98333075e257c2c080990d6638b4178832f186a08bc0e180390f8e139c6e681751c62337c40d80b90016075c19785d31c5a101408b8393016217644de82fd011e172c37180bf820223b2047c6f10fde023c05ac95b03d623a204cc333075e257c2d085c900aa02641178038815f174c199895f065e38b405784db019a068409d825681330844172820a803b024c01580050666174c1d7895f1c5a00644e980af003a171402d8c4f027a08bc1158208803b174c19983af065e026400e40af9c66109c0d1848a80b7175c2d085c50ac2341c09e8a990bca075c60a8c0917ee30745c0805b049e01bc22581710926131436886d3199218ac10c80b90182077a00ec5d31c5a0bc4199801900f20ebc4af832f028a02d40578017017e05dc40d836b003a1df414d848905be0eea05fc5d30e91024e01580790ba60ccc1d7895f065e168c23c847b08fa0ef40498099015e02d63a3870c815f01e41dc87b70c4e058204cc55b09b602ba049c5a706660ebc01c821f04621ed41e7807f89c210e202cc01d0015015611587828057001419983af065e13cc4198c3500aa08cc0158d17027a083202ac00510660ccc1d7832f186a13cc0158d17027a083a015c1ed027a0164088400586660ebc0158005065e01540fe855503da04440138c3500b318bc27080b480ab0ccc2ad822b040e04f42aa803b8b8e0522015c4e1000a01e419983af12be0cbc015823b019e1edc2358cdf02ee00ec0fe846113a604446bc81ed007100ee199802b0476174c1d7895f0f6e05dc0678cdf1c5a081c09e87050916068c022809880570ccc1d7895f065e3acc3a3820503f6155417a822302ca0442002c0790666174c1d7895f065e38b468a8233045e06e40e187b50dd6080c27081f70366152405f8005065a274c0888c35186e024c17a85c70ac238c42b4802b08420152002c46100b21224289803b00fe187c30d86150cca07dc002819d17e2294c0798bf282cb18bc05a40998f8e24dc2aa408189120204371408f801602c4202839302e2113c12a85d9011e1fc404c4163840635820b0c5f709a206a4162414b9caa052c677415f89da15841d6852d0675050611b8cc4827b003c18441358b2e046e03385cc820716d464786f5147a0d4c2e640ad815a070417640f989da3662062c0c502c10036006896880bf1cdc02f40f18b62046a074cb5713e900362ba800c81c313b412c40c38b42090205ec4570525022605e800b01861cdc04480e1015a2252070c0e1112a1cdc27681c500be06b2070c6df11290226181806701d207bc0e281bd065a225c0448d610aa60382044c30303de06cc0338737065a16cc2e686f30cde0a9c144828705561bf434c86f118ba1be436d8a010e7e1d0c43e88930fbe15ac3e1810304da05c425d8089068103a619683030e6e02b40338383079a03862d985cd0de23174552873709da2cac28381cb112e03a42b5889281b313b417940d780ce174206ac1b301fe141409a40c380e60324033832710e6030c0d98505048a1bc462e889710fa300444940c9912a1b544c540c3981a225a05ec00b017a399443240bd921e15244868c9b0de619bc48380bd036600b205ec779055603fc4fa88648167) (q (ReplayFast.packedGroup 6 0x218c2e6886b0de21af4379800f13a600c44248845014e11d448c40318cde385c42e400d8ae600342e180310bf217bc1a88794801b09bc2e180310bf20ccc2b98e0b05ee339c07e8071074a07d4006814280e309cc13d8070806315542e1803106ae0b4c6ce4031801e155403a814300f2080c1008031078a0c1c07e839b06b6047c10e89e880f30ccc10187c5056101d62aa826f00ea026c5618c8310e101d62aa826f01fa01d416282c7029a320c0ee407584de04142e1846f103601c6268861c80df23cc70b882080db170c063406b84020e6a034cb3f13de102c5a1403d807a14c403b840b07fe1a844f74061852a07ba02fc881068a24c2000c0010c55016e000860080b33364362813106aa36aa029c9010099012e0c585f2808b282c433403380322732004c48902c5001e26b84df001211b4270846f08ce0f340a084370daa03e40fb84fd0eca012c5ab8477021203b407580330ab6001c0128118800f001c2e440338ac20c5c2f98b24801313c415e85d4800f041c54c81868003016c00086f301ae0004379805b18ae001c3c080dd0e69001e02d800700121dcc00086f30b6a17342a487a10a961e5c36680910f29002600086f30cf2016c01980090b6a391c2e681d50a92011404f85950a961b32022c06f00b600cc004806d0fae06cc00086f30b6a17342a4862304d619e472381d506ee0aca004c0010de6016c2e8800f0eb201bc03687d7036606c43c0400780021bcc02d8007193601b4037803300b616bc3cc80010d2a162c67d400780021bcc02d80330ee6326c38489d90d2a162c5de4001801e0114000805b0012001c1a280b3023616cc3ec4007800e06cc022800900b6050c019837701a200d2004c681006601b4004805300ea1d6a029c00900021a0402d865718ae1dca004c0010d02016c08d85b30ec6195c3c940078002016c003800900a61dec3378009008a000402d85b5147a17342a4876709da017c6c981d88013002402980450cde00cc1bb8069011a0322029c045000219bc02d83450166046c62987708013000402d8007800e1a04337803300da0022003c007023501163a7805b09da0bcc0d9800f000219bc02d8731147a0a9c09a873480130024335865700f100263ad8a3d0ee5001e340866f00da01bc2cb8315054e1d6a000c00f000e00043984007800e00043788c5d001e0cbc110803300b634c43b187710b66030419c833f06ba1d62003c00f000e0004340803300b601a4036806f0eb6372433583150ee21d6414085c5012613b417987cb0b5a06fc3da400781620006340865700021ce4003800105461a0400481b3005a02ba004c6810cae0a8c33782ab01fe02e4057400780021a0432b878e80031b1c3378053001200040d982ab054e03fc2ce8dcb00da01c4003400180020262004c00100a6016c00481ef0e9d002633781b3054e28f4140874f0e6a290402d80670a0201c403580cd15d22b8463b828d00b20b9427f400180a6016c151866f00d601bc00081b3147a00241e783cd0642074c3c0846b00ce2b641018ad4801319bc00081b3055603fc48d82a70b3a01a42458dcb08fa283c02240018cde00041e7848f08e6002421080458d8e03a2004c66f079e11cc3638437008a372c0744007894a1d2a000c053012a19bc02980f101ca01a40718007044a00bc3da828300da01c407680eb1cb60204671881d010e35b437280a300022e6c6a38060800303ac076805b00120004036855b0aba0bcc07787810b8e05743ee86cd014a023c050808b17662d745d88a2d09260cc2052c03300da0b941778b95174e0de45d240a180da2d4450d81251721022e28b8a23173204945ac408180d2089401780ed00660ddc036806b0e462adc2ad855d027a2afc1af80ef0d9a0b943ee808b1565001e141859b00b601a400380a1010205ec07684bd005e0bcc08140a180d201b4038806f1746159407684bc810301a420d842d091e1e04052802f01da021c372832901420202003c2830b3601a4086800701e610b40018103814a1e02079c07100de2f4c1528b2e800f01ac0378ac7054a001a052c05b00ce01a4014829d09f6072418d81d50d9a15a405240f180a619bc15480ff01cb04343a740e38b560a0415480ff123607843de405380661bf434c866f00d2088407182b7059a0cbc1488033044201c403781b305560a9c07f82811b7a1e6c029833906fa0dec135872f0f0a1fa4245842d02422dd2071c66f00b6038c19786f118ba01a407885d5028606cc52c82a7050236f43cd813f067203943d885e10ad20f9c3f840f180b603c40d9814281e319bc07186c7054e1674074c06d00e212943ed40e3809206cc15582a701fe0a0407480cf80be0c0204cc14300b5024e00780ae80f3003c3ac403380f20e2c02d800f00661d9c19387308067016c06780930066315c3c04033819e016c0498099064e1cd42da809300f2016c2e6854b00661b3204cc05b01321b3459a854b0b99026602d8c9f00da01bc3f887a101321412067c05b0126035a066c07100d601bc574855b15b103263c08a3d0ecd02be3588766812701e40498c81015d03062ee87c30ad2240436640bf844202b40af40b981d21e3a057c05b0e9e1cd427682f30de619bc0d985fb1b8628f4398409380f21bcc0398681001e1d9c32b83030f2d01e639e807900b6) (ReplayFast.packedGroup 6 0x174c36a800b0912120c2aa84e30092119c26c804108d608fc14c80270aba189401e4041872601a403b8067059212b41a38041007a049c3f482e31512291c5288a2b019630ea01fc6d50ba600fc0058467063900fe00882991682174c2798011001e119c21c82f1007d009623c8000801b0044006800f15fe009202dc00f10b9015e0a186ef1291010e1a28010806737740014027805e12f43da86330085007625680008027003c473884f003a0004013895911620e2c4bd832f135234c400940278002040467781311c1219b40c686c512f626ec4588c991906298200ec84f02020a8c3f68033003a2564677866d0cde0b4434a8923088a053a00ec8b1052226a2009c9cd06ee127400e8959065e1fb41108027056e016c02b826b04721cbc0418691002604bc2ed89ba80b70ce419f835d1245015e55885b9137500762eb830b003a213a024c00b08ce1df201ac03512e9006600c8000806b20ac4b980350ba21bcc0248977001e2314038810111f61ccc02f40498cde220400788c502020aac4ea81b3009224c202ac0310cd9013e2098436808b0a5c0674011809e00440e28055008a013a015c00b05b60abc229802a80ab013c007801105e20f345ab800b1ac2080c0e581bd0eca000c68c8007800e1182029ca9d1549013e06c8011809e014c00888fe80a7003c02a8053117217dc48b8c5b0de619bc4358db500ad0156029886b009e003c00888171172249402a88f305f2327a02ac011122e0cbc008892518b61bcc36385d500aa02042098911025e0a44253800080a70044027c053009e0034167404f809e00046408053193e1bcc37886bd00b61564452405b8cde0e2c02bca7f140d013e029838b00b61bcc3378a0700a60e2c02d86f30cde01bc006804f14fe0d0c0808850809f013c1c5805b0de6014c02b812f0d25016e005800d0c321fca02bc66f0d023954037404f99022f1423c8143009e0aea029cc81178a2172028c54d0015012e0f685c7028d009e2b4856b00a500060058001138a000401381c51159009e000802d134d00060258051020206d4013818d0a8a1a2c4f085cf02d6380c70082490de61bc437d82870512191c35e860d00ae04b409481b700c601940b68153027218f4320863f0c62016c32f8001022a0f641a484bb1d11009e0da802712f215140d980d880a3003c471885b064e2382025c84b109213b417981c5100900fe042835e804f005401389c5004e22b401386d5134d009e640802700161544025807110d1009e48e8027006b15440054027801e238418888488023003c008882d02d6231a008c0270a1615541648027007e152c007801111ba142c005816700a100462da8027006a00fc2a585cd0de61a044d78011036601ac42281db12a20344452406b807e009c2a5801101fe246c28582c900160fcc028c3e1027a305201fc1430366003c013803f135e235201fc1b30a1601f201ac027007e00d40a181b30a160b2410b806b035d00d601f80270a1616d410b85cd0de6003c01f82c911d2014442880270a1616d43378681147a06cc01a862f12b62bd40a58cf680a300fc4594027807e0144459806d059200fc028802703ae2884007824700fd01b601f89ab00a3009c2a481d7082e31dc4194027807e16d42e686f30d02009c4d780110366050c028884d1396076c4ab80d1115d014616489af0366050c00880ff0b6a173437986810cde021c465821318a201bc46585c319ce13cc07182250b5a1ed424184170b86002c63b833500da07f40fd805101a61182043c2c9135e06cc0a180110b6a17343798681007e21440ed895b006a22ca013c2c9007e003c47488e5004e217201fc5b5067e021c2e6803f06dd021e0438bbd1b661a5a043c58b0e510206040832f10d502062d788ff10d608846de83250b520ce46d7856906de163c558407f8c5e23a44be892512b6152c2c7862306f61b6434b867b167901f6505807c80f3156c11e4071935e0354008400b80e2002a039c1ed0b8e13cc16b407180e60b24276873700f2022403880d70de619bc2e282f303660a9c14082fa80f301c400784ed0646215a039c07310ca0c9c038407380e201cc0f781c5111501ce038800f09da0bcc6cc81b3038a15244d7885680e3048c41c807100f2267c039896704fa1c3c600804d0016024444a407980e2274c276801913260cb423a80590cda33ac07d898a80e3250c038889480e7320444a40718f7e002c056898a80d3045c4f8806880d726bc488406183960182022c1b3001e011442c404b801e216a023c203008100c635e867705061c4408982d50a2a126a006c00d064e0034039838b001a036400681bd008e14ec0068737143a0034023803109da003c2d682a101de3712023c031001a00642fc800f03de011c00a84ed02de12a410a81a7038e289a023c0310bf20d440388aef156a0034195801909a2039c05b819501bd00c6006800f00d6012c006804703de006403c8a27001a011c0f780190bf237c40d2826306b200c203cc5f906560d4458d406b83463422025c00d032606542fc8d31070a136c0254047801a168403583cd0a0e011c03f406b8b8a17e400685d5160a168403c80810a06141c101806a81030f3400640798bf20d641ad85e9127501d65768d6080e317c423185ee8063030c2f9400d9902006400a800d03ae))) (q (ReplayFast.packedGroup 6 0x1440028009040636fa006cc8100d6003418280111902007a008c021096a003c008801700be170408986c102620e2c02040118bf6387c0128011004e00bc0304011802200be23a809c804f009436586730c9619b436281310ca6128c0aa807b009d008600683051902006425a800f004a0e2c0398021004e010402f828b068600e2010c073002619b401e80ab0065003600385fb00360034579839b0312065426e838b004200ac000802500863824019401380260aa2006c01b000e003c0128339030a3204017801902560d5c1ac85eb023a2c0440d803f00260034154403f80be163401f402f9902061400a838b06ea09a41308e6300cd0036336867719b2003431b806106d20042006c00d06d200ba015c00f0051006e640806a800f09dc035800704ee002e3b28066800f001c13b806a800f001c00c804d001e00941c5800b00c6005c008801b033616f423a8cef00aa0032005c00b00e20f34036400b800e0e341cb838b001e006402680250bf600ac0328041033604c401f8113051601d4322815900f605541a6800b01ee2df203ac04108ea1b1466c8c99094a0c5425a8413042632da015c01908ea01342de838b004a01d4015819b005e01543654075803211d40128cef0cda0164002400780ea09d413b800f002a0eb41cb83990716001c676407584ee019a01cc1130b7500960078c8100710076012801c80170f84005400188420002036c4ed00e9015e39b80ac8053001402b86d500d9001e01480a91519000e1e68b2b00162d5c0e58203000e000a004c00b079a14240878009055d004e1428283005d0016002801280e7001407a4071800a26ea01cc00500710136002804c80df0014584406d800a217a035c005114101a600289a880cf00144584065800a1db2031c0050e590186002895280bf001446f405b800a244a02bc00511b1012e00289a2809300144b84047800a2102021c0051015010600288be807f001445d403d800a22da01dc005136100de00289c2806b00144a64033800a21e2017c00511ed00ae002879e804f0014476401f800a21b200dc0051045005e002880e80230014423400d90320016008800b01ae1bcc3378005001e00340a1885903660aac0808800801b00341e68b2b0eca059c276848f01f20184101800700650036002800d0022035c37986470cde005c44188070202063415586cf02b606dc1bf401780b6001600b80430009005e00b80058022035c379866f000a050c0e2800f00ae235200bc011052e005c19c879a802f00140a181c50022019c19780d70de231740e1803f07ce32ac2b484b504422a6c6d780e1145e2862002c00f0016005c0dc81c305e2007c101801b000a174c271802700560b2c244803d1a6e2a0a015c017003600440338005004e138c2e9801f02ce31dc02584310672122402340278022005c0e1800f05e2006c5a581b90f6a009c4ca8166804f004400b81c5000a138c26c85f70ba6070c00782f100362d2c0dc87b5003e080c0ff800b05960e4c2448027005612b4000899500ce00341168041008e12e401b402b88d601e2013c20303ea019c2a08405045a01042ec8046800b004400b81c3001e0bc400d8b4b0f8e06e43da801f03fe36d42ea8d45087210d4244800501b613940be845b08421abc26a81830569006e00b81c5003e080c008800f05e2070c0dc84df1b6a009c114801a804f004403384d709c2003c1788c6b0406002c0d980d70df21aac379866f045a00bc3da87c7030201040138003026e29d407f8001055612e446e4027840607d400880d70de2019c00684890852011c29884ad006e0b9c24c8000803f00440338017038a003c00f802709c2119c5df8233005629945dc8489024e0d2a013c01f0016009c0b3877c804f004400b81c3001e0bc45a581b90f6a265200fc017038600440e281f70176003c17885550037339c4ca4017804e36d436a801101ae1be435580670016006c1168167005e007c1e780850872060427084d7008215541e780170022019c005800d018a29d41b98001097221140c68034805f37743e68b4b012e1f9a00fc011004e003c178802f0076012402f85d5045608d412f8063086a0014272845b136e0a642b08183003d018e214856280bf1b5400d8555005e082a024c6d5003615540088027001a099c05e85810f1a05f40c089b70399010600780488077006c36a8555005e0834007810901da03ac24286d50912004417887c70036009c6da8067001600341058aab04d609c40c0819f03220ce4170871d00021824273804112e500be008800f05e2006c0b386d500ce002c0f281e9005e017c01d848901d603b415782dd033e0c7202fc6d50aa900ee01d8011004e019c10885d505c60014298403b8022006c0b380270daa019c00581fb03f21df460a82af1b061384053848902a20d2a00dc011001e339c01d801b05e21f1a00dc01100760a6c2d480d719ce07b42e386f90c16019c00d83cf010a0d3421b84390a8e11942b4855b0b2609ac1dc403b8022339c0f685c700be005c00d83cf010a32c421b843908a200ec039855b040a0ee202fc011001e0bc402f8299005d017e008800f05e211f44ca40498bbe214201fc00d1241009e013803f078e0f3c0088b4109062652020c0d70de2003c2d984990169009e0088167168200fc1e783c70f8e) (q (ReplayFast.packedGroup 3 0x1c01a400d80060024000833d009100260058005038a00b4004803a801701ac001c00501f2014c1e68003091d002600c800f0052002401a8285008e01a4025847500b219b470a400980d603740344007800a00ac1518057008a001c02b803a800f01bc014832f0442015c05f8901000e01242b481b30436016a003c48f047e08e413c8da08003003c014801b002a17ec2ea832b1902003401280130cda007c003800100160132000cc5d0012008c00880010039002601b8a9300c1001e0068c81002a006c2fd85d5065614ec58283630a6e001c02e88710c3a01341fb85f30b42041c0c980090735004623a80308013) (ReplayFast.packedGroup 1 0xf000a002c04880010012000c014804d000e00343e1870f009209f402340078016002400185d70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22829 : (runProg 6 (evenMask 217) (s22829,get4 s22829 0) p22829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h100 h107 h108 h117 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u106 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108) u124 124)
  have u112 := (R (R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108) u124 124)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u126 (R u112 (R u106 Z2386 106) 112) 126)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1009 84),(R Z6751 u68 68),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1825,Z7707,Z1825,Z1825⟩,Z3321⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5238 u22 22) u107 107),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z6866 u68 68),Z1235,Z1235⟩,(R u121 Z2128 121),Z3591⟩,⟨⟨(R u12 Z452 12),Z5438,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1421,Z7051,Z1421,Z1421⟩,Z2602,Z3868⟩,⟨⟨(R u71 Z748 71),Z5646,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,(R Z7255 u28 28),Z1633,Z1633⟩,(R Z2876 u120 120),(R Z4347 u50 50)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4973 u50 50) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z6770 u68 68),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z7769,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3376⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5266 u22 22) u38 38) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1282,Z6892,Z1282,Z1282⟩,(R (R Z2318 u46 46) u61 61),Z3644⟩,⟨⟨(R u12 Z547 12),(R Z5494 u50 50),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1495 u125 125),Z7079,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2640,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u1 Z827 1),(R (R Z5720 u38 38) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1656,(R Z7333 u28 28),Z1656,Z1656⟩,(R u121 Z2955 121),Z4419⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5010 u38 38) u78 78) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1128 u118 118),(R Z6790 u68 68),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z7824,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3447⟩,⟨⟨(R u7 Z338 7),(R Z5340 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1337 u122 122),(R Z6936 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2424 u48 48),Z3719⟩,⟨⟨(R Z646 u78 78),(R (R Z5526 u50 50) u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1562,Z7155,Z1562,Z1562⟩,Z2662,(R (R Z4206 u22 22) u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5810 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,Z7459,Z1706,Z1706⟩,(R u57 Z3034 57),(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5208 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z6843 u28 28) u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2022 71),Z3503⟩,⟨⟨(R u1 Z392 1),(R Z5391 u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R Z6999 u28 28),Z1374,Z1374⟩,(R u112 (R u108 Z2498 108) 112),Z3823⟩,⟨⟨(R u7 Z710 7),(R Z5586 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1592,Z7189,Z1592,Z1592⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4278 u107 107)⟩,⟨⟨Z943,(R Z6733 u68 68),Z943,Z943⟩,⟨Z1773,(R Z7591 u28 28),Z1773,Z1773⟩,Z3242,(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4932 u22 22) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1018 84),(R Z6755 u68 68),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,(R Z7739 u28 28),Z1834,Z1834⟩,Z3333⟩,⟨⟨(R Z295 u78 78),(R Z5246 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1245 57),(R Z6876 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u108 (R u106 Z2177 106) 108),Z3608⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5448 u50 50) u100 100),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1443 u76 76) u124 124),Z7061,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R (R Z2612 u118 118) u122 122),Z3882⟩,⟨⟨Z758,(R (R Z5658 u38 38) u100 100),Z758,Z758⟩,⟨Z1638,Z7269,Z1638,Z1638⟩,(R u56 Z2884 56),Z4366⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4980 u38 38) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z6776 u68 68),Z1103,Z1103⟩,⟨Z1951,Z7779,Z1951,Z1951⟩,Z3385⟩,⟨⟨(R u71 Z326 71),(R (R Z5284 u22 22) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6896,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2332,Z3651⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z5502,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1499 u125 125),(R Z7097 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2646,(R (R Z4114 u78 78) u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5741 u38 38) u50 50) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z7355 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2962 121),(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5030 u50 50) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z7835,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3454⟩,⟨⟨(R u7 Z342 7),(R Z5350 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6959,Z1341,Z1341⟩,(R u112 Z2429 112),Z3737⟩,⟨⟨Z651,(R (R Z5536 u38 38) u50 50),Z651,Z651⟩,⟨Z1579,Z7164,Z1579,Z1579⟩,Z2666,(R (R Z4220 u22 22) u107 107)⟩,⟨⟨(R u84 Z905 84),(R (R Z5855 u50 50) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z7466,Z1744,Z1744⟩,(R (R Z3069 u107 107) u124 124),(R (R Z4547 u38 38) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5214 u22 22),Z194,Z194⟩,⟨(R u71 Z1175 71),(R Z6848 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u56 Z2049 56),Z3545⟩,⟨⟨(R u1 Z402 1),(R Z5407 u50 50),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1378,Z7025,Z1378,Z1378⟩,(R u57 Z2521 57),Z3833⟩,⟨⟨(R u7 Z719 7),(R Z5597 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1598,Z7194,Z1598,Z1598⟩,Z2825,Z4295⟩,⟨⟨(R u84 Z948 84),(R (R Z6738 u28 28) u68 68),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1790,(R Z7596 u28 28),Z1790,Z1790⟩,Z3256,(R (R Z4686 u50 50) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4952 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z6759 u68 68),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R Z1844 u44 44),(R Z7746 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3341⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1268 121),Z6884,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2206,Z3613⟩,⟨⟨(R u12 Z499 12),(R (R Z5458 u38 38) u50 50),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7068,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2623,Z3923⟩,⟨⟨(R Z782 u48 48),(R (R Z5681 u50 50) u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1643,Z7294,Z1643,Z1643⟩,(R u56 Z2897 56),(R Z4386 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4993 u78 78) u100 100) u107 107),Z35,Z35⟩,⟨Z1110,(R Z6780 u68 68),Z1110,Z1110⟩,⟨(R (R Z1971 u110 110) u118 118),Z7789,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3425⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5301 u22 22) u50 50) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1319,Z6902,Z1319,Z1319⟩,(R (R Z2345 u110 110) u125 125),Z3666⟩,⟨⟨Z609,(R Z5512 u107 107),Z609,Z609⟩,⟨(R u126 Z1539 126),Z7123,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2652,(R Z4191 u22 22)⟩,⟨⟨Z859,(R (R Z5752 u38 38) u124 124),Z859,Z859⟩,⟨(R u1 Z1675 1),Z7382,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3020 57),Z4466⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5046 u50 50) u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1146 7),(R Z6816 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u71 Z2007 71),Z3471⟩,⟨⟨(R u71 Z363 71),(R (R Z5361 u100 100) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z6969,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u112 Z2437 112),Z3752⟩,⟨⟨Z663,(R (R Z5553 u50 50) u107 107),Z663,Z663⟩,⟨Z1583,Z7175,Z1583,Z1583⟩,(R u56 Z2683 56),(R Z4235 u22 22)⟩,⟨⟨Z909,(R Z6713 u68 68),Z909,Z909⟩,⟨Z1757,Z7481,Z1757,Z1757⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5222 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1209 84),(R Z6854 u68 68),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2079 u100 100) u120 120),Z3566⟩,⟨⟨(R u65 Z422 65),(R Z5422 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z7040,Z1386,Z1386⟩,(R u121 Z2542 121),Z3858⟩,⟨⟨(R u7 Z725 7),(R (R Z5606 u38 38) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1603,Z7200,Z1603,Z1603⟩,(R Z2851 u53 53),Z4311⟩,⟨⟨Z969,(R Z6742 u68 68),Z969,Z969⟩,⟨(R Z1814 u100 100),(R Z7645 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3260 u125 125),(R Z4691 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4964 u78 78) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z6764 u68 68),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1897 u53 53),(R Z7761 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3359⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5259 u22 22) u38 38) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z6888,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2212 u44 44),Z3619⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5476 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1476,Z7073,Z1476,Z1476⟩,Z2633,(R Z3967 u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z5697 u50 50) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,Z7300,Z1652,Z1652⟩,(R u57 Z2945 57),(R Z4400 u50 50)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),(R Z6785 u68 68),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7801,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3441⟩,⟨⟨Z334,(R Z5321 u50 50),Z334,Z334⟩,⟨Z1326,Z6923,Z1326,Z1326⟩,Z2413,Z3691⟩,⟨⟨Z625,(R Z5519 u124 124),Z625,Z625⟩,⟨Z1553,(R Z7135 u28 28),Z1553,Z1553⟩,Z2658,(R Z4199 u22 22)⟩,⟨⟨(R u84 Z891 84),(R (R Z5802 u50 50) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),(R Z7444 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3030 57),(R (R Z4492 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5197 u22 22) u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6832 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u71 Z2016 71),Z3491⟩,⟨⟨(R u71 Z370 71),(R (R Z5371 u38 38) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,Z6980,Z1369,Z1369⟩,(R u112 (R u108 Z2486 108) 112),Z3763⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5575 u50 50) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1588,Z7181,Z1588,Z1588⟩,(R u117 Z2758 117),Z4255⟩,⟨⟨(R Z938 u20 20),(R Z6719 u68 68),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,(R Z7568 u28 28),Z1767,Z1767⟩,Z3231,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5233 u22 22) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),(R Z6860 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 (R u106 Z2115 106) 121),Z3574⟩,⟨⟨(R u65 Z430 65),(R Z5431 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z7045,Z1390,Z1390⟩,(R u121 (R u117 Z2550 117) 121),Z3862⟩,⟨⟨(R u71 Z740 71),(R Z5626 u50 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R Z7248 u28 28),Z1614,Z1614⟩,(R u117 Z2865 117),(R Z4324 u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z6747 u68 68),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,Z7658,Z1819,Z1819⟩,(R u126 Z3294 126),Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4928 u22 22) u78 78) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1011 84),(R Z6752 u68 68),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1828,(R Z7733 u28 28),Z1828,Z1828⟩,Z3322⟩,⟨⟨Z289,(R (R Z5241 u22 22) u50 50),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z6867 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 (R u106 Z2164 106) 108),Z3593⟩,⟨⟨(R u12 Z454 12),(R Z5441 u124 124),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1422 84),Z7057,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2607 u118 118) u122 122),Z3875⟩,⟨⟨(R u71 Z749 71),(R Z5652 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1634,(R Z7256 u28 28),Z1634,Z1634⟩,(R u56 (R u54 Z2879 54) 56),Z4350⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4977 u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z6772 u68 68),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),Z7771,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3380⟩,⟨⟨(R u71 Z322 71),(R (R Z5267 u22 22) u38 38),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z6893,Z1288,Z1288⟩,(R (R Z2319 u46 46) u61 61),Z3645⟩,⟨⟨(R u12 Z548 12),(R (R Z5497 u50 50) u124 124),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1496 u125 125),Z7080,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2642,(R (R Z4086 u78 78) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5723 u38 38) u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1657,Z7337,Z1657,Z1657⟩,(R u121 Z2956 121),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5011 u38 38) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z6791 u68 68),Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z7825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3449⟩,⟨⟨(R u7 Z339 7),(R Z5341 u38 38),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1338 u122 122),Z6937,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2425 u48 48),Z3722⟩,⟨⟨(R Z647 u78 78),(R (R Z5530 u100 100) u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1566,Z7156,Z1566,Z1566⟩,Z2663,(R (R Z4207 u22 22) u100 100)⟩,⟨⟨(R u84 Z902 84),(R (R Z5816 u107 107) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z7461,Z1712,Z1712⟩,(R u121 Z3055 121),(R (R Z4518 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5209 u22 22),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1171 71),(R (R Z6845 u28 28) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2023 71),Z3505⟩,⟨⟨(R u1 Z396 1),(R Z5395 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,Z7016,Z1375,Z1375⟩,(R u112 (R u108 Z2499 108) 112),Z3824⟩,⟨⟨(R u7 Z713 7),(R Z5590 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1594,Z7191,Z1594,Z1594⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4279 u107 107)⟩,⟨⟨(R u84 Z944 84),(R Z6734 u68 68),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1779,(R Z7592 u28 28),Z1779,Z1779⟩,Z3246,(R Z4644 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4935 u22 22) u78 78) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z6756 u68 68),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1837,(R Z7740 u28 28),Z1837,Z1837⟩,Z3335⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5247 u22 22) u38 38) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1248 57),(R Z6881 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3609⟩,⟨⟨Z493,(R Z5449 u100 100),Z493,Z493⟩,⟨Z1447,Z7063,Z1447,Z1447⟩,Z2613,Z3883⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5661 u38 38) u100 100) u124 124),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1640,Z7273,Z1640,Z1640⟩,(R u56 Z2885 56),Z4371⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4982 u78 78) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,(R Z6777 u68 68),Z1104,Z1104⟩,⟨Z1954,Z7780,Z1954,Z1954⟩,Z3386⟩,⟨⟨(R u71 Z327 71),(R (R Z5286 u22 22) u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6898,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2336,Z3656⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z5508 u124 124),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1530 126),Z7102,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2647,(R (R Z4115 u78 78) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5742 u38 38) u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R Z7357 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2963 121),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5034 u78 78) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z6810 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z7846,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R (R Z5352 u38 38) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z6961 u28 28),Z1355,Z1355⟩,(R u112 Z2430 112),Z3739⟩,⟨⟨Z653,(R Z5537 u38 38),Z653,Z653⟩,⟨Z1580,Z7165,Z1580,Z1580⟩,(R u56 Z2671 56),(R Z4223 u22 22)⟩,⟨⟨(R u84 Z906 84),(R Z5856 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1746 106),Z7469,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5216 u22 22) u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z6849 u68 68),Z1182,Z1182⟩,(R (R Z2052 u38 38) u48 48),Z3546⟩,⟨⟨(R u65 Z415 65),(R Z5410 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z7036,Z1379,Z1379⟩,(R u121 Z2535 121),Z3835⟩,⟨⟨(R u7 Z720 7),(R (R Z5599 u38 38) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z7195,Z1600,Z1600⟩,(R u56 Z2830 56),(R Z4306 u124 124)⟩,⟨⟨(R u84 Z950 84),(R Z6739 u68 68),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,Z7603,Z1791,Z1791⟩,Z3257,(R (R Z4687 u50 50) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4953 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z6761 u68 68),Z1023,Z1023⟩,⟨Z1871,(R Z7749 u28 28),Z1871,Z1871⟩,Z3351⟩,⟨⟨(R u7 Z306 7),(R (R Z5253 u22 22) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1270 121),Z6885,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2207,Z3614⟩,⟨⟨(R u12 Z503 12),(R (R Z5462 u38 38) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7069,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2626,(R Z3927 u100 100)⟩,⟨⟨(R u112 Z794 112),(R (R Z5685 u100 100) u124 124),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1644,Z7295,Z1644,Z1644⟩,(R (R u56 Z2903 56) u64 64),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4994 u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R Z6782 u68 68),Z1113,Z1113⟩,⟨(R Z1973 u118 118),Z7790,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R (R Z5302 u22 22) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1320,Z6919,Z1320,Z1320⟩,(R (R Z2346 u110 110) u125 125),Z3670⟩,⟨⟨Z615,Z5513,Z615,Z615⟩,⟨(R u126 Z1541 126),Z7127,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2655,(R Z4192 u22 22)⟩,⟨⟨Z864,(R (R Z5790 u50 50) u107 107),Z864,Z864⟩,⟨(R u65 Z1689 65),Z7391,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3021 57),Z4467⟩⟩,⟨⟨⟨Z88,(R (R Z5049 u78 78) u124 124),Z88,Z88⟩,⟨(R u7 Z1148 7),(R (R Z6819 u28 28) u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u71 Z2010 71),Z3472⟩,⟨⟨(R u71 Z364 71),(R Z5362 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z6970,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2443,Z3754⟩,⟨⟨(R Z673 u30 30),(R (R Z5557 u107 107) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1584,Z7176,Z1584,Z1584⟩,(R u84 Z2696 84),(R (R Z4246 u22 22) u124 124)⟩,⟨⟨Z915,(R Z6714 u68 68),Z915,Z915⟩,⟨(R u106 Z1758 106),Z7506,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u126 Z3203 126),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5223 u22 22) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z6855 u68 68),Z1210,Z1210⟩,Z2083,Z3569⟩,⟨⟨(R u65 Z424 65),(R Z5425 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z7042,Z1387,Z1387⟩,(R u121 (R u117 Z2544 117) 121),Z3859⟩,⟨⟨(R u71 Z733 71),(R (R Z5619 u50 50) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1604,(R Z7217 u28 28),Z1604,Z1604⟩,(R u117 Z2862 117),Z4315⟩,⟨⟨(R u84 Z997 84),(R Z6743 u68 68),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7647 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z3261 u125 125),(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4965 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),(R Z6766 u68 68),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z7762 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3372⟩,⟨⟨(R u71 Z318 71),(R (R Z5260 u22 22) u38 38),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z6889,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2213 u44 44),Z3620⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5480 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1481,Z7074,Z1481,Z1481⟩,Z2634,Z3971⟩,⟨⟨(R u1 Z817 1),(R (R Z5700 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1653,Z7301,Z1653,Z1653⟩,(R u57 Z2946 57),Z4403⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5001 u78 78) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),(R Z6786 u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z7809,Z1977,Z1977⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R Z5325 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1328,Z6925,Z1328,Z1328⟩,Z2418,Z3696⟩,⟨⟨Z638,Z5520,Z638,Z638⟩,⟨Z1554,Z7143,Z1554,Z1554⟩,Z2659,(R Z4200 u22 22)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5805 u50 50) u107 107) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),(R Z7445 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3031 57),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5200 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z6839 u28 28) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2018 71),Z3498⟩,⟨⟨(R Z386 u68 68),(R Z5372 u38 38),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1370,(R Z6982 u28 28),Z1370,Z1370⟩,(R u112 (R u108 Z2487 108) 112),Z3784⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5576 u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1589,Z7182,Z1589,Z1589⟩,(R u117 Z2761 117),Z4259⟩,⟨⟨(R Z940 u20 20),(R (R Z6721 u28 28) u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,(R Z7588 u28 28),Z1768,Z1768⟩,(R (R Z3232 u61 61) u64 64),(R Z4627 u50 50)⟩⟩,⟨⟨⟨Z247,(R Z5234 u22 22),Z247,Z247⟩,⟨Z1222,(R Z6861 u68 68),Z1222,Z1222⟩,(R u121 (R u106 Z2117 106) 121),Z3575⟩,⟨⟨(R u65 Z431 65),(R Z5434 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z7046,Z1391,Z1391⟩,(R u121 (R u117 Z2551 117) 121),Z3863⟩,⟨⟨(R u71 Z742 71),(R (R Z5641 u50 50) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7249 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2866 117),(R Z4327 u38 38)⟩,⟨⟨(R u84 Z1003 84),(R Z6748 u68 68),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1821,(R Z7688 u28 28),Z1821,Z1821⟩,(R u126 (R u112 Z3306 112) 126),(R (R Z4922 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4929 u22 22) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1014 84),(R Z6753 u68 68),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1830,(R Z7734 u28 28),Z1830,Z1830⟩,Z3325⟩,⟨⟨Z292,(R Z5242 u22 22),Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z6868 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 (R u106 Z2166 106) 108),Z3595⟩,⟨⟨(R u106 Z476 106),Z5442,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1425 84),(R Z7058 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2608 u118 118) u122 122),Z3880⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5654 u38 38) u100 100) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1635,Z7265,Z1635,Z1635⟩,(R u56 (R u54 Z2881 54) 56),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4978 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z6773 u68 68),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z7774,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3382⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1296,Z6894,Z1296,Z1296⟩,(R (R Z2320 u46 46) u61 61),Z3647⟩,⟨⟨(R u12 Z551 12),(R Z5498 u50 50),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1497 u125 125),Z7090,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2644,(R (R Z4100 u50 50) u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z5724 u38 38) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1658,(R Z7343 u28 28),Z1658,Z1658⟩,(R u121 Z2957 121),(R Z4427 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5023 u50 50) u78 78) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z6799 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z7830,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3451⟩,⟨⟨(R u7 Z340 7),(R Z5343 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1339 u122 122),Z6939,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2426 u48 48),Z3733⟩,⟨⟨(R Z649 u78 78),(R Z5531 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1574,Z7157,Z1574,Z1574⟩,Z2664,(R (R Z4210 u22 22) u38 38)⟩,⟨⟨(R u84 Z903 84),(R (R Z5826 u50 50) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7463,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u121 Z3057 121),(R (R Z4532 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5210 u22 22) u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1172 71),(R (R Z6846 u28 28) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2030,Z3517⟩,⟨⟨(R u1 Z398 1),(R Z5403 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z7020,Z1376,Z1376⟩,(R u112 (R Z2504 u110 110) 112),Z3829⟩,⟨⟨(R u7 Z714 7),(R (R Z5592 u50 50) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1595,(R Z7192 u28 28),Z1595,Z1595⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4282⟩,⟨⟨(R u84 Z945 84),(R Z6735 u68 68),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,(R Z7594 u28 28),Z1787,Z1787⟩,Z3254,(R Z4675 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4936 u22 22) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z6757 u68 68),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1839 u44 44),(R Z7741 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3337⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5249 u22 22) u100 100) u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1250 57),(R Z6882 u68 68),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2200,Z3610⟩,⟨⟨(R u12 Z496 12),(R (R Z5452 u100 100) u124 124),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1461,Z7065,Z1461,Z1461⟩,Z2619,Z3885⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5674 u50 50) u100 100) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1641,Z7275,Z1641,Z1641⟩,(R u56 Z2888 56),(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4985 u50 50) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z6778 u68 68),Z1105,Z1105⟩,⟨Z1957,Z7781,Z1957,Z1957⟩,Z3388⟩,⟨⟨(R u71 Z328 71),(R (R Z5290 u22 22) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1315,Z6899,Z1315,Z1315⟩,(R (R Z2342 u110 110) u125 125),Z3661⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5509 u100 100),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 Z1533 126),Z7106,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2649,(R (R Z4116 u78 78) u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z5745 u38 38) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z7360 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5042 u50 50) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z6811 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z7848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469⟩,⟨⟨(R u7 Z344 7),(R (R Z5357 u50 50) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6964,Z1358,Z1358⟩,(R u112 Z2431 112),Z3741⟩,⟨⟨Z654,(R (R Z5540 u38 38) u124 124),Z654,Z654⟩,⟨Z1581,Z7171,Z1581,Z1581⟩,(R u56 Z2672 56),(R Z4224 u22 22)⟩,⟨⟨Z907,(R (R Z5862 u50 50) u124 124),Z907,Z907⟩,⟨(R u106 Z1755 106),Z7471,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4600 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5220 u22 22) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1202 56),(R Z6851 u68 68),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u112 Z2058 112),Z3563⟩,⟨⟨(R u65 Z418 65),(R Z5417 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z7038,Z1384,Z1384⟩,(R u121 (R u117 Z2538 117) 121),Z3841⟩,⟨⟨(R u7 Z722 7),(R (R Z5602 u38 38) u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1601,Z7197,Z1601,Z1601⟩,(R u56 Z2833 56),(R Z4308 u124 124)⟩,⟨⟨(R u84 Z952 84),(R Z6740 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1803,Z7607,Z1803,Z1803⟩,(R Z3258 u125 125),(R (R Z4688 u50 50) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4954 u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R Z6762 u68 68),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7752 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5256 u22 22) u100 100) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),Z6886,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2209,Z3615⟩,⟨⟨Z519,(R Z5473 u107 107),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),Z7071,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2629,(R Z3939 u107 107)⟩,⟨⟨(R u112 Z804 112),(R (R Z5693 u50 50) u100 100),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1646,(R Z7297 u28 28),Z1646,Z1646⟩,(R u57 Z2939 57),Z4390⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4996 u50 50) u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,(R (R Z6783 u28 28) u68 68),Z1116,Z1116⟩,⟨(R (R Z1974 u110 110) u118 118),Z7798,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3430⟩,⟨⟨(R u71 Z332 71),(R (R Z5305 u22 22) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,Z6920,Z1322,Z1322⟩,Z2401,Z3689⟩,⟨⟨Z621,(R Z5515 u50 50),Z621,Z621⟩,⟨(R u126 Z1544 126),(R Z7130 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2656,(R Z4195 u22 22)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5791 u107 107),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u65 Z1692 65),Z7396,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3022 57),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5056 u78 78) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6822 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u71 Z2012 71),Z3475⟩,⟨⟨(R u71 Z368 71),(R (R Z5367 u38 38) u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z6972 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2453 u107 107),Z3756⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5558 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1585,(R Z7178 u28 28),Z1585,Z1585⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4247 u22 22) u124 124)⟩,⟨⟨Z917,(R Z6715 u68 68),Z917,Z917⟩,⟨(R Z1761 u100 100),(R Z7529 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5224 u22 22) u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1213 84),(R Z6856 u68 68),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u57 Z2095 57),Z3570⟩,⟨⟨(R u65 Z427 65),Z5426,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z7043 u28 28),Z1388,Z1388⟩,(R u121 Z2547 121),Z3860⟩,⟨⟨(R u71 Z736 71),(R (R Z5623 u107 107) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1605,Z7232,Z1605,Z1605⟩,(R u117 Z2863 117),Z4319⟩,⟨⟨(R u84 Z998 84),(R Z6745 u68 68),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7649 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R Z3263 u125 125),(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4966 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z6767 u68 68),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1902,(R Z7766 u28 28),Z1902,Z1902⟩,Z3373⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z6890,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2295,Z3641⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5482 u50 50),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1485,Z7075,Z1485,Z1485⟩,Z2635,(R (R Z4056 u22 22) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5701 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R Z7322 u28 28),Z1654,Z1654⟩,(R u57 Z2947 57),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u118 118),(R Z6787 u68 68),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),Z7810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3445⟩,⟨⟨(R u7 Z336 7),(R Z5329 u38 38),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1331,Z6926,Z1331,Z1331⟩,Z2420,Z3716⟩,⟨⟨Z641,(R (R Z5521 u38 38) u100 100),Z641,Z641⟩,⟨Z1557,Z7145,Z1557,Z1557⟩,Z2660,(R Z4203 u22 22)⟩,⟨⟨(R u84 Z894 84),(R (R Z5806 u50 50) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),(R Z7446 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3032 57),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5202 u22 22) u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z6840 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2019 71),Z3500⟩,⟨⟨Z387,(R (R Z5384 u50 50) u107 107),Z387,Z387⟩,⟨Z1372,(R Z6994 u28 28),Z1372,Z1372⟩,(R u112 Z2489 112),Z3789⟩,⟨⟨Z705,(R Z5579 u124 124),Z705,Z705⟩,⟨Z1590,Z7187,Z1590,Z1590⟩,(R u117 Z2764 117),Z4263⟩,⟨⟨(R Z941 u20 20),(R Z6731 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1770,(R Z7589 u28 28),Z1770,Z1770⟩,(R (R Z3233 u61 61) u64 64),Z4631⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5235 u22 22) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1225 84),(R Z6863 u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 (R u106 Z2119 106) 121),Z3579⟩,⟨⟨Z436,Z5435,Z436,Z436⟩,⟨Z1392,Z7048,Z1392,Z1392⟩,Z2590,Z3864⟩,⟨⟨(R u71 Z745 71),(R Z5642 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7250 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2868,(R Z4334 u107 107)⟩,⟨⟨(R u84 Z1005 84),(R Z6749 u68 68),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1822,(R Z7692 u28 28),Z1822,Z1822⟩,Z3318,(R (R Z4923 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z6754 u28 28) u68 68),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1831,(R Z7736 u28 28),Z1831,Z1831⟩,Z3326⟩,⟨⟨(R Z294 u78 78),(R (R Z5245 u22 22) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1244 57),(R Z6875 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u106 Z2171 106),Z3596⟩,⟨⟨(R u106 Z486 106),(R (R Z5443 u38 38) u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1431 84),Z7059,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2611 u118 118) u122 122),Z3881⟩,⟨⟨Z754,(R (R (R Z5657 u38 38) u50 50) u100 100),Z754,Z754⟩,⟨Z1637,Z7267,Z1637,Z1637⟩,(R u56 (R u54 Z2882 54) 56),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4979 u78 78) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R Z6774 u68 68),Z1070,Z1070⟩,⟨Z1919,Z7777,Z1919,Z1919⟩,Z3384⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5283 u22 22) u107 107) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6895,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2321 u61 61),Z3649⟩,⟨⟨(R u12 Z557 12),(R Z5501 u124 124),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1498 u125 125),Z7094,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2645,(R Z4103 u78 78)⟩,⟨⟨(R u65 Z845 65),(R (R Z5730 u38 38) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z7353 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2961 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5027 u78 78) u107 107) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z6804 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z7832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3452⟩,⟨⟨(R u7 Z341 7),(R Z5346 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1340 u122 122),Z6947,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2427,Z3735⟩,⟨⟨(R Z650 u78 78),(R (R Z5533 u38 38) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1578,Z7158,Z1578,Z1578⟩,Z2665,(R (R Z4218 u22 22) u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5830 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1743 106),Z7465,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 Z3059 121),(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5211 u22 22) u38 38),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1174 71),(R (R Z6847 u28 28) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u56 Z2036 56),Z3519⟩,⟨⟨(R u1 Z401 1),(R (R Z5406 u50 50) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1377,Z7021,Z1377,Z1377⟩,Z2507,Z3830⟩,⟨⟨(R u7 Z716 7),(R (R Z5596 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1597,Z7193,Z1597,Z1597⟩,(R (R u117 Z2771 117) u125 125),(R Z4291 u50 50)⟩,⟨⟨(R u84 Z947 84),(R Z6737 u68 68),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,(R Z7595 u28 28),Z1788,Z1788⟩,Z3255,(R Z4676 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4950 u78 78) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z6758 u68 68),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R Z1842 u44 44),(R Z7743 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3339⟩,⟨⟨(R u7 Z304 7),(R (R Z5250 u22 22) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),(R Z6883 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2204,Z3611⟩,⟨⟨(R u12 Z497 12),(R Z5453 u100 100),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7066,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2620,Z3886⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1642,Z7291,Z1642,Z1642⟩,(R u56 (R u54 Z2891 54) 56),(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4990 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R Z6779 u68 68),Z1107,Z1107⟩,⟨Z1963,Z7788,Z1963,Z1963⟩,Z3390⟩,⟨⟨(R u71 Z329 71),(R (R Z5298 u22 22) u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1317,Z6900,Z1317,Z1317⟩,(R (R Z2344 u110 110) u125 125),Z3663⟩,⟨⟨Z599,(R Z5510 u38 38),Z599,Z599⟩,⟨(R u126 Z1535 126),Z7112,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2651,(R Z4118 u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5746 u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),Z7380,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z3019 57),(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5045 u50 50) u78 78) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z6813 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1997 7),Z3470⟩,⟨⟨(R u71 Z362 71),(R Z5358 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1361,Z6965,Z1361,Z1361⟩,(R u112 Z2435 112),Z3750⟩,⟨⟨Z657,(R Z5541 u38 38),Z657,Z657⟩,⟨Z1582,Z7173,Z1582,Z1582⟩,Z2674,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z908,(R Z5868 u124 124),Z908,Z908⟩,⟨(R u106 Z1756 106),Z7472,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5221 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6853 u68 68),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u112 Z2071 112),Z3564⟩,⟨⟨(R u65 Z421 65),(R Z5419 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z7039,Z1385,Z1385⟩,(R u121 Z2541 121),Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5603 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1602,Z7199,Z1602,Z1602⟩,(R u56 Z2834 56),Z4310⟩,⟨⟨Z958,(R Z6741 u68 68),Z958,Z958⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7643 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z3259 u125 125),(R Z4689 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4960 u50 50) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z6763 u68 68),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z7753 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R (R Z5257 u22 22) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z6887,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2210 u44 44),Z3616⟩,⟨⟨(R Z540 u76 76),(R (R Z5475 u50 50) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1475,(R Z7072 u28 28),Z1475,Z1475⟩,Z2632,Z3955⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z5696 u50 50) u100 100) u124 124),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1650,Z7298,Z1650,Z1650⟩,(R u57 Z2941 57),(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4997 u78 78) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z6784 u68 68),Z1119,Z1119⟩,⟨(R (R Z1975 u110 110) u118 118),Z7800,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3437⟩,⟨⟨(R u71 Z333 71),(R (R Z5312 u22 22) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1325,(R Z6922 u28 28),Z1325,Z1325⟩,Z2412,Z3690⟩,⟨⟨Z623,Z5516,Z623,Z623⟩,⟨(R Z1547 u78 78),(R Z7132 u28 28),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2657,(R Z4196 u22 22)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5795 u107 107),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u65 Z1698 65),(R Z7413 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3029 57),(R (R Z4490 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5196 u22 22) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z6829 u28 28) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u71 Z2013 71),Z3489⟩,⟨⟨(R u71 Z369 71),(R Z5368 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,Z6975,Z1368,Z1368⟩,(R u112 (R u108 Z2485 108) 112),Z3757⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5572 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1586,Z7179,Z1586,Z1586⟩,(R u117 Z2757 117),(R (R Z4248 u22 22) u124 124)⟩,⟨⟨Z932,(R Z6716 u68 68),Z932,Z932⟩,⟨Z1765,Z7541,Z1765,Z1765⟩,Z3211,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5229 u22 22) u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1219 84),(R Z6858 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u57 Z2097 57),Z3572⟩,⟨⟨(R u65 Z428 65),(R Z5429 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z7044,Z1389,Z1389⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨(R u71 Z739 71),(R Z5624 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z7238 u28 28),Z1606,Z1606⟩,(R u117 Z2864 117),(R Z4322 u100 100)⟩,⟨⟨(R u84 Z1000 84),(R Z6746 u68 68),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1817 u107 107),(R Z7650 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 (R u112 Z3293 112) 126),(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4968 u38 38) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R Z6769 u28 28) u68 68),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R Z7768 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3375⟩,⟨⟨(R u71 Z320 71),(R (R Z5263 u22 22) u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z6891 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2310,Z3642⟩,⟨⟨(R Z545 u107 107),(R Z5486 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,Z7077,Z1487,Z1487⟩,Z2638,(R Z4062 u78 78)⟩,⟨⟨(R u1 Z825 1),(R (R Z5707 u100 100) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1655,Z7329,Z1655,Z1655⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5007 u38 38) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u118 118),(R Z6788 u68 68),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),Z7815,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3446⟩,⟨⟨(R u7 Z337 7),(R Z5338 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1336 u122 122),Z6931,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2423 u48 48),Z3718⟩,⟨⟨Z644,(R Z5524 u100 100),Z644,Z644⟩,⟨Z1560,Z7153,Z1560,Z1560⟩,Z2661,(R (R Z4205 u22 22) u100 100)⟩,⟨⟨Z897,(R (R Z5809 u107 107) u124 124),Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z7451 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3033 57),(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5206 u22 22) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6841 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2021 71),Z3501⟩,⟨⟨(R u1 Z389 1),(R (R Z5388 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z6996 u28 28),Z1373,Z1373⟩,(R u112 (R u108 Z2497 108) 112),Z3822⟩,⟨⟨(R u7 Z707 7),Z5580,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,Z7188,Z1591,Z1591⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4266 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z6732 u68 68),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1771,(R Z7590 u28 28),Z1771,Z1771⟩,(R (R Z3234 u61 61) u64 64),(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5236 u22 22) u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1232 u120 120),(R Z6864 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u121 Z2126 121),Z3589⟩,⟨⟨Z440,(R Z5437 u50 50),Z440,Z440⟩,⟨Z1393,Z7050,Z1393,Z1393⟩,Z2596,Z3866⟩,⟨⟨(R u71 Z746 71),(R Z5645 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7252 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2869,Z4338⟩,⟨⟨(R u84 Z1007 84),(R Z6750 u68 68),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1824,(R Z7695 u28 28),Z1824,Z1824⟩,Z3319,(R (R Z4924 u22 22) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22829 ok22829)
