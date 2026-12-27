import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s37050 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3449251) (lf 8560054953404329705510) (lf 548869)) (node (lf 15235113123) (lf 1116978477548388380) (lf 15235113123) (lf 15235113123)) (node (lf 5973254153) (lf 963875880487796800) (lf 5973254153) (lf 5973254153)) (node (lf 16712081641) (lf 7010393326728413020168) (lf 16712081641) (lf 16712081641))) (node (node (lf 24740957921293) (lf 98965106671668) (lf 7969876242132420296752) (lf 24740957921293)) (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 9150593984532266614870) (lf 16040714443) (lf 16040714443)) (node (lf 13651122103079349665842) (lf 7231916385199915925512) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403111059) (lf 131950724382778) (lf 10403111059) (lf 10403111059)) (node (lf 12148162708) (lf 954862084163272756) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415255) (lf 1130512367516958732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 8781415867995595816972) (lf 3383707) (lf 3383707))) (node (node (lf 85772310036618) (lf 126453166162010) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 1008906378532306998) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321437) (lf 1130534359494672422) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 7674728322658879438870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3473791) (lf 8560145025396877279270) (lf 1335435)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 8265096220299510841420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 6493929528659879837704) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 1080962875944468532) (lf 7969885257028256448574) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1080958476085837868) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 8855473106447699329120) (lf 132506252353743) (lf 132506252353743)) (node (lf 991351) (lf 7674728314962298044424) (lf 991351) (lf 991351))) (node (node (lf 117108525670547) (lf 1035933474257109003) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 8855446060660679245876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 1130488178931875862) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 8560226075896518934540) (lf 3227927) (lf 3227927))) (node (node (lf 14832345237) (lf 1117015862219309152) (lf 14832345237) (lf 14832345237)) (node (lf 5570650179) (lf 963875879145439290) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 1130517867491098672) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 8781415875692177211418) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 963856091493089308) (lf 8560199068592405823526) (lf 10000343173)) (node (lf 401445) (lf 810742498040643628) (lf 401445) (lf 401445)) (node (lf 12249124496039062568972) (lf 1035940071595622476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080995317645164718) (lf 8781343808202534502408) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 100064618561590) (lf 8560226106682844512324) (lf 1695879)) (node (lf 62126769446957) (lf 8264961099116549947444) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 138001863581764) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7969930263337716285448) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 1117004866834595916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 1080963973643714614) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7453340371076686266388) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 117654858416186) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 1130512371275055172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 7674728333653995716650) (lf 1368199)) (node (lf 96218878664867) (lf 1008900880973905964) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 1008922871877861460) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074449) (lf 7305658325498614562824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187977) (lf 105562444922938) (lf 8781623070961850581072) (lf 1187977)) (node (lf 3959857203) (lf 7896071253637961613364) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217476) (lf 1130514566271811592) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986733119) (lf 6272586616372495335436) (lf 7986733119) (lf 7986733119))) (node (node (lf 14563844233) (lf 117653784674315) (lf 14563844233) (lf 14563844233)) (node (lf 4362575901) (lf 918834386655871030) (lf 4362575901) (lf 4362575901)) (node (lf 6510338139) (lf 1130512369127571492) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869))) (node (node (lf 1843345) (lf 8855247889082935050268) (lf 1843345) (lf 1843345)) (node (lf 1035945575865442438) (lf 7896125303430559924288) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076843046387410583718) (lf 972891876573773904) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539307) (lf 7969849213937586257956) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 7305703377987562766374) (lf 548899)) (node (lf 99517413499043) (lf 9150449837458353291292) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094281) (lf 1035933474257322048) (lf 7047094281) (lf 7047094281)) (node (lf 59930564976683) (lf 7674476113383164837896) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 80999653353768227677749252) (lf 864790093830291508) (lf 8560226095687728234544) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 7896161321232462676012) (lf 96768634470540) (lf 96768634470540)) (node (lf 8781650092566125297862) (lf 1117010363385987158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 7969786148149640167432) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 918839882200645643) (lf 14161240211) (lf 14161240211)) (node (lf 4228309031) (lf 8265105214304626065460) (lf 4228309031) (lf 4228309031)) (node (lf 8191327264458147414166) (lf 1130522263121756172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 8560081960708442816524) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 131950724382810) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015575691422) (lf 1116992771199811638) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305049) (lf 1130512369530224682) (lf 15101305049) (lf 15101305049)) (node (lf 3424585) (lf 7453223280784909303834) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597603) (lf 136348770959367) (lf 7674728331454972461094) (lf 1597603)) (node (lf 1035927981061849222) (lf 8855473069064303984668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 963882476483821644) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7453160220494521352200) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 100059450884103) (lf 8191264200311683235902) (lf 385041)) (node (lf 16040468655) (lf 1035922479409578028) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670284) (lf 9150666047623862812768) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974951) (lf 8781532959386884407304) (lf 974951) (lf 974951))) (node (node (lf 12147925125) (lf 105562445267008) (lf 12147925125) (lf 12147925125)) (node (lf 4362526773) (lf 9150620987438333214772) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509781) (lf 1130500273559961622) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 7010438369321756573716) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1080990363735162982) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 105560230330426) (lf 14161584323) (lf 14161584323)) (node (lf 15571108036) (lf 1044931878425788464) (lf 15571108036) (lf 15571108036)) (node (lf 3539285) (lf 7674701303260138422298) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 1035913685262712860) (lf 8560226090190170095654) (lf 11074117765)) (node (lf 401417) (lf 7084369473998944649260) (lf 401417) (lf 401417)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 7231862342004387381256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842271574581133446) (lf 1008906381418037302) (lf 7969930297422576746566) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 9150404814656219037748) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 138004682154094) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 8191327221019652587528) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429905047) (lf 963886877818667092) (lf 14429905047) (lf 14429905047)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1130514567479771162) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 8781587009179482718228) (lf 3244331) (lf 3244331))) (node (node (lf 1302685) (lf 7895981168451274506268) (lf 1302685) (lf 1302685)) (node (lf 14295801989) (lf 7114276922) (lf 14295801989) (lf 14295801989)) (node (lf 135805726957799) (lf 1130534361507938372) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490145) (lf 7453250307880231714852) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79174032212100) (lf 918828891312324652) (lf 8191264189316566958122) (lf 79174032212100)) (node (lf 95668988559498) (lf 1116987273641410604) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 8855473099850629562452) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957392) (lf 8191102041038283653128) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1712273) (lf 117656804573242) (lf 8781695132953935151192) (lf 1712273)) (node (lf 12282405043) (lf 864790091615698996) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573102740) (lf 1130531058946473992) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 210014640521278) (lf 8781343810401557757964) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 32437673631771) (lf 1008923973604081750) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 954863182601158710) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 1130534359360454692) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309881) (lf 8560036930209727168534) (lf 3309881) (lf 3309881))) (node (node (lf 2885984291) (lf 7822239228152575868956) (lf 2885984291) (lf 2885984291)) (node (lf 7047012421) (lf 8855355995265201438784) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642343) (lf 1130534362313244752) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441009) (lf 7969903257133114802212) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 8191147093527231856678) (lf 1204357)) (node (lf 12148121765) (lf 9150539909450900865052) (lf 12148121765) (lf 12148121765)) (node (lf 12101532535098593296392) (lf 8486511185782886891584) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 58830516477995) (lf 6124985639985762959368) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 98962086723595) (lf 8560289146082511536176) (lf 95118293082253)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 7583965261) (lf 1080987063388209242) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465157) (lf 963875882433953856) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730988573316399126) (lf 9150548929844295155764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 1130488178797658132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 7674701295563557027852) (lf 3260687) (lf 3260687))) (node (node (lf 10478020865789331144716) (lf 1035951068658057312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575921) (lf 9150593966940080570422) (lf 4362575921) (lf 4362575921)) (node (lf 1859683) (lf 1130525563669954602) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 7674593216869081333786) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 819740903416971292) (lf 7674737338654227218470) (lf 1409359877)) (node (lf 319525) (lf 810742494819418156) (lf 319525) (lf 319525)) (node (lf 112163810721930) (lf 9150548943038434689100) (lf 112163810721930) (lf 112163810721930)) (node (lf 7449960551) (lf 8559964864919107715080) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 864791193073483830) (lf 8781650082664010203198) (lf 1302673)) (node (lf 12819226791) (lf 1116987273641803820) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1117024657037197418) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 8191246156226359771144) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136348821) (lf 1116998268757737483) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705079) (lf 864791188308705334) (lf 8120705079) (lf 8120705079)) (node (lf 15101272279) (lf 1130517865746268182) (lf 15101272279) (lf 15101272279)) (node (lf 3293467) (lf 6493992585651732906004) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 131950724382826) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 112156226453562) (lf 15235342531) (lf 15235342531)) (node (lf 15570862244) (lf 1130511271360757822) (lf 15570862244) (lf 15570862244)) (node (lf 3473751) (lf 8191264180520473935898) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221798021) (lf 1080949679992307723) (lf 8560289140584953397286) (lf 13221798021)) (node (lf 1400875) (lf 8264961094718503436332) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 963886875604074580) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 7969732104954111623176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 100062672109579) (lf 8560262136579375169606) (lf 5435957261)) (node (lf 132503030833297) (lf 98962086772788) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 1130488177992351752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905708339416) (lf 8781695088973470040072) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1237141) (lf 1035944471588290644) (lf 1237141) (lf 1237141)) (node (lf 11584834534455803985946) (lf 864791191127326774) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305037) (lf 1130525562596212762) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 7453178242589612261398) (lf 3375405) (lf 3375405))) (node (node (lf 1843359) (lf 8855211860285916020764) (lf 1843359) (lf 1843359)) (node (lf 56630151012419) (lf 1117015860944044090) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608413863) (lf 1130525565549002822) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 7453277329477995986980) (lf 3424615) (lf 3424615)))) (node (node (node (lf 352267) (lf 1035922481624170540) (lf 8191327239711350259754) (lf 352267)) (node (lf 26941055131661) (lf 864785692495446060) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 9150666041026793046100) (lf 7449731143) (lf 7449731143)) (node (lf 132506722107568) (lf 7010528434717234380808) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1812111379) (lf 9328869434) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1130493675819008012) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 117657073172566) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 8855392018564662329398) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926440472734) (lf 1130511269750145062) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473723) (lf 7674611229068567592982) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 819740901202378780) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 8265096213702441074752) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 1130531064717836382) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 8560262117887677497380) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 7453340380972290916390) (lf 1204359)) (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 9150620994035402981440) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355929156955920744490) (lf 7453151213295266594824) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112710479093893) (lf 1035926877187244043) (lf 7674728344649111994430) (lf 112710479093893)) (node (lf 4228243499) (lf 8855401020266358947884) (lf 4228243499) (lf 4228243499)) (node (lf 6510223377) (lf 131948912394330) (lf 6510223377) (lf 6510223377)) (node (lf 991349) (lf 8560145008904202862600) (lf 991349) (lf 991349))) (node (node (lf 10537312403) (lf 105562445135936) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 1080962874132348980) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1130507970007253012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 7969885229540465754124) (lf 3195157) (lf 3195157))) (node (node (lf 14832345243) (lf 1080987064931844192) (lf 14832345243) (lf 14832345243)) (node (lf 1597507) (lf 1080963973644107830) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1130511270421233712) (lf 1892579) (lf 1892579)) (node (lf 3440973) (lf 7010528444612839030810) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483134469) (lf 954848888546885643) (lf 8781541983078813581350) (lf 2483134469)) (node (lf 3288653833) (lf 7896017206044386557996) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162635) (lf 8486511192379956658252) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957436235982) (lf 7305604282303086018568) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433739) (lf 954863185621057590) (lf 8191246189211708604484) (lf 1433739)) (node (lf 1450033) (lf 7527091336166825705524) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 137999716098084) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7969903241739952013320) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 1035940071326973963) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 991285) (lf 100061598400566) (lf 991285) (lf 991285)) (node (lf 16711885013) (lf 1130493676758532122) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 7674638249566820237332) (lf 3490077) (lf 3490077))) (node (node (lf 1564831) (lf 1117024658043895920) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 1008922871206674490) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130522266477199422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 6494001601647080685604) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 7453340383171314171946) (lf 319495)) (node (lf 90067113590792198824411146) (lf 864785690750566444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769868) (lf 1035944469373599828) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577312605488510992464) (lf 6272640657369000624136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731940489) (lf 1116992772206690358) (lf 8560262138778398425162) (lf 9731940489)) (node (lf 1080961229026328720) (lf 1080962874132086836) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330785941) (lf 1130500272620437512) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 6124994649384040972300) (lf 2056413) (lf 2056413))) (node (node (lf 1777815) (lf 1117009264881107028) (lf 1777815) (lf 1777815)) (node (lf 4094124077) (lf 7896125297933001785398) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1130496975964553252) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 7010501420816051503126) (lf 3506477) (lf 3506477))) (node (node (lf 12953297041) (lf 7084360458003596869660) (lf 12953297041) (lf 12953297041)) (node (lf 127008023109831) (lf 131948912394298) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 1130522267282505802) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 7231979450987862016036) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1400971) (lf 1116987274916986924) (lf 7969849220534656024624) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 8855301941074556616748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989007) (lf 1117010363385856086) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7674611221371986198536) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 7114014727) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 9150503893848021368884) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 1130500272888872972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957988797898440714) (lf 123151745499147) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96111964126363120197550110) (lf 8486466144289054965814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 1130522264866586662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 8191210135125922136086) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 1008892084880883740) (lf 11476983971) (lf 11476983971)) (node (lf 5973352517) (lf 9150539929242110165056) (lf 5973352517) (lf 5973352517)) (node (lf 991337) (lf 6051162634893771505672) (lf 991337) (lf 991337)) (node (lf 3252619) (lf 7010528451209908797478) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548871) (lf 3473785) (lf 8781415882289246978086) (lf 548871)) (node (lf 8338730055520019054755) (lf 7527136358968959959068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7046995977) (lf 8855401031261475225664) (lf 7046995977) (lf 7046995977)) (node (lf 136355549880550) (lf 7231754255613330292744) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 24740957888517) (lf 98965375107124) (lf 7674737344151785357360) (lf 24740957888517)) (node (lf 97318390243469) (lf 918828889097732140) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 8855473100950141190230) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 7305703361494888349704) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 136348502523962) (lf 12013723795) (lf 12013723795)) (node (lf 99517749035156) (lf 8855392017465150701620) (lf 99517749035156) (lf 99517749035156)) (node (lf 118211661586583) (lf 1130514566540247052) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 7305703363693911605260) (lf 3178765) (lf 3178765))) (node (node (lf 86871821664394) (lf 7114276875) (lf 86871821664394) (lf 86871821664394)) (node (lf 105565935550622) (lf 1035927976699183158) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025179345) (lf 1130500274902138922) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 8191246163922941165590) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3506559) (lf 8781505954281794551846) (lf 1597579)) (node (lf 127005875364007) (lf 1008892085552283676) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 954875278302806092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 7010438362724686807048) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 1116991672695062580) (lf 8560181067388035842110) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1116987273641672748) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 9150621011627589025888) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 7969876220142187741192) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 1035933476740448320) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 9150593965840568942644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769429) (lf 1130493676490096662) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 6124994653782087483412) (lf 3277079) (lf 3277079))) (node (node (lf 14832345229) (lf 126450951569419) (lf 14832345229) (lf 14832345229)) (node (lf 6644392003) (lf 105559156588602) (lf 6644392003) (lf 6644392003)) (node (lf 15638225093) (lf 1130522265537675312) (lf 15638225093) (lf 15638225093)) (node (lf 3424597) (lf 7231979445490303877146) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 85767946993675) (lf 8781559997477323096102) (lf 11074084997)) (node (lf 3288637449) (lf 8855247897879028072492) (lf 3288637449) (lf 3288637449)) (node (lf 12249124497688531337228) (lf 8855473095452583051340) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407076245678) (lf 6125057697579801018376) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 100061598367755) (lf 8191327254005001420868) (lf 1433759)) (node (lf 7583834161) (lf 8486322028001467220020) (lf 7583834161) (lf 7583834161)) (node (lf 14430134467) (lf 138001997799494) (lf 14430134467) (lf 14430134467)) (node (lf 8121147481) (lf 8191291192222633558024) (lf 8121147481) (lf 8121147481))) (node (node (lf 12282159251) (lf 1117004867103031372) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 1116992771199549494) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 1130507970409906202) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 7674701299961603538964) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 774704901707366428) (lf 12819095703) (lf 12819095703)) (node (lf 14295867589) (lf 1117010363385823290) (lf 14295867589) (lf 14295867589)) (node (lf 108203214755541699262988326) (lf 1130517868833275972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375457) (lf 7969741127546529169444) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 864785695515344940) (lf 7674737340853250474026) (lf 1630343)) (node (lf 783720904639398026) (lf 1035922479140782124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 8855446078252865290324) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 7453232278088559411208) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456905) (lf 112155286781963) (lf 8560289163674697580624) (lf 11879456905)) (node (lf 3959873587) (lf 864790090541957172) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217428) (lf 1130517864806744072) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7449862207) (lf 7010456379322219577356) (lf 7449862207) (lf 7449862207))) (node (node (lf 1777801) (lf 117657073041494) (lf 1777801) (lf 1777801)) (node (lf 4094074925) (lf 8855355989767643299894) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1130514568150859812) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 7453232285785140805654) (lf 3424567) (lf 3424567))) (node (node (lf 1843393) (lf 9150395794262824747036) (lf 1843393) (lf 1843393)) (node (lf 8486466157489704943750) (lf 918839883140268096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1130522267685158992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 7453277330577507614758) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 8486421093999130017820) (lf 11611185315) (lf 11611185315)) (node (lf 7047159817) (lf 105560230543424) (lf 7047159817) (lf 7047159817)) (node (lf 61030076801099) (lf 7969624018563054534664) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000833945388945089052676) (lf 963869285364187188) (lf 8191327243009885143088) (lf 81000833945388945089052676)) (node (lf 95119165653132) (lf 8265096202707324796972) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 9150666042126304673878) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 8560081958509419560968) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 918839886428602432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309015) (lf 8486466143189543338036) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571222) (lf 1130525561656688652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 7231979437793722482700) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 136348502523994) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 8486511180285328752694) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1130514568553513002) (lf 15101305041) (lf 15101305041)) (node (lf 3457353) (lf 6272640667264605274138) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 7969876236634862157862) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 1116978477548781596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 8265105227498765598796) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929895) (lf 7674521149379438624776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 100064618299446) (lf 7969930293024530235454) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8855473077860397006892) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1080990361923174502) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974935) (lf 7453376393276635529224) (lf 974935) (lf 974935))) (node (node (lf 14295408773) (lf 1080969472745799744) (lf 14295408773) (lf 14295408773)) (node (lf 450613) (lf 1080962874132480052) (lf 450613) (lf 450613)) (node (lf 136903762043093) (lf 1130507970141470742) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 7453160227091591118868) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1080969471201902650) (lf 15235326147) (lf 15235326147)) (node (lf 15571108004) (lf 1130531061630828592) (lf 15571108004) (lf 15571108004)) (node (lf 3359063) (lf 8191210137324945391642) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 1035913683047514123) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 860209) (lf 7527091331768779194412) (lf 860209) (lf 860209)) (node (lf 112713566560397) (lf 963886874530332756) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 7305649318299359805448) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187857) (lf 1035927978913873974) (lf 8191291226307494019142) (lf 1187857)) (node (lf 132504104607919) (lf 864790088797077556) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708339416) (lf 8560262102494514708488) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 118209782145171) (lf 116554273030155) (lf 118209782145171) (lf 118209782145171)) (node (lf 32439015923739) (lf 864791190053584950) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 1130517866014703642) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 8191327227616722354196) (lf 3260715) (lf 3260715))) (node (node (lf 12953313437) (lf 8264916049926136627228) (lf 12953313437) (lf 12953313437)) (node (lf 954875284410613892) (lf 131948912263226) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777095) (lf 1130514570432561222) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 7674611236765148987428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 963864887586111532) (lf 8191291210914331230250) (lf 1138699)) (node (lf 1417261) (lf 7527136367765052981292) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 132507124957360) (lf 8560036922513145774088) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14027202705) (lf 117653516009483) (lf 8781695136252470034526) (lf 14027202705)) (node (lf 12148170915) (lf 8855301945472603127860) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 6272631652368769122316) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 32437539397651) (lf 1035945571099918422) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 8265096208204882935862) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926440472734) (lf 1130496976098770982) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359035) (lf 8781397859094644441110) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 7896026204447548293148) (lf 2886000675) (lf 2886000675)) (node (lf 4765294601) (lf 9150503900445091135552) (lf 4765294601) (lf 4765294601)) (node (lf 7584161895) (lf 1130525566756962392) (lf 7584161895) (lf 7584161895)) (node (lf 3457393) (lf 7969930278730879074340) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 8560081975002093977638) (lf 1335429)) (node (lf 11611185285) (lf 963856088204754972) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475786) (lf 6493920521460625080328) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112710479126669) (lf 1008905281637974068) (lf 8781695110963702595632) (lf 112710479126669)) (node (lf 4228259887) (lf 963864884297777196) (lf 4228259887) (lf 4228259887)) (node (lf 5436448785) (lf 1117015860944044122) (lf 5436448785) (lf 5436448785)) (node (lf 1859763) (lf 7453340364479616499720) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 963875879145439243) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 1008905279020679220) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1130494775867523092) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 8191210129628363997196) (lf 3293455) (lf 3293455))) (node (node (lf 1279055281468375052) (lf 1035951066443415563) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047702576) (lf 1035927976967716918) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181492323) (lf 1130531061228175402) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 7969741122048971030554) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 7969885243834116915238) (lf 2483101701)) (node (lf 2617548809) (lf 7084360466799689891884) (lf 2617548809) (lf 2617548809)) (node (lf 113263322349706) (lf 1008918473160212556) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449960527) (lf 8781325793804024987656) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 864791188308672523) (lf 8781695118660283990078) (lf 1433745)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898653840) (lf 137997837049864) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986667575) (lf 8560181037701221892104) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 1116998270033264704) (lf 117110136283269) (lf 117110136283269)) (node (lf 991287) (lf 918834384642457654) (lf 991287) (lf 991287)) (node (lf 16711885015) (lf 1130522263792844822) (lf 16711885015) (lf 16711885015)) (node (lf 3375389) (lf 7453232284685629177876) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 136348502524010) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1035940071326974010) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130512370872401982) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 8781559990880253329434) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 1080949681804935196) (lf 8781695105466144456742) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 8486322023603420708908) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 8855401042256591503444) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 8191093033839028895752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3288473609) (lf 100064887128118) (lf 8560289158177139441734) (lf 3288473609)) (node (lf 132504104607889) (lf 1008905279020417076) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486509076) (lf 1130493675550572552) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712007896) (lf 5534689831825006821388) (lf 16712007896) (lf 16712007896))) (node (node (lf 10134659209) (lf 1035944469373550603) (lf 10134659209) (lf 10134659209)) (node (lf 11584825526706189451290) (lf 8855301946572114755638) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101304989) (lf 1130531060154433562) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 7674539171474529533974) (lf 3391789) (lf 3391789))) (node (node (lf 1286289) (lf 9150359765465805717532) (lf 1286289) (lf 1286289)) (node (lf 98531217821735768159698950) (lf 126450951569466) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1130531063107223622) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 7674638258362913259556) (lf 3457383) (lf 3457383)))) (node (node (node (lf 614411) (lf 94567328989228) (lf 8560262121186212380714) (lf 614411)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1035945568885227606) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 7231889363602151653384) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 123154631229498) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 8486421107193269551156) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641372183) (lf 1130494775330652172) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 8191102043237306908684) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 1117010364392734806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 9150539923744552026166) (lf 4228341815) (lf 4228341815)) (node (lf 122609909481630) (lf 1130512369261789222) (lf 122609909481630) (lf 122609909481630)) (node (lf 3506491) (lf 7305766419586253045782) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 8855256896282189807644) (lf 11476967587) (lf 11476967587)) (node (lf 7047159879) (lf 8486457142587358347328) (lf 7047159879) (lf 7047159879)) (node (lf 860263) (lf 1130534363252768862) (lf 860263) (lf 860263)) (node (lf 3391859) (lf 8781623046772594769956) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 7674701309857208188966) (lf 1335431)) (node (lf 6912663591) (lf 1008892084881145884) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 1080969471202246720) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 7674512142180183867400) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 1035926879670681652) (lf 7969876249829001691198) (lf 112711552835717)) (node (lf 7449468971) (lf 9150548925446248644652) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 136347495776346) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958549) (lf 8781505937789120135176) (lf 958549) (lf 958549))) (node (node (lf 12147925139) (lf 1008911876090232843) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 1116991671688183860) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 1130512368053829652) (lf 6510288983) (lf 6510288983)) (node (lf 3227925) (lf 8191264172823892541452) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 1117015860944044039) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1116992771199942710) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1130512369932877872) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 7453250302382673575962) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 7674755353052736733222) (lf 4630618117)) (node (lf 319497) (lf 810742496966901804) (lf 319497) (lf 319497)) (node (lf 44535388921869) (lf 1008918473831350348) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235950) (lf 7453178234893030866952) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695883) (lf 954863185889493046) (lf 8560181070686570725444) (lf 1695883)) (node (lf 3288719405) (lf 7822239241346715402292) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 138000118751274) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8191264170624869285896) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 1035940073810214988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 991297) (lf 1008906378532044854) (lf 991297) (lf 991297)) (node (lf 16711950553) (lf 1130494776270176282) (lf 16711950553) (lf 16711950553)) (node (lf 3522845) (lf 8781442893991406600212) (lf 3522845) (lf 3522845))) (node (node (lf 1826975) (lf 1117024657037197323) (lf 1826975) (lf 1826975)) (node (lf 5704884293) (lf 1035944469373550650) (lf 5704884293) (lf 5704884293)) (node (lf 56631493189671) (lf 1130525565012131902) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 7010510435711887654948) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 8191210146121038413866) (lf 581639)) (node (lf 90068884478223274941366282) (lf 918828887084318764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 1080980466318393428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510992432) (lf 6494001586253917896712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187981) (lf 1116992771199516683) (lf 8560289160376162697290) (lf 1187981)) (node (lf 1080969475564880016) (lf 1116991671687921716) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510599237829) (lf 1130507969201946632) (lf 121510599237829) (lf 121510599237829)) (node (lf 2048220) (lf 6272568601973985820684) (lf 2048220) (lf 2048220))) (node (node (lf 14563860617) (lf 1117009263874179083) (lf 14563860617) (lf 14563860617)) (node (lf 4094124061) (lf 918834385582129206) (lf 4094124061) (lf 4094124061)) (node (lf 1008927826794610844) (lf 1130500274499485732) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522861) (lf 7453223278585886048278) (lf 3522861) (lf 3522861))) (node (node (lf 15100780689) (lf 7822230220953321111580) (lf 15100780689) (lf 15100780689)) (node (lf 963883583311200390) (lf 136347495776314) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394310) (lf 1130525565817438282) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 7305766427282834440228) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1663115) (lf 819754097288069172) (lf 8560145030894435418160) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 9150449846254446313516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040730831) (lf 8486511197877514797142) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7969759126551875895304) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 7114014731) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 7896161325630509187124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 855760902866583564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 123154631229530) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 963870382929657910) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818520) (lf 1130525563401519142) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 8560145016600784257046) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 1035913683047759900) (lf 12013854883) (lf 12013854883)) (node (lf 7047094341) (lf 963875879414054976) (lf 7047094341) (lf 7047094341)) (node (lf 16175145191) (lf 6124949611188743929864) (lf 16175145191) (lf 16175145191)) (node (lf 3375481) (lf 7305676356389798494246) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286739) (lf 3506553) (lf 7010555472807673069606) (lf 286739)) (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 7047159889) (lf 9150548936441364922432) (lf 7047159889) (lf 7047159889)) (node (lf 61030211084363) (lf 7305541231908302716936) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 42333143932933) (lf 864790093561856052) (lf 7969885249331675054128) (lf 42333143932933)) (node (lf 792728653582860428) (lf 8855355984270085161004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 9150621006130030886998) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7453277314084833198088) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 136347495383051) (lf 14161207443) (lf 14161207443)) (node (lf 12148048020) (lf 9150539922645040398388) (lf 12148048020) (lf 12148048020)) (node (lf 122609976533143) (lf 936825696159399948) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 7674638245168773726220) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 9329000538) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 100062672404534) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321433) (lf 1130507971483648042) (lf 15101321433) (lf 15101321433)) (node (lf 3342663) (lf 7674755344256643710998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3539327) (lf 7305793449980110340134) (lf 1335443)) (node (lf 819750800901554310) (lf 9150593952646429409308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 8855392030659290234956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 7231799291609604079624) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046286980976582794) (lf 1116991671687872523) (lf 7674755366246876266558) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1008900881645305900) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 1080987063388291168) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147479) (lf 8191237149027105013768) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147990677) (lf 105560230330375) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220062870) (lf 1035926877456089140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 1130494776001740822) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 6272568606372032331796) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 126453166194790) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 1008911876090232890) (lf 13356277955) (lf 13356277955)) (node (lf 15638225061) (lf 999895882152001584) (lf 15638225061) (lf 15638225061)) (node (lf 3473749) (lf 7305766421785276301338) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 1008892084880637963) (lf 7969930279830390702118) (lf 13221568645)) (node (lf 303113) (lf 9150395803058917769260) (lf 303113) (lf 303113)) (node (lf 114912724082885) (lf 1080976068272013388) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 6272631650169745866760) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 100064886997046) (lf 8560262135479863541828) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 819754095341912116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 138002668888144) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 8560226073697495678984) (lf 8121032793) (lf 8121032793))) (node (node (lf 14429642899) (lf 963886877550231636) (lf 14429642899) (lf 14429642899)) (node (lf 34638576115755) (lf 7527136373262611120182) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224275530) (lf 1130511268944838682) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 8191210134026410508308) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 7084324429206577840156) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 123151745499194) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118569510) (lf 1130522266879852612) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408225) (lf 8191102056431446442020) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 8781541985277836836906) (lf 1122313)) (node (lf 95669055742090) (lf 94565114003500) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 7674593206973476683784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 112159514787898) (lf 8781650092559614853200) (lf 14026940553)) (node (lf 3959840803) (lf 8265006135112823734324) (lf 3959840803) (lf 3959840803)) (node (lf 972894631594852500) (lf 1130522262853320712) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014640652382) (lf 7453178237092054122508) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118757323341960) (lf 1008923973335646294) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094074909) (lf 9150503894947532996662) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 1130517866685792292) (lf 6376087639) (lf 6376087639)) (node (lf 3178809) (lf 7969741119849947774998) (lf 3178809) (lf 3178809))) (node (node (lf 1008911880251736208) (lf 819740897981153308) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5436399685) (lf 8486421113790339317824) (lf 5436399685) (lf 5436399685)) (node (lf 9076870067985174806694) (lf 1130525566220091472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375473) (lf 7969885242734605287460) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 7674638259462424887334) (lf 1106053)) (node (lf 12148056227) (lf 9150503880653881835548) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593296452) (lf 1080969471202115648) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 61030076801067) (lf 8559919828922833928200) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017446539126980612) (lf 963869285632622644) (lf 8560262124484747264048) (lf 81000834017446539126980612)) (node (lf 96768634421388) (lf 954857686116761644) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465229) (lf 1035951066443415642) (lf 5436465229) (lf 5436465229)) (node (lf 2056403) (lf 8781442887394336833544) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 954868679756480523) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 963869283418030132) (lf 3691307031) (lf 3691307031)) (node (lf 9076770979996205891734) (lf 1130534357749841932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 7305766414088694906892) (lf 3211535) (lf 3211535))) (node (node (lf 1279055281468424212) (lf 136347495645195) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592317) (lf 1008906379203444790) (lf 4362592317) (lf 4362592317)) (node (lf 15101272273) (lf 1130517867088445482) (lf 15101272273) (lf 15101272273)) (node (lf 3195211) (lf 7010510430214329516058) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 810733703893778460) (lf 8560172046994641551398) (lf 1089541)) (node (lf 8486322024707295297670) (lf 9150666010240467468316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 8486466156383682871372) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211051) (lf 7969669054559328321544) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187979) (lf 100059450884107) (lf 8781587032269226901566) (lf 1187979)) (node (lf 12819226795) (lf 9150620983040286703660) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118928) (lf 1117019159479009382) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974903) (lf 7674737322161552801800) (lf 974903) (lf 974903))) (node (node (lf 14295670933) (lf 1080969471201902603) (lf 14295670933) (lf 14295670933)) (node (lf 8120623157) (lf 1116991671688314932) (lf 8120623157) (lf 8120623157)) (node (lf 14564384981) (lf 1130512368188047382) (lf 14564384981) (lf 14564384981)) (node (lf 3244315) (lf 7453178241490100633620) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1117019159478976523) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1116998268757737530) (lf 13624729795) (lf 13624729795)) (node (lf 127558517031076) (lf 1071953476190060592) (lf 127558517031076) (lf 127558517031076)) (node (lf 3408215) (lf 7453376403172240179226) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 85769020735499) (lf 8560262118987189125158) (lf 11074183301)) (node (lf 7046832137) (lf 7896026213243641315372) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301381) (lf 8265105231896812109908) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 7453223270889304653832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957193) (lf 1035927979182309430) (lf 8560226107782356140102) (lf 1140957193)) (node (lf 106114751766673) (lf 918833285130829876) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486623812) (lf 1130484879457419272) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712122600) (lf 8781623031379431981064) (lf 16712122600) (lf 16712122600))) (node (node (lf 118209782210711) (lf 1008922873824018516) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455804051498) (lf 8265006136212335362102) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287405265141786) (lf 1130522264061280282) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 6272586621870053474326) (lf 3309867) (lf 3309867))) (node (node (lf 15100797085) (lf 8486276978811053899804) (lf 15100797085) (lf 15100797085)) (node (lf 1630279) (lf 136347495645242) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1130517868967493702) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 7969759141945038684196) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 94567328858156) (lf 8560226092389193351210) (lf 106507)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1080980466318524500) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 8781397851398063046664) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1204243) (lf 117657073008698) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9150449850652492824628) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1130485979237498892) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 1035945568885194763) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592315) (lf 8486457137089800208438) (lf 4362592315) (lf 4362592315)) (node (lf 123160269340830) (lf 1130500274633703462) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391803) (lf 7010528442413815775254) (lf 3391803) (lf 3391803))) (node (node (lf 3422904355) (lf 8264961085922410414108) (lf 3422904355) (lf 3422904355)) (node (lf 5973352519) (lf 7896161332227578953792) (lf 5973352519) (lf 5973352519)) (node (lf 7584161895) (lf 1130531064315183192) (lf 7584161895) (lf 7584161895)) (node (lf 3482023) (lf 8191291207615796346916) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 8781442903887011250214) (lf 1597573)) (node (lf 12148056197) (lf 8265105201110486532124) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 9150593972437638709312) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164705535475754) (lf 7231790284410349322248) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112711552868493) (lf 1008905281906409524) (lf 7305793463174249873470) (lf 112711552868493)) (node (lf 7449485359) (lf 8265105209906579554348) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 126450951569498) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7674701293364533772296) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 105559156588551) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 1035926877187555380) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 1130496974890811412) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 8560145011103226118156) (lf 3326223) (lf 3326223))) (node (node (lf 10537361557) (lf 1035951068926492768) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 8855473083357955145782) (lf 12953575601) (lf 12953575601)) (node (lf 6913024067) (lf 1130534359763107882) (lf 6913024067) (lf 6913024067)) (node (lf 3375437) (lf 8191102050933888303130) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 8191246172719034187814) (lf 4630585349)) (node (lf 7046750245) (lf 7527082324569524437036) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 1080976068271882316) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 6125012661583527231496) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 864791193341919286) (lf 7674737355146901635140) (lf 1695889)) (node (lf 16040583343) (lf 819754092120686644) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 137998105485324) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8781541966586139164680) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 112156226453515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532533) (lf 954863182198292534) (lf 532533) (lf 532533)) (node (lf 136904298930389) (lf 1130525562327777302) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391773) (lf 8560036929110215540756) (lf 3391773) (lf 3391773))) (node (node (lf 1302683) (lf 136347495776267) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 112157300195386) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1130514569895690302) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 8191327230915257237530) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 7010555475006696325162) (lf 73735)) (node (lf 58827831894059) (lf 8855256905078282829868) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769924) (lf 9150548947436481200212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722499121) (lf 8560027915313891016712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435957257) (lf 1080963975187660854) (lf 8781650087062056714310) (lf 5435957257)) (node (lf 864788446912544912) (lf 1035926877187293236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237843) (lf 1130494775062216712) (lf 121510599237843) (lf 121510599237843)) (node (lf 892989) (lf 7453151215494289850380) (lf 892989) (lf 892989))) (node (node (lf 14563860629) (lf 116555346771979) (lf 14563860629) (lf 14563860629)) (node (lf 4362575931) (lf 9150449851752004452406) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 8191048005539336503318) (lf 3440941) (lf 3440941))) (node (node (lf 1581213) (lf 6715425576528734748700) (lf 1581213) (lf 1581213)) (node (lf 127007486173379) (lf 1080990361923141690) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 1130534361642156102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506535) (lf 7969786163542802956324) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1155211) (lf 1080958477897957420) (lf 8560289142783976652842) (lf 1155211)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 117654858448982) (lf 14027448523) (lf 14027448523)) (node (lf 958547) (lf 7305676339897124077576) (lf 958547) (lf 958547))) (node (node (lf 3422773267) (lf 126450682773515) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 918833287144243252) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1130496974353940492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 8560036924712169029644) (lf 3285391) (lf 3285391))) (node (node (lf 85232590831888008332066826) (lf 1117010363385823243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 963870381855916086) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7453340372176197894166) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 5973270537) (lf 954868681233039424) (lf 5973270537) (lf 5973270537)) (node (lf 8121098345) (lf 1130534363923857512) (lf 8121098345) (lf 8121098345)) (node (lf 3424627) (lf 8560289139485441769508) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 7969849215037097885734) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1035913683048022044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1116998268758081600) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194667) (lf 6051207670890045292552) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552966797) (lf 98965107064884) (lf 8781532989073698357310) (lf 112711552966797)) (node (lf 4228243495) (lf 1035922479141044268) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 1117024657037197402) (lf 123709085573325) (lf 123709085573325)) (node (lf 958517) (lf 7305793433487435923464) (lf 958517) (lf 958517))) (node (node (lf 14295408787) (lf 1008911878976176192) (lf 14295408787) (lf 14295408787)) (node (lf 855784546461073558) (lf 8486511179185817124916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 1130525562193559572) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 8781559983183671934988) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 1117015861950873696) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 9150666024534118629430) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 1130514568956166192) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 7969759136447480545306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 963856091224653852) (lf 7969903258232626429990) (lf 2483200005)) (node (lf 860199) (lf 8264952087519248678956) (lf 860199) (lf 860199)) (node (lf 12249124497688531386436) (lf 8855446073854818779212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080995317645164718) (lf 7674539163777948139528) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302663) (lf 963870384875814966) (lf 7969930296323065118788) (lf 1302663)) (node (lf 4362477613) (lf 7896026217641687826484) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 138000521404464) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 8560199052099731406856) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 112159515033676) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1405189058732671028) (lf 1035927976698921014) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1117015867454570708) (lf 765696606900404250) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 7231979442191768993812) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 1117024658312331376) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1117009263874179130) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1130531062570352702) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 7305658340891777351716) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 8560145027595900534826) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 963864884029112364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990906280989720716) (lf 1117009263874228308) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577312605488510795824) (lf 7010510420318724866056) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 8191327260602071187536) (lf 11879456909)) (node (lf 1080969475564863632) (lf 7527136372163099492404) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 1130511267736879112) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986864223) (lf 7453160222693544607756) (lf 7986864223) (lf 7986864223))) (node (node (lf 1220745) (lf 1117009265149542484) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 8265060179407863906358) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 6494001593950499291158) (lf 3309873) (lf 3309873))) (node (node (lf 15101075613) (lf 8264952078723155656732) (lf 15101075613) (lf 15101075613)) (node (lf 1035941177349128326) (lf 1117024657037197370) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 1130531063375659082) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 7453340379872779288612) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155085) (lf 819754091852234763) (lf 7305793455477668479024) (lf 1155085)) (node (lf 97318390292645) (lf 7822338316140471222316) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1008923971389489238) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 8560054936911655288840) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 9329000506) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1130507969470382092) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 7969759128750899150860) (lf 3482023) (lf 3482023))) (node (node (lf 711654513434574986) (lf 126452897726554) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 8855401025763917086774) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818512) (lf 1130531060959739942) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522881) (lf 8781505945485701529622) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 85769020981276) (lf 15235080355) (lf 15235080355)) (node (lf 5436383241) (lf 8265105220901695832128) (lf 5436383241) (lf 5436383241)) (node (lf 16712016103) (lf 6272523563778688778248) (lf 16712016103) (lf 16712016103)) (node (lf 3408249) (lf 7453250308979743342630) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 7231916401692590342182) (lf 548883)) (node (lf 3557138469) (lf 864776896402423836) (lf 3557138469) (lf 3557138469)) (node (lf 5973352457) (lf 1008911876090445888) (lf 5973352457) (lf 5973352457)) (node (lf 61030211084331) (lf 7453115184498247565320) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 42334217805837) (lf 864790088797028363) (lf 7969930285327948841008) (lf 42334217805837)) (node (lf 96768634470564) (lf 9150503889449974857772) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040845519) (lf 1080981565830152278) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7674638242969750470664) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 136348770959418) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 963869282344288308) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1130517865075179532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 7969786150348663422988) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 131948912263179) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1080963973643976758) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321425) (lf 1130511270018580522) (lf 15101321425) (lf 15101321425)) (node (lf 3408201) (lf 8191327228716233981974) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 100064886702087) (lf 7453367402570055188518) (lf 1597587)) (node (lf 1035923583015338118) (lf 1035913683316555804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 9150539935839179931724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 7305586267904576503816) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 1116991672963498036) (lf 7969903271426765963326) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 1117015860944126048) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147447) (lf 8560172030501967134728) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 105560230330379) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 8855473082258443518004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 1130496975025029142) (lf 8120967257) (lf 8120967257)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1080990361923141643) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1035933474257109050) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 1130525564072607792) (lf 15637979301) (lf 15637979301)) (node (lf 3490133) (lf 7453340374375221149722) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 8191291208715307974694) (lf 10000375941)) (node (lf 860197) (lf 819749694074175532) (lf 860197) (lf 860197)) (node (lf 121510062301387) (lf 1117004865827848268) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856946281) (lf 6493992579054663139336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 8781560015069509140550) (lf 1695919)) (node (lf 106114751783085) (lf 8855256909476329340980) (lf 106114751783085) (lf 106114751783085)) (node (lf 963886882651390098) (lf 138003608412254) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13872496543863466164312) (lf 8781587002582412951560) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 963886874261880843) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115739) (lf 7822284278442500816950) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275482) (lf 1130512368456482842) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 7305793440084505690132) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 13758931077) (lf 126450683035706) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643239) (lf 1130525565414785092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 8560036937906308562980) (lf 3440993) (lf 3440993)))) (node (node (node (lf 139273) (lf 864785695783780396) (lf 7969903260431649685546) (lf 139273)) (node (lf 94569476931722) (lf 1080958476085575724) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1035944469642133588) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 7969741112153366380552) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1450129) (lf 116553870163979) (lf 8560289168072744091736) (lf 1450129)) (node (lf 3959840787) (lf 8486367063997741006900) (lf 3959840787) (lf 3959840787)) (node (lf 990909030104334484) (lf 1130525561388253192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652350) (lf 8191048000041778364428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269787) (lf 1008923970718318603) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 7896161326730020814902) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162959) (lf 1130525563267301412) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211577) (lf 8191102048734865047574) (lf 3211577) (lf 3211577))) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 5973270597) (lf 918839884214009920) (lf 5973270597) (lf 5973270597)) (node (lf 1908841) (lf 1130531063778312272) (lf 1908841) (lf 1908841)) (node (lf 3408241) (lf 7674755351953225105444) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 7969786164642314584102) (lf 1138821)) (node (lf 99517413499013) (lf 8486457122796149047324) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535097922191368) (lf 1116998268757950528) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 61030076604459) (lf 6051198663690790535176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 98965106933812) (lf 8781623053369664536624) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 123152416637018) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 7231979435594699227144) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 954868683447631936) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 8855401024664405458996) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1130485979774369812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 7453340366678639755276) (lf 3244303) (lf 3244303))) (node (node (lf 1279055281468424204) (lf 136348770959450) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592305) (lf 8855446061760190873654) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 1130522265135022122) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260747) (lf 7453232287984164061210) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 819740897712504843) (lf 7453376409769309945894) (lf 872488965)) (node (lf 3288653861) (lf 6715425585324827770924) (lf 3288653861) (lf 3288653861)) (node (lf 113263389532298) (lf 8855401037858544992332) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584211047) (lf 8191029983444245594120) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187975) (lf 100064886734902) (lf 8560262132181328658494) (lf 1187975)) (node (lf 16040452267) (lf 1080958476085968940) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 9150666050922397696102) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798679) (lf 7969885227341442498568) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 1116998269764829248) (lf 99516339626117) (lf 99516339626117)) (node (lf 532535) (lf 9150666023434607001652) (lf 532535) (lf 532535)) (node (lf 136904298930391) (lf 1130514567211335702) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 8781343814799604269076) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 963882476215304250) (lf 14161600707) (lf 14161600707)) (node (lf 15168209060) (lf 1130534360165761072) (lf 15168209060) (lf 15168209060)) (node (lf 3424599) (lf 7969903251635556663322) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 85771235967004) (lf 8781623047872106397734) (lf 13221666949)) (node (lf 860169) (lf 819749696221659180) (lf 860169) (lf 860169)) (node (lf 114912724033677) (lf 8486466160781729382484) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 7674584199774221926408) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 100064618692662) (lf 8191327255104513048646) (lf 3288473613)) (node (lf 132504104607917) (lf 963869282075623476) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486623764) (lf 1130485978969063432) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712122584) (lf 8560289124092278980616) (lf 16712122584) (lf 16712122584))) (node (node (lf 7896026205551422750854) (lf 1008922874092453972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455804051482) (lf 8486367065097252634678) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305045) (lf 999883787524096026) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 7010456384819777716246) (lf 3326251) (lf 3326251))) (node (node (lf 1581215) (lf 774704904928591900) (lf 1581215) (lf 1581215)) (node (lf 6912925767) (lf 1035951066443415610) (lf 6912925767) (lf 6912925767)) (node (lf 135805324288199) (lf 1130522267014070342) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408231) (lf 7305703376888051138596) (lf 3408231) (lf 3408231)))) (node (node (node (lf 221195) (lf 1008900883859898412) (lf 8781587021274110623786) (lf 221195)) (node (lf 33538393350187) (lf 7896071249239915102252) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 1117009263874359380) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367650955440) (lf 6494019600652427411464) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 6040272907) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 7896125296833490157620) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1130488178260787212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 117654858416139) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592311) (lf 954863183674900534) (lf 4362592311) (lf 4362592311)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 7453250300183650320406) (lf 3440955) (lf 3440955))) (node (node (lf 6644129827) (lf 8486322014807327686684) (lf 6644129827) (lf 6644129827)) (node (lf 7047094343) (lf 954868680159297600) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 1130534362850115672) (lf 8121032807) (lf 8121032807)) (node (lf 3506545) (lf 8191327236412815376420) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 7305766428382346068006) (lf 1138823)) (node (lf 810742502000967812) (lf 8486466129995403804700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829174317131) (lf 8855473088855513284672) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164705535279146) (lf 7305577260705321746440) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293049477) (lf 1035926879402246196) (lf 7453367415764194721854) (lf 95118293049477)) (node (lf 3154468903) (lf 963864885371519020) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 1080990361923141722) (lf 7584096337) (lf 7584096337)) (node (lf 1126035161941164210) (lf 7969849198544423469064) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182981046450943836164) (lf 105559156588555) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 98963160776756) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 1130500273425743892) (lf 5973401685) (lf 5973401685)) (node (lf 3178773) (lf 7453376395475658784780) (lf 3178773) (lf 3178773))) (node (node (lf 10537361549) (lf 123154631311456) (lf 10537361549) (lf 10537361549)) (node (lf 12953567408) (lf 9150620988537844842550) (lf 12953567408) (lf 12953567408)) (node (lf 6913024035) (lf 1130507971886301232) (lf 6913024035) (lf 6913024035)) (node (lf 3391821) (lf 8560036932408750424090) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 864776899690758172) (lf 8560181054193896308774) (lf 1409392645)) (node (lf 401447) (lf 7822230229749414133804) (lf 401447) (lf 401447)) (node (lf 44535388921925) (lf 1117004865827717196) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 7010456377123196321800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302667) (lf 918834388870463542) (lf 7969885260326791331908) (lf 1302667)) (node (lf 8781505959783715651750) (lf 7084369478396991160372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 137999045009434) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 7674755336560062316552) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 112159514902604) (lf 1237015) (lf 1237015)) (node (lf 8120705077) (lf 963870381587251254) (lf 8120705077) (lf 8120705077)) (node (lf 15101272277) (lf 1130534358420930582) (lf 15101272277) (lf 15101272277)) (node (lf 3440925) (lf 7010555462912068419604) (lf 3440925) (lf 3440925))) (node (node (lf 1302679) (lf 136348770959466) (lf 1302679) (lf 1302679)) (node (lf 8338874188302428700867) (lf 1117004865827602490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1130517868430622782) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 8781623041275036631066) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 1116978478823964700) (lf 7969786166841337839658) (lf 188423)) (node (lf 58827831861283) (lf 9150404810258172526636) (lf 58827831861283) (lf 58827831861283)) (node (lf 936861435992506508) (lf 1008922871206723668) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 8781388844198808289288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1080963975456096310) (lf 8191291228506517274698) (lf 5436219409)) (node (lf 1080969475564880044) (lf 98963160514612) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330785989) (lf 1130496974085505032) (lf 121510330785989) (lf 121510330785989)) (node (lf 208914994790460) (lf 5682272791614206427148) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1237129) (lf 1080980466318344203) (lf 1237129) (lf 1237129)) (node (lf 4094124085) (lf 7822338321638029361206) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 1130494776941264932) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 6125057705276382412822) (lf 3457325) (lf 3457325))) (node (node (lf 1843357) (lf 810733698726395932) (lf 1843357) (lf 1843357)) (node (lf 127008023044291) (lf 1117019159478976570) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1130517869235929162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 8560081973902582349860) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1269899) (lf 1116987274648551468) (lf 7231979457584931782704) (lf 1269899)) (node (lf 90673421238059478307651620) (lf 864785693569187884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 1080981565830021206) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 7453250292487068925960) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 126453166161978) (lf 5570256915) (lf 5570256915)) (node (lf 3557187605) (lf 8855355988668131672116) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151126) (lf 792710508083281932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 7010528436916257636364) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897477251082) (lf 1117010364661170262) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 8265105215404137693238) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 1130517866820010022) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211583) (lf 7969849206241004863510) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 864776894657544220) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 8855392024062220468288) (lf 7047012361) (lf 7047012361)) (node (lf 925801) (lf 5534653800828964536328) (lf 925801) (lf 925801)) (node (lf 3473779) (lf 6494019617145101828134) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 8191210143922015158310) (lf 1204363)) (node (lf 100617059360931) (lf 1080949679992815644) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979607107) (lf 9150666030031676768320) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 6124994647185017716744) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 98965375500340) (lf 7674737351848366751806) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 94565114265644) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 1035951066711900256) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 1035933476472012864) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 1008905279691817012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901719) (lf 1130534358286712852) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 7969930265536739541004) (lf 3211543) (lf 3211543))) (node (node (lf 10537312397) (lf 1117015860944044043) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 954868679756480570) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 936845487368699952) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 8191120065332397817882) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 963856087935844363) (lf 8191264187117543702566) (lf 9463472261)) (node (lf 7046750217) (lf 8486313016404165951532) (lf 7046750217) (lf 7046750217)) (node (lf 12249124497688531386380) (lf 9150593979034708475980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131957436039342) (lf 7969687068957837836296) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433735) (lf 963870385144250422) (lf 8191291225207982391364) (lf 1433735)) (node (lf 7583703085) (lf 819754094268170292) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 138001460928574) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 8781559980984648679432) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965446) (lf 1080976070084001868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638710399019) (lf 100062672142390) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909905995) (lf 1130496975293464602) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227943) (lf 7305766418486741418004) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 117653784674362) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 1130534361105285182) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539291) (lf 7453232293481722200100) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 94561892663303) (lf 8781505956480817807402) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 94564040261676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8486511196778003169364) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 7231871349203642138632) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 105557411708939) (lf 8560262142076933308496) (lf 14026940557)) (node (lf 1466419) (lf 7822284277342989189172) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1130512367248523272) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864191) (lf 8191029985643268849676) (lf 7986864191) (lf 7986864191))) (node (node (lf 1777813) (lf 117656804606038) (lf 1777813) (lf 1777813)) (node (lf 4362575917) (lf 8486421108292781178934) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034775) (lf 1130511269615927332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 7010510428015306260502) (lf 3424565) (lf 3424565))) (node (node (lf 1581201) (lf 810733701947621404) (lf 1581201) (lf 1581201)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 1130534361910591562) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506539) (lf 7674701308757696561188) (lf 3506539) (lf 3506539)))) (node (node (node (lf 24740152582149) (lf 819754097556504628) (lf 7674728336952530599984) (lf 24740152582149)) (node (lf 97318390292621) (lf 918828888023990316) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8855446079352376918102) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7010555456314998652936) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 131948912001035) (lf 14161191059) (lf 14161191059)) (node (lf 12148162724) (lf 8486457135990288580660) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881943) (lf 891789699885613068) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 8191120057635816423436) (lf 3514795) (lf 3514795))) (node (node (lf 86871888846986) (lf 126450683035659) (lf 86871888846986) (lf 86871888846986)) (node (lf 864796144030826654) (lf 9150548930943806783542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556769360) (lf 1071947978631921702) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1080949679992553500) (lf 12013887651) (lf 12013887651)) (node (lf 7047159877) (lf 8486466149786613104704) (lf 7047159877) (lf 7047159877)) (node (lf 136905372803303) (lf 6493884492663606050824) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424633) (lf 7674611237864660615206) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p37050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c40598385059a036c1448c0b851a0e0e0f98268800747246ca838323ce36bc1388d0d01b647246ca91e71b5e0e0c1388d0d00ea09b46b48049013e065c6aa8185070647246ca91e71b5e09c4686807504da35a4024809f033e347c051829100e203c48f280031a6e015c0d491e302721c84378870f01561bd48e28ddf0f1f37cc23091d4800747941c191c91b2a479c6d782711a1a01d41368d690092027c05181b900061bd46ef85411be644846f4878f09fe37bc1f685051ba91e3e0dc85730ad2031c0ee8384800736bc1388d0d0006377c37ad15b089611246ea8dc907ca37a20bcc8090e19000e6d782711a1a067c68f80f1086a0a4403a807123c237a433684610006472c6f991570f1e1bd4397817904a632640ea82c11815455e0388421073e37540eb9156800705d4395872f0dde1bd4386878f0156000c21051e1886a44842278df31b9247140d691e0a3cb479c1c191c923ca36528f3c1b9054e0e541c251e59b5e09b413880d31ad2343467580490a1d478e0dc8307061a0e241588d80a3c30e740ba84210e5e1f8c3c751df99d6477601f8068a3b701dc0bf51c18d1e1a0c02f8061064647028ecc1bf23511c664048718a39301e48e451d7889210ba8ead1211bd1451e03d9146a3a71be43a151d1a2b614428e7c2b10645473640e87d9901e1f628e4c2ad04c946ee03b91c887070e0c8e091baa39706c40d68d371aaa47260808182a38f011c04f51c588de11ac8e1cdd522b6377a8e0c0bd017e0e228dfcd81046e36ba8ddc383237a46dc8dd8ceaa36f46dc03451bd816202cc1c451bb848a08ec6b48d81237301848dac2b10df707c4112438387061bec0b18cea8df71bec34186cd0df617f411d82451b0235a4556c061056207c41134a5d90421fae32d86fd8dfa1faa37dca5d23722ac41c1836902c633ac8dd85fb155a164c35491b50fa21bec40f86e6a36b179c2df91b50b8146ee1248daf054e039c16c51b98bce0e0c2898369236546de3458043008a16ba8dac3f1047237a43338daea3671a8437391a7a20643c252ed1a714b946c62b08578a34f17e46fa4a5d8d1616ac2d480511bea2974891824f19d529766fa8de90cd210245598ceb0cae44c46d743838d1637bc1c185ab0b5237d40288405081637a48918cea870729741c191a7156146be00a91ab8052085a8d3c5e714ba37bc8d38ab30bf62ab435485932356207c37d87d10b7e0fd41f683e719d637a46e491ad808a448a8d5c3690dcd469e52e8aa30bce0da434686830c3a469c32c87e50e021f5c40c86eb0dce15742b286771536184c28585410386052c8d48d54a34f21dc6f7848b07da0fe42038491092e37546e48ceb150e2a9c8ad804522862a2606c806894bb469c0e181491bde050c8d48d550db21a3428f852515262974544816f09c6049c4e451a980ee060a8d3d1a71bde1a343418319056234dc3628df5235246ac2868dd50ad213bc6f98a950ac22a4a8d5c0610ba246ac0148226a3571a3434183dd07be120c28551a99bde1b146fa8d370d1e1a3434191a90a1a375427783390a4a28e48be8a88a353018434585d12352089c0f885aea3530e9436c912507ba120c2c751a78d1e1a0c19143838d061b3a1c0c38301860e028d2c2b50c8603141c251a38a4e125c2fa9164a3431554270519f8a561b3a8cec1fb03fa1a5a37fc6ff1009466e0a48322a3331a8c2f790f0831b05bc0c651978d421ba28cac1252321464e35783cf09e946461748300a3031b5c2be91811019463e35c86cea31b460c2bd518ba29a00aa8c4c6b70a661b3a8c3c6ad0dd146162bc91838f42460640787c4a2ff12f42968557024e138a8bec12d06011fd63fa86808e6f1cdc3d1c8010f4545ee2ff91798d6a1b328bbc7bd0f961dca8bac79f0f6b206c3da51738bfe1b2a8b8c0e705a945be27a879f0f57206c3d5475f90021d7a8b6c2d305960322131c2ab04c545ae2aa83c308a945a6372865922cf206440d87e4a2cb43c48b1c57909671ffc40087c6895312a405a84b2a2c31a6c28b84b70999457e00880270795457603c81f3055a098a215c3ad0855456e03d847d075a10ca8acd1591d820fbc7575159a2aa3b141f98eaca2af120c0e285050ad5455620283ed1d65454e03183dd0d760f6a8a8c7e30e45453e05d80c1005545360fa81f70d2d452e031847d07b5452603d8ce7228f11fc21951458d6e15a28a1c55108b1450634286910a1544fe23c81bb0ad544f635a86d0a277118424d5139a24244aa89bc55108b944d62c38479096144ce06181e4a2630174897c0e300d1143e02e8068885701ec23e842a8a13143c3438508a25b162c36d512b99c2150467351298b021b6a893c50b0a121aec892511f80f60e9c88f512588ee15b603183a507b915a62b680c50ad1448e02e80e500d144860dd858708f215ba88fc44508ea10aa88ec47707b5446e26184c50d2a0bfc88cc215041a00aa88bc68d222b156436d51138836187c888c545221f1b5c3da910d9036202a885c2af04c9442613b87578dae1d5c3f68812a20f154436d51058d2a1a1c0de81bf0641440e3fd91019036206287fc4bf098200aa87ec6250582197a87dc55f21f312ec2a250ed8a36123c87650f78a3e149c5fe50f58a3e149c5bb50f3980a146c60a50f18d321b1a877c491092e30fa876c3cf0819) (ReplayFast.packedGroup 6 0x13b45bd52a3a5360d5c170834f0eea1dfc412833917361a0c36785330a762dec9418b8ca52b4a6c469929516a2350c94ec1b503aa05fa94dd29d0d1e4a8c6a18077036a4a6c0c180fb06014a8e8f381b907120ac494f92a1a256350294fc1b923ce1a3c93691d923d60c0401280112396085a94ec68f05fe4a6e341833306562c5c59686cf0a6614ec5868b1f097615949418547253320743dbc80f0f6d4a5e9068748a52b0e2c1c0868306760cbc5cd8b850d9e14cc29d8b7b0ad215946dd47ff90021ffa949c71301554a466a181bd1a554a3e3d987cb10451e8640787a0a51b0494180528b84d23612943c321250b0e2c943928497b319445ec528997524a1e1b9836d16a14a161b78b3ea5071aac2b186e8a50336d42368dbea4ff01dc1338265004a030c8d4527d860249ee0da80fb030546ee0da91ea837b06f48dd419b80ee03ec0cd8180a42f0b8c1b9834ea38f036c8e3480b90161b5a904c2b508f6198431f4819903620648cb51df9a7e183c6a44577857215dc37791c1046e09041248d57242e33522bbc68f0d060ad40dc83890aee0c8c11b824902ae3352895c2371a7535968958cd08aef0ad40dc8389238247241b483190aee18ec32182270c8a117c23d8487004a07c48ec91ff24020e2418c82b9070a0e2c90491df00ae09046ac8cf11aca0a4406882c48aef175c2e69209057249e493b91f50d1a1a0c28886cd0c5249ec23d85771546159454d4577a4ee092c36c8dd31bce46cc27985130aee163c54a527b81c218fc0648671001e448a93cd121090e19c431f5277849637c293ac47b019149ce243856ea4b311bc2359258a4e3090c6ab526f81b248c2936c0fb23b1497e05581790e8d1d164038744a497497c9258cf4951300fc544526b9b16456c6c45269885e112421a802f0115499e0f585bd0439499609c8d26a4c7034c0678ccaa4c308bc11c8cd2a4bf09d41388d58a4bb33848ad8cdea4b711b423892599aea456c6b9525780ae02ac8fe8140a4ab13ac27985731af5494e06b80aa8ed7206c3b55251818a0e22927c30d1725112603d915b085e34042248dcca49b13b463a524b84da33c2924c68f0d0606e41918388a48f35d42de8dcaa48b2024382510d8d021b5c88687f0a48748fc37452418d32465c91fc6d7221a2062380c70110321ba291ecdcd246a379291dcd01246a342a408c8110dad48e6024809e8e7b1cf491bc8090e8d48d62419210a4671c2c4038702a46301d401f809ea45f18b45e9522d992e2f540b78a28a4571b6401f80410349475e23a91d6a45311b42388dcaa44f1c3c05552259b261b146c7522380b2016c6b9522188fe15ca90fc1e704d1475e03a91d6a43b0e7c27983d2a437009413452118a0a15ca8f2c46d08e2455e6ce915b1b351d76307839f0a82109a37cd15b1ba11bbe8ab91cb23920ac400186ef1b0633d414a806d019e06e41c28389060e0c6469386f90eba486490891e4a433015c8fd475d88ce11cc6c691211b211be607680f323b234fa377c6ef0006455c8e582b100c206e41c28389060e0c643ae8ced0df209b467892170492332a90bc0e123dd484e02191228df3015c1c5829b00e2484c37c8d0701d20924665824119e24856021850e8df3035c23386f8858b0b14055521383524844677475d8eba482603092030482038469191ef808601a23aec271071601c4030805723de06a4124920901d203843ae846719c548260678271053601c490480c910da21840b781d51055482607981a900ae117c8fd51ef80c2484412491ef19a234e4070804324111bbe00191570562018467c81b9070a0e2418383190dde34a402b829b00e244846d080d108ce48446a091f101e647ea378c6f10e4204e2377cd29053601c46d384730dde3504908c1d523b51bbe0d8805701e6484439086ef0de2061c3878d17015603340ae8cd8a42306c4907c05702711bbe38f87210dde1bc4395870f02ea02ac2a080cb01a236746d0807b08ea03228abc1b922ad47ee8fd80aaa41b1fe4390520780c201a28fec7210ff21c3a8fdc71122a204e28fac249049633a28abc2b101b647d40f8804900ea455c0308003070a0e24064838b060e0c6422f91eb23f609ac8ff8227240e48248fe8d831a520a6c02b80f300d2336409c87210de21c3c03380aaa41701a466c51fd88be0184345868323fa176c23b80692406015c124875ca3fb01842e880692406092402b845f0d1a1a0c66f8cd70eba11d423c913919c21444673860f09e631d23aec29523fa338c37cc0ab0ca20b1638982c50df21d72904cd41049201a46685207a3e201a490181a9240b092466852038492333a900d2011aa206c46905201835206b469a51ff80de01c469f51fd81ae034c67151fb83e2012434791c723f30c0410b51f7877e16a28fac1b923bd47ce3188a3ea3e335040d48d28a3cb34fc0d48d26a38f01d40cf91c6a3bf479401f91dea3df09046a051e98fc61cba8f2c2b100ea455c143838501b6075404f51dfa3be356c1248cd2a3bf09041228cd89abf357c66983eb1ac1455e0fc82688007000c8f080611ad247948ab824523bd47868f08003a3ca000c1418daf23d2092467551ed835204e28f5c19723b547a68f2804900ba455c03451e58006478e8f391caa3c336041188d68a3970a241468079055a0e0a8abc003015a)) (q (ReplayFast.packedGroup 6 0x1de41e6933b0162030c05e81e725924bd43458683044e08942ed83070cce4bbc1bc535da6924c7c9aa8349036a0b1496491ff2696069c02a92f501561c443f18779079a4cec05880c3017a1a2c34182d926ba199c2ed535d84560b54183838b06f14d6e69a8d1d1a1603cc0c38172a6b307bc0f693578c4e44329aac2c5259206d49a9d1d926a3477c6aa44278c1e109a9a7c1bb269b1b8c6c852f585324bd298fc0c5016e104c2178445263d361e1f58d86a63f4d2498f83eb0dc6372298fc1bb263d4d2e9a4847108de06ec6f95349a6760314061863f0cca4d1e16292ed049e0fc46f353458866362a9a1c1bb037236ea99dc249267606e46cb533b858a092406280c3267647946d792f71b3611bc0dd8da6a6770b1496482491b060a640da8d41069232f48ff81a7018a030c02a80ab0e1a202439587470f1a4cec6cd915b1b3a4cfc97b8daf0c1e2f2412f825d08461b7c2a1800503de07b4313817326830d9c886533f85320d24003800902f6107c12f533b84924cec99ec3f71b554cee12482c525da36bc0dd93398dc6369a99bc24d1ba54c7e06280b71bb6456c2198dd1074e4c7a99ad15b1bb548a69148dd508d2377a0e2cdbb038a34aa999c70b01554cc68eb8db4a65f09346ee532d849a36f2995d2fb05263612162c1b705894ca66d585cb1b354c9e6a092d51aa54c96235846f1b6a4c8e8ad8db2a6434c8414f82a11add4c866c0829d1b7d1be637c8ddaa63f0fac6e3531d83e608cc6b3438384660e0a98dc5411b394c6669d82391a814c5e96282331a714c561198cf0a61f183c5e4825b084a109c1a1834b0dba4c3a989c60f17914c4606980d51a52199469842c5858a08ec692530f8c4e0e841d1910ca5ab031406192d4a61b183c6c242c584760b12985c80f26131fcc340530783d60d241358258a60b199c16d530183763542162c137036a031406180b70d1e1a0c3468d3b249206ec1938d6f1af60b148e885411aea456c2198d730a2200a427982691ad60d2492cc36f166d47461b792ea858b06ec6bd9259018604dc9248d6f0d1e1a0c19381b51a7601bc0d380c5016e01549808d810c7e19148e88d6b04d20994014826b086635d42a09303059e35b4069829305894c0e5a58373174547460dd8d7b018604dc9248d6f036a34ec341868d0692073c5d185410aca35d48e88ba0a60306ec6bd80c3026e49243718d6ea5ff0d241bc528b818602dc0f381eb2515355e1228d56a5fb36549628d68a5f70a641488d96a5f30314061846908da37446f992f78bae190a689c60f1bb5066e017803119e6066c68952f585423652979c30b1b69357e06280b700ca358c8ad8433074e357a978c30b1b094bbe1c582daa5db031406185cd0c85471623991c4a5d70db459c52e98fc61de2973c66705b14b966cb830f1a514b8e07981a900e20d241878173257e4b86906872ca5bf4a145d44179801602ac0bc86ec8e271c4c12c92dd8f821d326adc6630c750e0e6ad8d8300f20e0a96dc2a90c854b6696c8d54a58b07cc96252d9869236523c2c77b0f094b5e03a827f04c94b56331863ea5a748cc05552d180920a040f98216a59f1c3405552cd855219a2965cd830692365a964c07925394b1e06e82d4a58b01e413e8266a58707c410b52c181620b5295fc0f302714af625d855f0a8d4aee03086faa57306fc95bc2a707094ace0388258a3b305fc36392b323b14ad61ae835515ad4ace0de868f0d0606d48f591e3064149f631a868b0d064aca8ecd1d9048a1b1c0de817f0d1e1a0c19091e70492356a8ecc6c700ee05fc34792b523b249f410b51d9837a1a3c341802503e2476419352b580ee00440da8182a567176c23b8668a5630a3414592ab854609a2902c81d0edb203c3b64d118fc61d2a363d2ab1a821b1c688815d24094abe1248d40a55b0174020912ea557479c0bf868f0d060c8436381511a214aa63478683063d4a9e3a687c10e114a9606e828305a93536350856123451b1e0bf86c7066a0ce49528d4ca47301d406e828324714a96347868302c6056466883210492440e8f38d409a9b043436c86830d1a138c3678c6f183a044c0ea8a2a8d8f043434783010db21a349528b2d0d8e138c6a6852516011b1e9528b2d0d422c5c65b817f0d1e1a0c28992a71aa216142b4814906420da42fc919722061b1a953c5610aca2c7c2988b0ca54b2c5c34186cf0a6614ec58685690aca354294ec1f9055609a294dc68f06011bde3a6800b0f821bda94acd350dc634da936c2a5044944ae36b87fd101e20320bfc17f24da0dcc89548cf8a220564283417fa2564a149448b8511a6233c0ea81cf03c605fc5c685611aa215bc890848324f7352c1f88d46919f233c89588d3250a4a2494e8cd0919f234c467912b250a4a2436c868f0d1a07540e7816313e205fc18084e31a222b140898b6e919f233c03b927a919f44ac942928906d20e5c895815d19a249b4467823b048a4a52467c373119d4a5669c86fb1a7549b6936929b1a42054494a52a38cca18fa94dc8fd253606d40bf529b832a4a56347929506022b5a94ac32b167d49b659f830b22551bfe37f87a68df70a9437d51b5896615ea895d12b25362cfa895d2952536233c34786830d1a4a8c56282ff060249b48da912b1a76350411d82a719a20e240b08153038e35342858d211aa2) (q (ReplayFast.packedGroup 6 0x364403c929d055e09a498e8d7aa6f7377411f8d74a6f301ec240842f086603241d380db08b94dde23d868b0d060ad490483890c860c642f05373838a36d415a838906324c429b7c4a501914db606d80c8a62308ec6ba42c58a820d249888d2300f24a74157826903e64d54162536b81be0a329aac079055e09a4014848108650b161628d74a6230d242a0816f02e201bc0e28055079a11bc988848b01d211ec9438d8b263601ec21780cd005e032421a808b051e4b4a988c541038a1b6468f807b090210bc21983a708ba036c1f880c9055e3632943c47b0d161a0c03c929d055e18fc32186610bc149362a086d91a3e01ec240842f086600a41d3845d00fa0fc498d82af04d1347e6c58079253a0abc37bc2691aea07cc162c2331ac5071606180c5036a071406980cd01aa0b146a08cef1a96475c9519354858b071406a80cd01a60b1406280c3037206ec37b8449250e4bb49888d1f1b76376c6f983492625347e9889287038a033406a80c50dee11240dc924d17924dac3718d1ea6d74a1c92680c3018a0b140e280d301aa1bdc97681b71a6e37a49b58bbf09da158c6f7858d17894dae0d381b5058a4b248ff9287036e06e498880c3018a071406980d50dee4bb49b6872d0ff21c8469b80f300aa4d8e275813aa49b4c4406180c5058a071406980d50dee4bb494380cd089206ec0dc81b70d061a341a48d2b1b7e36d430793630a1649346dc53638372031416281c501a603549888349019a33f46db92c9259602c42c684ab0962113c3338db1080636f2988c0c3018a0b140e280d301aa1bdc97681bb03724b249b952ed8c7e4bdc6cd86651b994a1e0e280cd01aa031437b8449037606e406982c50186357c976935d26c61bdc0dd80c3018a0b140e280d3019a0354976935d2592348c0dc8d5f069206dc34786830c1e073c9438ba8a5db18fc97b92ed1b991bde0dd81b9036e071406a80cd058a4b24341868d079a144498886f726e64dbc1a48bc9177e4dd4307936b26754dd66f984f31a6d4dbe3468683079a14446dd8d2b1b7e36dc67e84f323ae347c63a46f7a62206ec0dc81c501aa0334069933126d64cec2a086f71b4d4dae9a386e31a16475c6f253479a1a475c6f4533ba6c6377a37bc2c52592071406680d503764c6c0dc9331069206dc99d80f3262202a40da91ff01860e7c2a08df31a16183c37b8d672472072c95253319b7636dc67e854126614cee9af8ced23ae34c298dcd9119ea36342a091d71b154c4634681bb0d0606dc1e685110372071406a80d3058a4b2406280c30c7e4c443bc931b268e1994965933b1b4d4d1e6db8de506924cee2798bbea637071406980c5018618fc0dd80cd268e4bb63328cf91b4e475c98d529587ee379a3bccd830cca363237bc055006607a437b825e838b0b140da80c5018607143bc8d4722b64bdc9aa4779838a4cec0da82c5259247fc0d380c50186015497681b7037206ec9a4929501561c34404872b0e8e1e349b792f726ea05d49b58778a6eb4dbc8ad937326da4da4079817b06b60d241a58cbf1b7636d43078427084a00241d083a30dba4d5c12d536d9a6e4db46df5373a6c236129b8c6e31b294dbe6968d891b664db6079834902f54dae0ba817701e60d2469553699a5634bc9b2d33f084d344e3718d128e2b1c5405552ed838a4cec0da82c5259247fc0d380c5018601540db81b90376357c9a48d23252a0d24055870d10121cac3a3878d25da4d6c8ad935d26be4d940798172a6cb4d649b1c6e31bb54d661a4860f0a82150c99f825d04be108c66386df06ce4d629afcd350a8234ba9aecdf30a82470a9adcdd50dc63742976c2c5018603140e2933b0c7e4bb497b86651ba610246e6534f9a6e11b4697534ba592362497b92f8a6934d2414c829b1b664bdc6df5349a59236146c492f725e94be6935846d1b291d7697a875ca52b03140619295238a374497c9334a52b18fc97b86651ba211946e64d5f9b6636ec8ad85411b69348e93585411b2107160e2935c9a3f183c6da477981e6349a0e2c1c50ef24d241e682c525921a0c34681b903764d0c6c28dbf1a3e34ac28884f31b6a183c2a08c748ebb361414d8dbe838b1de49a59349036a0b1496491ff034e015409b81c3038a36146df829b01561c34404878d1a3e1d746da4d1f8ef2031405b843307d60e9c6d84779a6964d2499d81b5058a4b248ff81a7017a01541b492f501561c34404872b0e8e4d740db81bb1a3e1de46af817326c2001407880f304b2343c135935f238e348c1398cec9abf0b1496481b525b20d249a74d1fa3fe347c0bd80f32529347e96c834926991de60c281b5058a4b248ff934b034e01549a492f501564d740dd81b70ef21c3440487470e564cec0b7936126c6347c9b2935b26ce09ac6af5367818a02c405b86d9013e029400a804b086611529b2d23926b74d6c3718d0c9a3f01f40c3935b0dc6347a6afc1b5058a4b248ff825904ba07a46b4860f1abd4d8e3bc83f507e2057c6f15361a69a36529afc68f0d060c8437d535da69206d406280b726aa10cc98fc3eb074e3512977c435085d1de616292c926921de49a78d948ef34d2498f9355036a0b1496491ff2696069c02a92f501561c34404874706921de412c826b26b91de69a4931f26aa0d240da82c5259247fc9a581a700aa4bd405587110fc6) (ReplayFast.packedGroup 6 0x1c3c3fc87831a3e4d1498ec4870ae613ac0d5806f246a4c6c6b5849b1a4d4c6e157863f0c86172c98e86709a3f0714243857309d615bc02a8d1f073e0f4c2d983f507e2190c15793119b1a160c6c74779890e15cc27581ab00de1a2c34182b9055218fc32186630bc2018c91a80e7019201e46c58d6b0ef2349c14e8461093703cc1879256858b126c1628dc7a2b637441f583f11b8e447c6f242c580ce0b12977c5bd17a54b5e15192d6858b0b1424d8ddb25de36ec11d938f1af54bbe162849b1be611b4037805503560a84055870d10121cac3a3878d25de4b246c8860f06924d6412f800502e54bbe162849b1be611b403781ab00aa0a84055870d10121d1c6bd92ef1b22183c1a481eb04bd4bbe24d8d7b058a37cc236806f0356015415080ab25de08e46d352ef80f21c3440486ed0e16201c381849b00de015415192d704ca09a4685826b03ce00bc20cd315011210646ccc16d0015126e16293110936366498d92ef019a03549c79330a5df126c16293111b324c6c6df829b00f647140d6806f00aa02ac38588070e064dc43778d971abe0fc46db92ef26614dc6162849b2622366498d82a5038a48b49d09347a3ce36da98dc1ad00de4c6c152939b26360a949a3531ba7324c6c9a3c6e3238a0a6402a80ab0e16201c381915b1baa36bc1f8807b268e37a4977c27108ea4bbc98a531b8dc64c6a6d8c0b505b5366616293111b324dc403d80c708660e9c8ad8db1054e4e226d8cd5f07d636c29b8c07b018e10cc1d3915b26e14e6606680d50dc64d1a9b8c6e31baa0fac6e44d99a6224dc46cc80d3019a035499891e72731366624d82c526e236fc14d931122b647140d6806f00aa02ac38787f9273e4d1439f83f1273a447c6cc539f858a471403781ad09364dc46df829b00aa02ac38787f90e7e4c448ad81c5245a4e7c9d0d15b07e24e5a9cfd39d1b9948b603d922ca73b0a6c0e280551aee36dc0f585bd07120c1c10e5397a3ce36ca9b8c2c526221b8c9b85383874e037422e5371a72a4c6e8ad8dd500f607141f88de9245b11d407586f5a70610ca24dc2c50dea126c964938f1b09126e37a8d8709360ab41518d699ade355e11c8d968937361c16286f51b7e4c4403d931b04d207cc24d829f1aad126e03d8269005210c421a843308ea07cc132826b0d06456c34585e5238a06b4037805501561c2c40387030f3a4c546b492d7013a19b42b09371245a126c6bb85bd1b994dc6316862f245e05bc5134dbf800636fa6c3c23b1ad51bd6988807b0dea031c21983a726e24b246c38d22a6e31bd49b882a3272d4e6e06980d527334e1c8eb8da0a72f0b1437193959b024e4e11c8daea6e30b149b846f5a6220b1498d86f525924dc298dc07b038a032c06980cd01aa4c6c134801b019211d46d092d71a0d1bd6162836926424c448e281ad00de0154055870b100e1c0c37186f4a62b00bc0464d69a62a33ca37ac07b00de3654132826904d600a40f984311ad210d437a8033011a34329c8c0e901914c462a082c526224e346da938fa3ce1bba9c6c6e31bbd4e2e1848d74a6e701ec2408433003a4dbe9b7863e858b0b149c5937308f60b1431f86650cc2369c1268df0a6e70b149b9938b85520acc9c65373858a37949b9938aa71b369c11c8d7aa717190c16283f11ba24bdc2e58d7b047e37c29b9c2c51bca12141f88dd0858b4dcc16282b30552031c05c854126fe456c2178445271336649a2538781a6033467c4d9987d635c411c8d98a70b360c9c0c2391ad54dfe15982a9249909be137910ca6e70b1415982a90a8249348ad937326f735dc9bcc2391b414dce1f893459ae64cbe11c8d9aa49b4dac6ce42c58a82071499781c50db24d1431f8643058a01ec217924d08650b169a286430c7e0b142a08db523ce19c46ce85cd26d708e46ba5345858a4d142a081ad00de071422f84850902372c6da93731bae0e249af80d5060e03cc27992570522479c6ce53458a824d1431f936b26aa36341f8926aa6d707146da8d8b070a01e494e82651aea0b3c11c8d9ca68b02ec24086f78dee362a162c541038a0b14997c47b0c7e4e14992c47b0c7e1994330932ea63b01e4134801b26d50b160e286d9058a01ec240842f086618fc321924d803a0e9c9a280c8858b493414c82c50a8206b4037805526be375c06a846501561c3c3fc873f263a190c2d983f11b964bdc6ba830f03d60872162c541058a071402f932508f618fc332936b26de362c6ce80e9019201d4681828904e221829b7c07b26de10ba9b5c07904ca09a406481f326d54c9602f81c50db24de49925345a6fe1172992c5411bae4c9432183f11b964bdc2e5937aa64b150498ecdd7090a0fc46e5524d8a824c749aa924d24d54c766c580790def4a7437b42c5858a4c746dd91e70492369a162c16f02e201bc02a82c5268a122c9c0828f05520ad415793311b0a4c946cb80cd005e09c49698088a7034d1423d81c50c7e4e049c2c07b085e10cc2529383803a03229c0d34508f618fc33086650a824cbe9978d9ca68b0b1436c934500f612042178433074e117403e9381056a4cc41f88d5ea7034d1403d8481085e1b6421983a708ba00740e2863f0c8603249bfc0dd0bf619c29bec26d0aed4d1616285411b6a479c1248d9c858b15041a482c50036005c00e80bf018209a49a2531d8692)))) (q (q (ReplayFast.packedGroup 6 0x470c233933682db00d416281c503de11fc2b7847108c605b422482b317524dcc6e1d39d0c7d112603d847f086600740e28def083344849bd441587ea0fac6e2416da3aa0b1201ac2c5038a07bc23f856f00f610cc1d3842f086a456c20c8299035601bc02a80ab0e161c3c40387f90e061c8420a8dc1006a05b49bc8ba91b360ff4224827101192ea603d8433074e007421782a5245a032406e913682db07bc03d82c508fe10cc1d3915b038a15bc1cc857309d6106414c806f03560154055870b100e10546e080350e1a2024376870303d6126c0058d2d02da13fc93485ef880e373a20ac3f107ea0fac6e285831b8507be20c834903560b1403781c500aa07bc22f857309d617bc20a8dcb00c648d469780f302761c8c3f1874b175244ec6ef84672242375a89dc2b325ed2ea6697845f05320da40e2868f0d0635d419381eb061e097c45786330472377c6f78d9c882b0b1420c81ef0bde071422f856f069211b42308415083a2ed45d491d505664bb415c913a9753071422f856f06d207143478683266e48d4193928503c62ea299bd1211b9944ee31f8643094637342e586709bdf1a2c34182a90c7e190c6cc93988bdf0f3423484632452375c9bf932483df106414c81ab058a01bc0e2805501561c3438788090ff21cac3a3878d0e4207bc2f781ed1b9648d424193631a5d17be0f78419053201bc0d5805501561c3c3fc8721058a07146f6857309d6374c36593790bde126c6e592351a5d1b2e15992f70c861b2c6cd85cd266d374e0e28ded0ae613ac02a93950f3b03cc09d46cb854a0ae497692f70c7e198c2048dd28bdf0b140e28ded0ade15d42b984eb08320a6403781ab00aa02ac38787f90e421c3440487470e16201c3ce83490aba1a0c9bc81eb04be106c24d93951bde4e8431c864522764e8c2c1866109461b2c5d98bb70bde08e46d553a3a47a34c29d0c239273f08fc9944def855237ba9cacdd5246a34da24dc1ab00de126a6f7cded00aa02ac38588070f3a0da40e2868f0d0637bc9888dd500c648d46cc83271a6e0c3c45753118c7e1994331823f1bcd37be0e28ded0ade15d42b9913b0c8a101c31f8def09fa37526f6c483090e37520f7c419053201bc0d5805501561c34404878d0e8e1cac16281c51bda07b40f7856f196b0fd41f88dd90b06375a0f7c419053201bc0d5805501561c34404872b0e8e1e346f681ed058a11e49cf41ed86920a640d5806f0a864cfc307842304be23f412e84350c4e00140f481ef03da09ac36f8173030a0d9c043910d196a32e402480a69bdb0b149ca8ded2622377c24382b30c7e4c949cec6430b9a19c2988c2c5038a4e7406382b30ade0fd41f893109bdb4e549268419053201bc0d5805501561c3c3fc87830e1a20243a3872b04a20da416281c5267e0fc46b8936d0ae615bc15b84eb07a60fdc1fa85b30c724dec2c186611bd94e569ca82a5273a377c992939f87e2375a9cec419053201bc0d5805501561c3c3fc87830e1a20243a3872b058a4cfc1f8936ca72b0f34162868b0d064e546ef848727370aa431f86432733198c2f0539588320a6403781ab00aa02ac38787f90f061c3440487470e560b140e2933f07e235c49b6856f055237a49c9c58307ea37ba9b6c1c500aa35c42b9856f09d60f4c1fa85b30c864c466f485831bdd35c623c84871bd110660d582c500de106403d915b08fe10cc0148d7125f24a749aa826905464d142389394a5f3104c9358463224236326b8c1c508fe15cc275807b08660e9c1cc802922b60da402a92f9253a4d541349321054602ac38787f90f064e549a2805507a60fac2de8d70a5f311fc209931124d5106616281c51a3e4e4c20c8471245211b497c806300f24a7492d82391b3a0a8c6cc4419a7260a840d582c500de071402a80ab0e1e1fe43908419259233c46c4923509064d8c6934cf1a59233c4988c1c50ade0fd41f8931099e34b2423c83f11b1910669c982a103560b149c7841919e20b140d582a100de0154055870f0ff21c849b69379838a01546b99235090634949b1c57301e64d8a9b6c2a100aa02ac38787f90e420da40e2936d018e15cc275932f246a08e409fc05525ca04fc694536d80f207141328269003607cc146932f09064db2678c2a10356493403781c519e235b49bc80c70ade0fd41f88d799af2160c6bb537980f209a40f9927099e30e7c02a80ab0e1e1fe43c181c50b7a0fc41e984eb0ae611e49bc441980f201bc02a80ab058a071415192c525ae0994134826b0036079c6788d990832372a6ccc4831ac3039c06444198e1a2024376870b100e1c0c03780551ac23404019841899e301bc02a80ab0e1a2024376870b100e1c0c6788033046635d4679839f1b3133c638688090dda1c2c403870300de01546b18cf1073e00bc6cccd9901114e3e150806f03560154055870f0ff21e0c0e28d8b1ad64e646c4923509064e3c6935399838a01541cf85bd07a60fc42758d8d08f215ca9c9c2c51a3e365403c929d1b024bf49c9538f8ae603cc18784eb24ad4e2623c85830add4bf66ca8079253a360411992fc9a3f121c68f92c905664bdc3218d890b9a0fdc6c94d1f838a121c3bc93311a3e4dc498d9384a6e34d646e58d8908c24a1c6e65359879a11a42318d8b250e375a998c293053a35b268fc1c50ef206ac03780550156) (ReplayFast.packedGroup 6 0x17946df85bd192a18b464b866707ee36f22c1c001006a071434786830b76117c33287790b064cdc8ad9235064e4d3c8ea925b061e18cc5c2458388be07142b783cd08e248a46f4911f0b061052332c665238a37cc238846d266a4d6a332c45f03da0aa431f915b0cca37942358dd68b7706ac000803500de071402a85bb0e7e1de499080ab0e1e1fe43c187211bc635e49bc85bb00021cfc0d5806f00aa071401a8779264202ac38787f90f061c846f18d790ae613ac2ae849b22424e8a6f1c1c50ade37a49c98dd28e7f00d434586830176031c23c8483090e11fc6b892691aee375c2f285bd192a2f1c307836d0c5a4e3c6048c97059e09922ddc0010e7e378c91781ab00de0154000873f1bc64c8405580350b760f348ad9311260e0d246898bc8a60f018c0e286e31bca36440759306a62306ac037805501561c34404878d0e8e1cac01a8de925fa470c075834903d64cfc21088f102ee096421a8087030a09ac0528d0c8b774c8401a81c50d161a0c2f2935b0b7616f44be8c95178e0d24371862d1b224ea464b45bb8e1a20243a3872b035600d40378df319924bf41a481eb179205dc0bd8259178e1b8407b80f506ce18842dd910c9bc70aa431f8665262235da39fc0011bc64c8439f935b08ee487e6f286e31bd11cfe3458683079a179491781ab00de0154055870f0ff21cfc06380bb006a4e9c2de8bc706920dcc3718d91243e08729d3c1ab00de0154055870d10121d1c39580351be633246f492fd08ea4e341a4937783d62f240bb817b04b24da630486110dc203dc07a93409bc7031c0d5800100de0154240847b090a375c6f28d771b9a0a74055870f0ff21e0c003921d1a620fd40ac8de2800f16cc2dc863b0cc6379a000c001000e117c231846708c24ddc8e140078002001c03781c500aa4da42b9937709d64c841f893a6a6d3120c9abc3f11b6517be404878c8003001c01a81c50002117c231846708c21de48e140018356001c01a806f038a0154000857309d61de499080ab0e1a1c3c40487f90e561d1c3c6872107e217bc6e9937900c6456c91a849b26d24e3c073930780f20a8c06445ef838a15cc27583f11ae6126c69684ff0bdd340603d842e8ef307b4154806322b636643bc82c5869223c2000c0070906121c990800107e235ca000c06f03560154055870d10121e343a3870b100e1c0c23f8483018e02ec01a83f11bda372c16284250842183c0008d00800f001c11d8d6e88cb119423086f8800f001c9ab9306a7530a8c6b45357855218fc331823b081235f26b4c07904ca002616880c8800f0fc401a806f00aa02ec063845f1ad236ec65f8db3035a456c2428db5264236fc055870b0e1a201c40487030e561d1c3c6932d0002001c00483a1074605ec0ba835b275236141a5860f04b6109436e9356a7534b5c1328cfd04d610ec046532d884e10846c2843b25ae33f26b4c3f100aa00d46b49307847648ba6e2c70d10121d1c39581ab00de470c97e933f1b8948be6bd86e31b01371638688090f1a1cac0d5845f016a02ec01a806f23864bf42108349086a10dc21d81771b9234340c2804b014135a60d5845f018e02ec0378481090a372c6b9829d01561c2c386880710121c0c39587470f1a0b142108001267e34066c492d704ca3404135808c858b0a7405a80bb00de10d421b843b1b82340496b804b1b124c1c051429599fa4b5c6c24035858a00d414a80d301aa4e748f38dc4852b0b149178295265a35a415886ef0c86173493c4295852a0b1420c932d852a0b1401a93469ad30b1401a939d052b4cb491780351ad21b2c6df846727561bbc6cb829527514eae6b482a523ce00d4917932d1ad21b2c6df846726924ea26b4d32d058a0714917857309d600d46b48dbf08ce4eac8f3932f268a48d49d693af035208e469253af88ce01bc02a80ab0e1e1fe4390823926f14eb603781671ada47c469480f3061a495a9d5d32127534cb416281c5245e15cc275803500de01549d3cdb3246a34ac07981a9274b02ac8fe813a9ad300d4917937709164cb46b4939b856a18fc32193978ce24ca62f385cb272a4ca26b4c0351ad14dde154863f0cc6479c2048dbca65b0b149178035272e0fc49cd932d0dde4e72996c3cd058a07142b78573006a1a0c34682b30c7e190c2e686710b0614349bb932d1b2d4e6e1f89397245e00d4162806f00aa4e6c6df84711af24cbc3c187f90e1e02ac0b891210d060f3434585e51aee19b42de8bd4a7370fc49cb83cd245e00d41628dc527360ad49ced1211b6d4e6e34586830c7e190c2f0866126c54e6618c8388a72f00d416283f1268f44849a34d79838a15bc6bc8399073e32d49bfc07b086547068e080c89af311c40e2857309d615bc02a83d307ea16f46bc522f806a0b142418487245e36cc9bf8d9b0dde4e5611c8d72a6ff00d41628483272e48be01a82c5090e11e41f88db7245e36843779363847235da917c035058a11e41f8934697ab48bc5ea532f852a0a7c6b652f7861e183c59f526988f2120c6e64def80c20a940644dc5a24236820f7cd0725ae36320f6c68b0d064e6a01ac067006905b639587470f1a07b201ac2c5038a07bc209915b08fe15bc01a816d1b8a2ea499b8dcf8916119c8e18dc38566370a6e2c07b058a11fc219915b038a00746b98dc51bde4cba6e2d15b0826)) (q (ReplayFast.packedGroup 6 0xe84964875d00de015401a83f109160004336826f197e06ac055870d10121d1c395816719690e864be826f0916000407a866d07e200d40e287f3074206ac0d48cb90b050e861378bc701ea4c84037805501561c3c3fc872104de0fc41d086e304724de46bd43a181ea0e84137497d84de122c00080f50cda0fc401a897d25921d7465f81ab175132fe6df8db31b0a19448ad8cbe975301bc02a80ab0e1a20243a3872b2592122c00080f50cda0fc401a81671752120c39f86e3196b365496c8cb4975337546c4865106922f2a4bec26f178e00d41f880f50916000433687f3090608e491747f38d161a0c6ea85e512f909be245800101ea19b41f8803500de01546cb8d9b1b5e2ea40d582a100f24a740558d6d0e1e1fe4390826f0a0b4ce409fc1c50ae61414275813e84df000403c929d1ada0944063838281eb0fc4245800101ea092407bcd9b090a44ec9cd40f587e2122c000803500de015467887f32592370c9958487090212142c18cc31b9637446d98d8901560d243868bc91012182430886e10e561d1c0bd800501ee03d413782588fe7122c1f88cf1038a37143f981ab0352160c6d98cb9a42234aa3f9c3f1091633c43f98bc7847235ba3f9c48b07e233c43148001006a01bc02a829301561c34404872b0e8e332433885e71b8e0d245e4817b07fa001407b80f504b209b49948bc70b261aa42df87cf101e1fcc3408cb90b4e33026e3c00109160fc46788dc52702071498d9344999301bc02a848b07e233c414980ab0e1a20243a3872b19920fc42458cf11b8a18fc15793809b8b12149ca4cf18c52000401a806f038a01546cb8d9b197a06ac8ad84852636367489d8d83259635b49988bc9274202ac3088639178e1c3433886a91012179c2df872b0f9e05ec40780f701ea4c22664c349196925f6328897c998b365c99c8dae997f36d43078c98996b00d4037817b1796001415f825897534b2c6d78bc90c5a2f2a54ecda709e634a24becc990c62325a3bccd970dc636ba213d321265e47821d0c2391b010d2e11d8d6c800300d40e282b90002018496482a50696117c1d0877926964bb48e2897d1b7e11b421380eb019218cc4c2497da38a00d40e2873f06924cdc4788d988ef30e8422f82a5079a11a42378427245a199491444279bca375c5d4856e8743117c231846708c211948e1856f22762ea46e5434b86960e840d591e7268e160a1d0d1e707420d2c00082a52592018415c803500de071402a842725da4d24055870f0ff21c843bc8cbf199225f23bccdb71b7e03ac9168779019125f66ca86e31b09109e934842712fa2a74371873e953b36dc23b8db292fb109c6f484771ba9109e23d84851b990e868f3834b00020a94964803500de071402a83a1153a1d74055870d0e1e20243fc878d0f0633144be8c750ade2ea46788cb5073e109c9b6497d80020a941a583a1153a018401a81c512fa33261a488f10dc603240758de8953b18fc332866325290e861a58001259201bc02a83a10d961d74055870d10121e341a586cb00024b2401a806f153a31d423c847f1ae2109c6eb46cb890e11ec6f243a18696000415292c9006a01bc0e2805507421d74055870d10121e343658cc59b0a36dc6df922d084e36d2365c06f00aa02ac38688090e8e1cac1a5803512fa0d245e483eb02f605dc37186e11b92001407b80f5199237a488f8259271a0d9c3108611221916ee305860522190e86037848108f6375c6db8cc50b7636321a5c1c507420d2c0d581a923ce160c69585730a0a4d5a1a5d1e7074200041528061006a01bc0e2805507e24d24055870f0ff21c841a586cb197e36fc6dd8db322b636643bcc7791b6932fe15292c900c200d40e2873f0ae615bc6e98ba90f3a0d245e488f10c1e36646e5479d89d601546c485050f3a349a39fcdd11b2237cc8ad83492626376a1a5c06f00aa0e8400082a507e24d24055870d10121e3496480351b8a1cfc65f8d851b7e36cc8ad834b1b6937161d08001054a4b240308035038a44ec6d98d89069223c46b04c75806a01bc6f98d911b8e109c6ed473f8742000415292c900c200d40b381c501ce032447886e325b11b7621d89368743479c1d04427873e109a21ccc8f0ac631d21d1cbc50ac62efa1d0c3f1074206ac2c184831b650e861f8800125921cfc3ae803500de0154055870d10121e346e28cbf1b0a36cc6df915b090636d46dd834b8c1e4cb45e4842507420e8c1a583430dba10e48864dc580024b2439f875d00de015405583f1091600d46e286e31bc60d245e4860f0c5a18c45e58bc70cd217446e8847f1b95378e6c884831b112a769648cf11b2125f637192fc8e7f0004964803500de01542438481090a160c1f88db3198636246e88dcb0b770d2414c8bc90156182430886e10e1a2024395874702ee05ec00280f701ea4d0412c4583835606b46dd4001a3ce00d40e280010b0636dc07585bb08be1994940873f264516ee00085830b764e746dd45bb8002160c6db80eb197e35bc01a806f038a01540d685bb0cca4c846df80ab0e1a20243a3878d0e7e36cc031915b1b6a1de406482a31b0a07ac987477980f24c344c2473f9b7e35bc3458683079a16f42f2897d130232545e380c90c5a0a8c64b8d850592094c54e466585524a8a2ddc0010b0636dc6b780350d161a0c23b847b1b66) (q (ReplayFast.packedGroup 6 0x3b44be8cc10826456c9358d2d00e202ac936870f060e1bc2660d2c90002122c8ec84890ba24d84660860f0df31b8c37c4cc1881237d265fc00107e2109c09f8007264232fa213c0c7018202ec00091d9038a37b46cc847f084e183c6e54cbf81aa117c06380bb038a015401981bd030600940768269196a104c8ad926b1ae634b4038830f23f532d622f800123b2015465a807101561c3c3fc87211972183c6ba879d1a5d32e602a8d370f3a360265ac45f018e02ec02a86f71ad6349c039830f015647f4932403381aa117c06380bb0002476402a8d471aaa456c8ef8d49258a4b5c13280731a7233bc13580ab006610ec919808c992b060c0128c75864249b25e3c1af1a6e34bc5d4c60f1a4d1e7618781388d9747ac68646339b2a16f46b5423f88fe08fa224c00106eb355411fc6e31aa1001e00081c5055210943198425055200040e283750f3a0dd400384250002119422482a906ea18fc331800700020714347868303da018c8b68779064e06f411f44658db201dc03a807b19de116436e8d48889307142324375800e10940f78001038a1a0c34680bb08be12042438485027e11241f88d4b0d96375c0de818300e634c428880ed09e62efc1ba8ba888930004243813f090a117c06080bb084a07bc15481c500aa109c6a38071053206f40c180ab1a5a03b438787f90e4204e4224830f1ae52ea61b9925692fb1a3c341832104591fce14e8d6a800f10941548001038a001c319cd431b6e01dc0c180191ac212149ab4007884a07bc1548001038a001c319879d9a96199603b818300323582319c42503de001c00081c507e218cc89d8d4700ee1192319c2a9084a07bc003863f0cc600043198077047f34ec11f8d528c6710940f7800703da018c15481c51ac107be00081c5019a035468391eb1a95001e0008487027e121422f80c1017607bc14c8071084a071402a80ab0e1e1fe4390800708920fc46a586cb037a060c69880ed0a0b13cc09d44498002071402a8d47037a060c696802501da04e4183926c800f07bc03882990002121c09f845f00aa02ac38688090dda121424080bb084a11241f88d77000e375a224c071000247640e280551a8e35cc6e5818303d6107c07680fb001600c468d41ef884a0aa400081c503de4b246c68d3f00ee1124232c0e71bdd11260008d3f00ee12141f88426884b11ec3324417800207146a18d8500ee105a0f7c2a9038a07bc0f6863f00c635a46c341ef83de0aa400080bb0902121c2428425084e1bdc09f829d000d07be06680d503dd001e039845f0552000402a80ab0e1e1fe43c183f11a961b2c00381bd243a34c2213c001038a351c20b8d88884b00040e28d3b1ad6105e90d8182827f06bc0d98d35037a354207acd8b258a358a033c2b508f6470201acd6f1b7e1a2c34185e51b6616f464a400180ce000409f803501ea000c37784250472496a07ac035027e00040e28065056a03d49049373224247d41d0cd9d08d6369a07ac00101ea04fc22f8da11b864d8a01ac13f006a0e8420b91c5084e11241a48bc90c661192224c13f082e471407a92811b7e36ec8ad8471266d105e1d0813f08be0714224850500c244ec1599373082e36cc2348db4882f117c31f81c526e600d41a49325179223c420b80c9094a2ec2282c505178e00d4000878da5520e5c3bc4449874204fc22f80f5000200d40e2868f0d0636dc6e183491aee11246e6915b1bae11ac9d1923d061e0c9c59c4449800204fc22f8dc301ea11a42378dd708923792282c13f08be03d400081c51b42141415992ed26e611a46ce4505800203d46d0813f0a0a455c23591211b4d1de68e893028a0b04fc07a800108d211bc6ce84491b4d0e8609f83a1238a109c232847108da448437c4465a24237ca213c13f238a03d46f48de508e211b499b915b1bad10968f28dae874304fc00081c507423614212926b082611ac68f8d90884b11bc9ac92f91b210e8622f935526364dc21c1c24d1af904fe124813e869706ac9ce8582827f000409f83830dde0d2a1c1c13f01ea00046d09209049e36aa09fc0f50002368401a806f00aa365c0d5813f1b5e0a84055870d0e1e20243fc872b0e8e1e3439083831b36455c1d092c926ca360a1d0c4771b2e36bc0d585051ad90e0e0008d97035601bc02a813f1b5e0a84055870f0ff21e0c38688090f1a03d46d081c507064b243bc83f518ea4e246d143839b5e368466284791af104fe00080f51b4211ec09f82b325da18fc330933c827f03d40008da108f6365c0d58cbd006a01bc0e28055266235b4055870d0e1e20243fc872b0e8e1c841c18d9b22ae4c6c09f8d8325964ddc6d343838002365c0d580f51b4200d403783cd250e4b2c0bd83f501e203cc6d18d1702aa34a207ac001006a07143478683091603d422f846308ce118423291c31b9e4e6c1d0915b246a36d46ba83831a3d0e86231846108be372c03d8433074e0ff46e04383864e34bc137c349061e2ce207ac24907e2000407a826f0dde47849a28427091619b40378167038a01546b68383015606b48f892351b4d0e0e38688090f1a0e846c182ad07050e868ad8d9d006a01bc307842509223262137c48b000203d433683f1006a01bc0e2805504de25f41d092c90eba32fc0d580ab0e1e1fe439087f30ca21b8c5e5873f06921e742b947f381ea) (ReplayFast.packedGroup 6 0x6f411fc23f263e4dfa11fc001047e35520cdc06109020acc9b78dc28067001c018915b082600cc9ca91568067001c018803300f6071409e8183004e10cc1f8847508fe487a019c001038a12049bf802723524c62018c00123b200c401992c90de206f45e3803100664b243788077038a060c0768027004a001c36581bd25ea0e0c02a819b1b9634bc6c58071049a02ac22f8dcf238a375c8908dda849b018402a870f0ff21c8409d813909d60c1c126419b806200cc96486f100ee07140c180ed004e009400386cb037a00048ec841925ea0e0c02a8073033610bc055419b80024764964853f00c2015438787f90e42066c3078d8924ca0c1c09d84eb049b089406383da83371c3c3fc872100c201546ea813b049a13ac6fa85d107bd00ce1c180070002071409e81bd23b600cc0d7813f1a5a120c0eb856e8067001c1c1803326d6455a019c0312642001c1c1813d00ee06f436581c50306009407680330742066c217c46b08da1e3a0cdd27f04d601cc03b81c5030603b48ed81850d9606f402a80ab0e161c3c40387f90e061c84217823903360224679828124e110be02a8d290f3a35b21d0c077038a060c0768027003206f46618cb8870700c4003800123b20e0c96486f1037a1b2c5e386f125ea10bc0e281bd079a1a0c34683a1089110be3788077038a060c07681bd079a48a400091d900aa10bc03980ab0e1e1fe4390853f0cca183c9ba813a8ccb01542828d908a7f2ea469b442f80aa362c6978ddb00e213cc9d244199b3a360c3078dae87070f340038001027a06f41c1813f0e820e861f88cbe8707001c0189321027a01dc0e2818301da009434181bd0d960f343468033089200c49908007027a01dc0de86cb038a060c01280ed00660f349148055074202ac38787f90e4219940188007264204f40de8077038a060c07686cb079a48a411c838287431a3434183cd0a221a2c2f280731bbe34bc6ed924709e625b21c1cd9d25ca34a454e807324ad00ce0638269196900c60038001038a00cc018838300c2370c159913b1a8e01dc9c84383806200cc0038001038a04f40de8383035e06cc09f87410ae613f48908d33080e4e8a1c1c007006600c409e8077037a07143658183003210bc15780ed266201541c1857309d60e846b58d251aea01c409d87230fc61c4420c80aa874300cc0e28007006204f403b81830032009c1d0823907ba366a1d0c03104720e8220cc00708c210621d0c007273d0e0e0038033006204f403b81c50306006401383a11ada35cc1ee85cb07050e860038033006204f403b81bd038a1b2c0c1801901da009c9988239000e36746cd92e51a520e840399257274213ac1f1442f838a190c31f80c901d24e5a0f7c53f221900c60198007038a07bc03b8183003200c46e182b3272100c601983cd03de06f43a080070d9610bc157803124991d0600081c50d061a3409f84498ae611242b746cb838a47ac9c34031873e11a4039933100ee07140c180ed037a0154055870d0e1e20243fc86ed0e424e1401886659a4a495409d403180ee07140c180fb01da01540f5800b006208e468b442f879a1a2c34186430c7e17ec2f041ef8066001c0008d4103de0acc32185cd049a354a0f7c007027b000498c4033800e00040e2805501760304063845f08f6121c24281ef027e00cc0de8183004a03b41348427027a366c6e58d2d00e602ac38787f90e4208e409c8d7306eb0c1c112413d800e031c05d81c50066060c01281bd08f6030409e897d0b9a0dd2213d2fb2656360a1bac3f11bce09346d0413d800e11ec1f8937a8067000423d848524f5001e00091d9038a001c0198d431b7e01dc0c18027027a183c6da915b086636cc23a83f11b6d04f6019841705463612019c007038a1b64019813d25920a943328cc10de2122c03d842f08664e0c6f7413d806600040e28375027a01ec8ad84331a8e009c0c1413d86ea001c9908033000247640e28055084e01dc0de81830cca006401380ed05461b2c2b984eb197233143078d751b9634bc0f5830f0e8204f2662c1bd1b16349c0d78cc29973015469b8d951b0237540d7830f03d632e43a0c7230fc61d0410e85b307b91b2e1518001027e1b2c37c8cc380ee07140c180ed037a00048ec805500e611b43078d6b1a4e0c3c09c87230fc61c4405580cd18eb47ac67a46cb800204fc03b81c5030603b40de80551b2a37cc65c8071238a1c8c3f187110d9602aa1bac033000207141ba807b0866009c1d391a907d635121bac033038a0dd42b9856f079a001c341868d084e06f4224c5850a190dd6003803300020714224807b0866009c8d483748893001c1e69321006600048ec81c52452112433282a326c201c46898077038a060c07681bd000204fc69b93751b020c3c92b86cb819a1b2a378c00126a500ce01986f1018e030400392c9198206f405d81c503060094347868318e9330600091d9038a352c6aa922d23bd1bc601986f1197f031c05d800123b2071423c8d7108fe352c6eb81830c1e00941348d8c8de3001c01980c7038a1bc4916921e8de3000409f80072642031c05d91d9038a109c0de8183004a03b41348cb5019a4d84365860f23d6340a213c00123b2355469d931723bd00ce22f80c7018202ec0038001038a015406a83f1084e04fc65f92c925ea00cc0de8183004a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7c6988ced08762ec41b98b5a81a7000403f8ce0811b009400d868f0d061a3418f814f02b6141a03fc00119aa338c6698ccb053a00e421d80d1006b4b4c04640318d161a0c018806702f606ac0d485831b6a35bc6c28dbf1a5648d430785e51b6600d42de817117a5019e03f8d43035e04fc0338d2080ff06ac0d485831a56019e91a8066806347fc000868f0d06034c19380f702f604f40cd803119b636d46b78dbf1a56038c307830d0002336c0318b3f170a05bc4f8922b00d100c63478683064e00c41a4807f1aea34bc6ef805903d603cc1878b3f0dc618c46ed821d090615cc3a184eb02831f04392814080ff1a3c341832700620f341a481d901c601fc11fc30904dd05de0f7873f0dc605da0f7c54126be0c3c6bd407f869222a44578b39167e10742a0853f0c1e107c0798d811be637b40f5857309d6126c0a087230e421f8c3fc86f30e961cb4005825902e600b403f826b030a027c686419b827a03dc347868301a60c9c34585e5033636d46b78db31b7e34ac2de860f249d066e34180f70d16179409e817b0d1e034c1938349033635d46978ddf248e0c3c59e419b827a03dc0bd868f0d06034c193819b047e11e40f7423f8d061a3422441ef8692076411f81ef167108fe341868b0bca08fc137c30b1a4908fe1878d2d1a6e14fc97741ef816a030436c8b3f08362ccc8ee845883b3000466a8ccf25ee33aa0cdc1c500ba066a09ec0f702f61a3c34180d3064e00c46c28d8b1ad6349c6ca830f08da04f49a684830ae613ac24d91210002335c071805d1b1a03448ee8cf4827b365465d868b0d0636242f28633167a2e0c5c983470682150c36f85ba81ef1a3c34180d3064e000436c82a9084a03dc3638d431a92334469d8d3f1a42352c02e80e3061e076424280c900ea04f423241d99a76348418786c70c22182465b86830d1a019c6a385111aa213cc59b8b750dc20cfc1a281ee81ef1094154868f0d06034c19386d901ee076403183cd090a190c2e5823f1b3215cc03a84fd08b209bc9ce8dbd080a36e2137c349115e23c447e88e508364e2a11fc42505521a3c34183270db2071407180c900ea116411f8db51abe36dc36e8cfc847f0d2445788f111fa23949af841b061e35d20ecc68f0d060c9c34680670a2207140ec8db51ade36cc6dd8d2b09e615041868b7483b31a3434180670a220d240ec935f047e35d46e58ddb061e13cc59b41d98ef2078c0ec423f8d1a1a0c288935f0a8235ec6e8830f166e13bc0b18dea83b32ce41d18d7b061e34d20e2c68f0d060c9c0008cd5199e336c6b2826e81ef1094154868f0d060c9c00086d919ae36146c58d6b1a4e0174071830f01ee1214064807511a6231409ec459083622da07bcd270d061a340338d890a223644279854116e9034e06980f702f604f402f819b81c646da0bdd3510d8d05de1848d80827b0004345868319aa336c6708ceb0692183c5e48d65246a17949778cde81ef034c02f80010552039c07b81ed019248d40ab8cd1000235941628cda81ef000407b815719a103de2438001027a03dc0ab8ce6827b00040ab8ce081ef1214911845f01a600c48ff80f710121c3405581570a82121c21280010db2336c671834909322f140ac858e81ef121c0ab87470e5615040008cd519b632cc0f5834904be001c0bd936902ed034e000815719ad00c60188299052e35ba018c7f31b09001e12c800503d605ec6ba85411af5000600391e7000200c400381c501a500060038031038a4b2407b823f23d6472c0008577253e492a000c031000e08fc37781c501ee01dc158806123b60e141c481d90192121c18c80011a5206c46d340f7800e00c40e282b107120c64964800124021bc48f383748067121c6e14031800e0714018807b006606f40c180270866031c9244067890e07b2000c007038a0004033823f01a7066c3774067800201ec0e280330306009c21980c702790006003800101a6479c3654001800e00c40e282b1070a4b241c1800100ee476c11f86ef23d607648e5806701ee0aec2bb40f7800e03dc1f88da08003001c0008d3f0522440a1c1c00700620714158838500c201541c1807723b6060c076823f03b2032422f83a1015601c403986f68743001c0e282b107120c1c02a870f0ff21c8409c8007038a0ac41c4831900ca480c694438380024abc11fd1e7000d034e06980070002440a018c00123b200c40038033027a0ab415a841900064e14307936a827b06f49248006806704f4018c007000207143478683054e0e2419181bd047634ea003c001038a015400380311a864a4403b81bd03061b2c012802701da00cc6da915b086636cc063845f090211d423f841704d21d746dd807103620e0c0554033800200c49488d4300ee07140c180ed0032009400386cb23b201cc0198d6f25923614213860f1b7e0acc126823f036236ec1bac4872242370a11fc055047e02aa126c45f08d244ec6d9423f80aa1c3c3fc872106ea04e2019c0071aae00c60038001038a00c48ad80332592109c0cd823f027e11fc2b9937f0e820e9c0de84ff082a351a11fd15b00f6104c00081c5047e470c6a38183004e10cc23f86f8847f01ec0e28055049a08fc0c186cb004e03b4219845f08ea11fc1c180ab00e201b463a438380aa1c3c3fc872107e234c42828de4847f000411f424d8002) (ReplayFast.packedGroup 6 0x1b646658459087623945d88d650376121c6f741ef800e00049648cd7034e362415280610d1e1a0c34681571a4e058c9788d8f0d9e143419084ef04562dfc2e6922483db050c08541d9a45202ac02d88f90c1e37520e5d25f04bd069e242913a806301e4885400780624a840038d6f0062050611b8d9681af0abc321400780de00c400081ab2662001c0a09121034e33846ba8d9d1bbe375c02c846701ae02ac38787f90e42055c697938b257d069e003803102824484336868f0d060e5c8df81a7063e0e3c0e58bab06e62d4a0e5c62d2511069e1cb91210cda1a3c3418d6d197a0c7c18481a7250a0db40e5407f86da01fa09ec349027905c60008cd719c60d243078bd88283001c99d81d9000e00c43478683028208d40b88d7b198e0c7c1c78309034d0236000808c83b300c41cb41cb8c5a2d020d3c7790a86069c94441c588324b2c96f41a78c1618140ec8b30828305c46f940f580f2302c13240d381b209ba003c031000e01e4157826504d207cc14680db003603d48ee80d281eb006c00980012415034e000926119a9001e0d5868f0d06001c06180c50c8616cc0698d751b1606dc0dd83271a5e05046ed40d3800e02c405e81b70376034c0e591dd0389034e01880f5034e0aec069400780621a3c34180071b3a362c1a4831f072e4e2c033c38f1661001e018806722420a5415d81a7067e1e3415d834901d2448499881ab0a82001c4048777071e44840d592ff02ae07ba003c06f0e561d1c0f68006867f448401880011aca1e320d3c34900624cc40d5806f0512069c13880cf14be217c5328541083a35ec05581eb0e250aee8908234852b448407a426f807e143a12cc711015508d60b88da680cf00c4347868300ce35ac6b68349046a121c2b78585063e0e5c367838f16620ccc5d6423582e235ea033c03100ce08d4243856f0b0a0a54137825905750b162309252857703840eb923084b307ac1a49331035601bc347868304d609643a3831f0d9e2024184877725fe0cec5a1426fa662360c6c68d8f01ae09ba14ac4870ae613ac2b785850aba4cc436c828908b20a541a482bb1b42341c1388a6514be106c52d42bb88c20aec67c8d0901ae126c67683ed24750aee230834901a210ec24d8a5b04e2055c6944295a662360c67a8d8d1b1e033c137c461263a0fb46c4423580b24cc40d580d301ea0d240f581711bca1184070806f1b4e035c055870d10121cac3a3825903db09ac91891c7030a3474078817281eb05c46c840d38db20a2422c80d30692069c07a8da11bca09c42a08a5e834f342c0b8c5410f1903d621d8a5b176209c42a08da681a71a3c3418cf51b2236342a0843b17620dcc18f8b5a80cf4cc40d5806f000233546718cd719b2016406b8461069207ac055870d10121cac3a3825904d609c41368ccb19a601d402491c701b6333404f80f1030a05ca018c03100ce350c0698d550dc64c02069c2b9264e08f469d40678062030c05b800101a6336c03381711b09019e06980f51b7e00c46b78db500ce0f3434786830c1e06dc19381bb1a56357c1868b8481eb034c01892d51b7a08f46b740d3806203d406981a682e305c413441a79bbe1b8c0f640d3806206ec0694177807e44c209ec60f25bd03de02c92e281a71a3c341813d064e03d403383cd0062030c05b80f704d205c406940f7a6c20d240bb8b3f1672183c9ae40f58062069c06280c30d1e1a0c96a86430b6603dc6ba8ddd036e0c9c69780f5028207b60dd8dda81eb08d407a4141861e03cc14e8059069207ac59c821d0aca05043a140f780620314061863f016e1a3c341813d064e03dc9628265059e1de40dd854125aa359c6bd82351be103de01881bb01ed072e05880bd0002477466b40f78d1e1a0c09e8327084a019c1e68031018a02f400086d90d1a03dc0cd87791aca348c0f7834900fe11541d281630a160f6a0cdc0c5018618fc21281cb059e4d9a07bc6d901ee11640cd8349061601fa0cdcd8d1ad633d4691843b061e2d6a09ec1b7006101fe59f8b3908362cca033c06f0062031491181ed2452019c6da8d6f1b7e36cc945839f0b7a06dc69580f300fe183c6c28295258a357401c800b0dda20243c0921d268501fe0db8d2b0d1e1a0c1938d6f018a07b46df8db30b7a1a2c2f2924e80cf00c40dd8031018a07b405880bd236e034a018c001006201e415182690026006c033912f19a1019e0188079054609a400d80130002019c8978cda80cf01bc033803100f20a8c134801b04ca09ac96b92c5035604f40cd807f02e3038c0b8407f800201fc670419b81d611dc064407f800233ac2368cd500b201fa09ec03100f20a8c134801b258a4b5c132826b00ce01bc0d5819b01c604f20ecc34706821b7c886419ba452488c0008ce100fe034c07584790191034e0008ceb011b1b8c6734067806201e4151826925ae000436c868f0d061a34212845901a6121c24280671aa2351c6a18d4919a234ec6a58cef011a10ec1938d210a220c3c2798b5880cf00c40698485090e1b6496b842508b201e4151826904a20004341868d00ce336c6da8db7052a36ec6d9808d08761504695851109e630a2069c079054609a400d8d690c7d019e0378067084a00c403c82a304ca09ac96b92c504a2488c9b880d303da02d403c82a304d205c600d813d802601a207bc6d908b2)) (q (ReplayFast.packedGroup 6 0x1cc210408b80da022a047c06d011d0bee34e82fa89a71a6c26944d18d361342267c69b099d097e038825e899b1a6c266425d80e20972390c8010fe91c7640087d08e3720043d7471390021e22388c8010ec513fe40784fe8e1f203c3cb470d901e1d4a385c80f0e691c163fc871a8df7201c99946f98efe1df237bc77f0ee91bce3bf87608de31dfc3ad46ed8efe1cea370c7cb0f911b7e3e587bc8dbb1f2c3d946d78f961e9a365c7cb0e711a063f687dc8ccb1fb43e946338fda1e6a308c7ed0f15124e40d84928b77206c3eb458390361f322a1c7c10ed1119640484648a7f205c36b4505902a1b5a27fc80d0dad13b640986d689331fdc34044938fe21a02005c6f300151196376800a88c30d240d5829906f11126079805723d910ce030926c88631adc8cf426380f2098a217c0510a1d10b6031911c884f03a489a40a780ea029a051c075014508960308224883301ec216441780f610c2116c061045908a60308228844f0184113422b80c208aa134c07904d1099603c826484cf01e413343dd80c60f720a7c05f029d028603a80a0813f01d404f40a580ea02920bec07702f9060603b818087bf018c1ef43e180c60f821edc06307b51056209807e87c701e495543a3800249721d0c6b522e50e0e1d6914a86ef000467543758002339a1a3c00119c90d160008ce2867f000467042c58002337a15dc00119b90a560008cd8849b000466b423f8002335211ac00119a507be0008cce83b3000466641c58002332a0d3c00119a1066e0008cda832b000467441839c32061c703414180e206ac1a4814102e505fe135821682f706ac02c830f257d05c62c3913e82db018c1f14167837615ca0a0c25f1a221cba09fc2491cc504f611b823b1d0904e60768b3906da2d2a076c30906163d8a055c563152501fe8f3800680d31dec3c94033900e1ca2003c0010d1e1a0c0038167037a01a41cb832102fe00cc6708db51b3a34bc979805d071e2cc405592c91b16094c03f8a89051102ae03480331b3a08dc6ba4033800e059c3478683037a0c840bf806900ee000403981b523d6476c0c18185032a009400c80332522336c6cb8cfd1a32015c07080cf006e02ac9648d850c1e09c46df80890566069c1268707019208b46d987f9090e16cc3c1921d1b7502ae0198d6f006601a40a0407f94920db45234033800e06f40348397036a47ac8ed819502ce1a3c341832102fe1de420e841b00664b24213807f02da01dc0c1801102e20c2c09e407fa5920a240398d291a1e33b4693838f006e033c138807f14b20ddc01a4033800e059c3478683037a0c840bf8069072e1de420e816d00ee06d40c180ed23b647ac03986d90d1a00cc11f9331027a11648908163027e1b3c28581d7033604e439187e30e2202ac0e280cf02f634220e2cda71b4613b487a8b7e83371a0c3678d291a6605ee1c790f521e505c636c912308b105b603981b523b606540c291eb037a000466c8ccf24c6332c666829300ae06bc01b816d01121c14404870d058a02ac671846b2242339a0b6c00104d609c493f8cd680ff4b2402d89251a5a069c29f406980d2018400381bd00ee1a3c34181b5192901a60038077036a060c01292ab000e06d48ed80e702ce06f43478683064e05fc0348db51ade361430781d51b7e0aa416d8663047a36f2034c077036a060c008801923b6039c8f5816702fe06f4034807e827b04f43bc407f83aa1de400086d919aa33846678cd7061e106c307807f19d6109422c413d883601fe03f8b4480cf010c898403380ae01646924007800e4b24019817b0566019c6a0800119a20184347868302ae0c8411281f1048234e2033c033000e4b240bd800119a20a546a982bb048e34e2019c033000e019c6cb813d0002336c070806123dd04f61208d5c80cf00040ec8cda8067066c1a4816d000e4b243478683006605c40ab832103de071411a813d00ce34ba11acd37071e0c2c59841ef85660184347868306421de411585cd24f24d7c0f78d9d00cf4bcc03341ef8a8249dc6d3417182da0e5a019c19b069205b400392c9000233640b8839700660e3c5d140338002359489c803282e3000466c8ce119d60234890866d02e1066e00080072592335c0b68d830d1e1a0c1cb838f02ae349c190816302ba4bc4367830116aa0ce455b416d800e066c964875d035607bc0b681d980c21a3c341833f002608d4936416d86920a940d592c923fe01840008ce119d611b4046860f037644845e488fd02da36644048cdf0e1a1ddc1cf81d90002338c675860f08da039c152834505aa09ac12e874d0f821e442498422868b0184347838b06f20c1c19586fb05fe2b5a0f7c00725920004347868319ae0aec6ac81571a4e057402b80f325e24afc17f83211a2a1c7401e82f9100e2ad455f871702de04520cdc007259200043478683052a066c6ee8ce11b160d240ab8d2f02c6376436792f306421b145a1419b800e07bc0cd8345007e0cfa1a2c29501ce0a9496480610d1e1a0c15d828b05b20cfc009800f24da089c190927d068306dc064433f81ce481a15dc0610d1e1a0c37d823582ae0c820cdc349046a0a541a482a50d16066c95285aa833701d414a800119d2039c341819b0d9a37bc2438d65179a091c19c8cd315a248e4092929a852b0a942e68d5a846b00042128ce301ce) (q (ReplayFast.packedGroup 6 0x6cc7a781b11f5506ce0d781ab03663d52192c0e90f19097e0d681ab1ef1097612e9085080241f212ec3eb07ea420210ecf1d0b7a3c5a01fc03f0141079e0768f7483070c2c907417f820e05f20bdc0e302ef011428741418d2e453409fc59b005504e61868f84822b155c36d40f78ab2028a044c3b1075e1a5a017c1a10db5001609f8005005e022407b8e77019a3bec6c5823302fe3f2207bc089000a0de409f40cb87560f2a044c21d011102a623b83dc8113001409f8141027e479c0448005005e02a40ae815104bd022600281eb027e00bc06580a9022a05ec0448157027203dc06890a50462484c7ee408983d600fc0bb80890e92096c135926f0146068c118825d1fb905ee74983251c3103de0f580f703cd04e678780f71db904560c28183027204540ab8e06822b48e40ab8114827307ac12f817b03d648e4937826b04b61d24906813882f73c3c0bd8edc84bf07ac7498e2902f70d240bd929704bd118615382d4805f0874017442f8d0a1b321e8c48507b90e6617482fe805f04fc0178e77000a0de611880671f910d06075930484df017c0e180c8805f00bc10ec23b0009079e76e87471e5500be09f91e7005d050671d823100ce3e2201ec00f0a1d00be09f80e7000a04fc0178fa71c7605040f3821d007e0c240cf8f2d0346061414b81eb035e03bc907871f0e3248dc01e825b1f1209ac051825d885e484c22a41418282079e77281e7043b055c7a841e7861e06bc0f3815d1e59079e14b81eb00e2016401b80ef241e1c7c392915108ca474c12c8399043a117c1e885b307ba3eb20a0d23904623e22017c005005e07ac0c181411d261d1c07b81e683d30aa416a4141852e1d4c0a092151fb9072e154866305b105060f5874701ee05020c1c07d052e07ac0c381cb1d26060c1a4825f0e9248340bd81511c51072e0e5815d1e81072e14b81eb0692097c3a4920d02f605060ab815d1e5500be017800503d6072c749814101ee03c40f3ce2902a238620e5c02f000a07ac1378f0f028203dc0788edd02a63b52044d20d02ae02220bbc1eb028203dc07881571e5500be0178185000a0a5c0f5807100b205dc7498e07069206ac03a825f0e9248dc90692cf02f6117c714805f068105de002829703d604fc0bb8f0f0692097c3a4920d02f6055c76e4177852e07ac91c926f04d6096c3a4920d02ae04e6044817b04623d6a044c77b1ee900be0c28005027e0aa4061829703d601c402c817703ca00bc2c380891d263afc75d8349035611cc0e54089827e0aa406181e50b0e055c18e826f1e1e3c7478d8edd027211cc2b2849a805f04fc154807103ce02241378e93005e3afa0f3d0a51d6e0d240ab831d01da2cfa0bbc29703d60e2c16381771e1e0d240d5830906f2097a0bbd23924de04561188e4c811301c47878f1d005f0d240d584670395001609f81770e8a3bc40028f8f1cc6079c06681b9072a039c153802f05aa09ac0448707241a0dfc18384491ec604540ac903c83cf0a9c0c38f3301ce0e540af903d022b093c20382db03d24102045c2d5018e12aa002c1771cc63ff480c82990e8a3bc4066825d0ea63efc0178f8f000a1c0c045808904d6045479981e7207610d40d5805500de35d409f80e7091a031c22f82d504b24ba4230448d81ce1e3a0f3c3fd0e9a409a08ac0050e2e03c43a38115022e079c17a83bb042e0144813425d9f1e40640d58ffd06920a640bb8e630e8a3bc4066805500de35d409f8185030e3ccc07382451f7e1e2c3bb82d504d6097491b92dd259e1c2422f872b086a123481d878fa25a12aa3bbcf8f1de2061c799813f01ce3ff480c8349053211843bb824f246e410412e826b010e0b642d3866708ae2ed23c5c0e72032015406182a920861e2c23081e502be40f4203903b0dc6161c81f478ba03206ac14c806f25d21e2c12c478d8b0e0792230c38b08c20544076478b8552410c23384732076448481f47898cce12c23a2cd750f0605dc731813f247209147df40338aaa1b6a002c349053200cc3a28173000a097a0bfc783247105ce1a481ab02e505de09f81771f1e3bc47fe815d1e6605fc8f390188e6306e41c241e98cce40ea0bfc187006e03c414c834903561d1c0b981e703d21cb43988fbf0e0a4b74021811502fe09720bbc177027d1e0e0d186da827f04fc805813d027e402c0708231242a3f4201ec03d05f204523c0c769069905fe17a817e8eff0c6c18a86968efb022408a87050e0d1dee1868448827f08dc09f475384e61d4a3bcc55509c504fe7c7813f1ff904ee09d800ba2a2002a3bac47709551da63b5880a89fb0e9427e83da8ec70e941e5475d804a00443ae4761890a15b23aec10323f11d6e06f844f01451d36204874c8ea700e40f48089254e096a09fc7531de209c4067813f02ba3ccc0c380f1006e02243838705241a055c7b18449065604521d5c3ab07521a5a3a9c0d3027d1d362d390408e9748fc3724747830e0c923a1c5050e831b842bc473f81d212aa39dc4b907761332192c0f102810c7618e868906490de63a592e906f100d6036803482830a640a0449b853a126a39cc05b24cd1cd62f391588e5f43dc879472b80da4c52394c0011ac91c8e203915482e701bc0b9425b80e2096a0bac06f02e902260368088884701cc21143d380b60f4a10ec059043904ee02b813a8843) (ReplayFast.packedGroup 6 0x1b7c371854886e3181430785050a7e1b7c37b83530cfe1b8c2a3429980ea01e414482b904d60d6c34c807b00ee3ecc7d0841d0836182427686fd05320544797429980f201dc7d0829900ea3ba401b81571c82015406686c5006a196c1b888d697a70d6c00f80b7029e01dc6648bd302b23eda664c07b00ee05647d74bd38d3201e403b86050c1e14fc7ce86f70a620d4c1718bd2998f0dcc4694cc597520dfc48e8c95198705bc660c373118932fe03a8289015a0b6a64ac373106124761bf8c95123932f691f86e6997701d403c82cf05111e061ac8780992b32545d44cb98c3a188c49e4cb790b2188444f4cb5996a26c43128872996b18743108874992b302c1ad8151060a31d41088cb3192a0ccc4694cb38666217264ac6990f0131d616f82e305c20c0443f4c0b86660ce443f4bd39192353446b491d866620c2487c62111a522ee2588458916f15842a3437f9752007c05b814f02b22f4c45b80b7017207541bf48b783aa01ec003917f00f201dc36d81d70ab222dc198890f1216246448e8928916f01ec03c80771176232445b88c511a6148c48ec41b20ce429c1a48fae921f243c291891c97b323744998329114d2f4e00f80b702b2053c0ea87f711ba0cbc4994bc98656229a37fc6ff099d2f1e05d80ad09612ed637e84ec8e8b1d144084bb18ff213325d4c8af016e007c0a79189170b0ccc4834b41855607e41134b3f81ce2ccc0f884330d7a0a9416a8217072a0ba4180815106412cce1528a9295a3012c0514ab5829212f4270850b0a1a120c2b647818c42094c3c04a9d83fe080434b4a9383e2089a492c0f312492a2635486e694bf06e406449f181ce26b60dd80c8934f12141f049a393463a2c11d90129347092c11b82491cd5206640c87fa9327196c4bfc6fd100525f62a084208847183c211496d8dc214124a9c079055a032249cc1072351249602b93a49243167c47cc6bd0d2d23d605a80b30c7d02561668095051119de24183e0888311f422042dd8dbe208c3dd86810c5a184c33b86e485af0b7405982d691cb094c316905e9153440437248998a761b4a42fc49522d1212e1858f64903712dc28a84ce8fe312dc3f84817896e14542b1918d099d205628a88138ac64a0c407c57b0fe71b8441147f18a2a4a0c26787a3103d1f8e34483008f67153c36d47958a9e13823bdc6b90e2d1d3610882fe8e3303ec0be443f887e25fc38c89ad0e9a14ec4c9474d8a261d32392c3550fe511061d683dc887f1dec086806f00e601b43ca899308821c944a985550aae24e4425897f091e1d243dd87bf0c661bb421f86d503211e563d9844188821b6c3ca868d09c2254a3e4c6830db51ece2a7872512a5110622087950786254a3cac97f00de01cc3f8847288830ee4036807312721dec3e487e308821e542dd84df0e3226b403980710db61a0c4d186d10c2e1eca3f1c719135a188c3fa89a68f9324e41dc807300da254c3e487e308811f2603780730f2a1ed43e4480d89da1bf432f480981be028a403c04b08960e9c1e547f58c021b4a3bdc77b12a601bc03987f50f91200634985ae8ff31b5c28247f58ef6254c3f8c719135a1fd41dc87f10f761a0403980710c2e268a3fac7b90f461c643fc89ac8e4b1c644d687f513261c942a887b912721e8c1dd87f88feb01bc03987f50f911fe68b0896d0fef1adc36747f592fe1edc3e287b90f46148438c89ad0972158426685790772125c3f8c9a70c0216a434286d08ef701bc039806d12fe1dec2aa854f1272264c24787490f7618cc3f1843e8ef71dec27147b38c02269a3bdc6870e321b3c4d647778ac215ea2a6c5650a991c7e25b87a10999185e30e86168e331dec3d987fd0f6e1ddc4c987250fe224e436d806f00e61c7c4bf83c30e311fce1b683508fe31ecc3fe87b70eee264c392870f0ef601cc03687e308820ee438f86da8fdb0844181471f80de01cc34684e70e3d1f8e30f89a28fbb084418247c988e625fa3d9c6a10f66264c29387c88faf05243e9c6bf0a211f4617487a68f9b1afc19047cb897a13923d9c6a10f661f262fc90f08f8316ac34586da8f7b13b4340861887531a442d585a900a20ea41e547b38ef6144c292851f12a625b42a7879d897a138a3cdc2e906051d462dd87508f2f0f0c2d7477b821a01bc039806d0eee264c4bf877b0daa1e740c8884b11ea1e5c3b986df08e61e6a3d7c5530db51e9e35f814906411e76399876b0ef61b54037807112fe01cc3da854b0cfe0d4c47a477b8ef61e74425835b11e91e763bd812511320d5c47a477b92fe043434c806f00e601b440585050f6a1b2c23981910ef6254a3cdc12712a5185e31686168f2f01bc038835106da077449047938d9614123c7c7a10ac61e363e285788f171afc0a4852d0a151dde29387768ef7049c42547778e9a25fa3a9c59d00551d3603780730ac215240f3c7b703cd1d262b085488e8f12e43dc87458f46133a0edc2ad070904fe2ce813e80130b2400441cd83b60734064472b82260642392c06f00e6153c38fc97f0e3311cc4a947178c021b32384d12b21e11c1e31987ba8e070b3c336449b85c20d4a24cc06f00da0d840c741e78f8a15ea076c1e701da0c3480c448d877216a2239c4b90a951196008821687631704332849886f3012c050425f9a024dfc1d39136836706cc0d4825e8367)))) (q (q (ReplayFast.packedGroup 6 0x240625b91930af223b63d587c291af453c1ee48c58ba22a4a45fc2b1273122be05a80b30c8522861d38418913703c40c3817490ff467411241b180ae06c494940ef835e03bc0c14875876a1a5a439c7730dbe151a438c6810f7521be0308227004203220c9c08706ce064a436c6a321e121ae35f869690d306e44a942dd8c3a158416e867b0cf2184c8e686e485bb158430e82dd108118ce1b384ed8c4e021c27686330885214e1768123060521062b08544906318ac2c986128e6f0274144419383261cdc26843b18096029a179c0051062210417983b0909f0e5c419c2b90cb50ec600288cd109e20ac03a8079083a234c144887f0c3a0ae434e83570c0d0bce00282f3083a0cac44d42f390560b8c00288311066210405c8021044a32ec48e80bb00ea007c03c86b10436107431e885305160bcc36685a50d2e12d4434862b0b2635fc1d848698656227a429c005197602ec05c863d105620c441988410042089414c80b700461adc0b6838910a61b241b98f5f2046405c80e862b09de25c2429c07900ee40047cb83492041210665d88d7083a0cac4504833908220ca427c62b11a521064208004907717b44d748319062001465d85f70be626a2418c00510761ad442088309077001441d8841883a302a41dc5e70d9a20ce002883191ba10745e4482b915e164419588828b23001420ec07500f2084414542938a721b3a002c005115e2e1400288af083a078c14985910d9a18042fe88f710c202ec05c80ad00f601e448082d9057e086c8058ff711fa18f4413c60f20291da61858fba8b2322bc14c80b9016e1adc8a288ed07121bc4185885c8527107400288af053202ec05c80b705261b3c35a88f7071223f4321863101010a4e0028293231223b2149c1d5000a078c41988af083a218414c815f00ea01e40b182931e463b4c792830904e23ca41ca8f26852713ac47980bb016e01d403b8293030e23c42b5855f104d0a4e76c823b1bed02067be83091ed500161498005010210742c8853b0d9e21cc14c80bb017202dc35a88710c860e2431883731efa0c348114591883a077414c80b9016e01e43b4884f04a60e241b985908ed310741728299017602e405b80770ed205bc1c48573104e20ac129856512e120ae03c80771f160c247cc476999821da43f5c25313091da620e8299017202dc03c83890b233fe41868f6c810300140ee8293010202ec05c80b700f221e442b8591010626f41c4863f199626da2c8c943010e1fac14c80b9016e01d403c8edb06160e2477b40058102001448e82930b2200cc4c7887900ea01dc3b488570aae049c0d2476992860a6405c80b700ea01dc043816f1dae0c2c1c48ee28ea31ac42c9910c8b230204002829312ba21e44db84af8d360b8c1b98780827316a42d88591040a18543a88276800b075400288bf083a0a4c14c84af086204e442044af800a22fc257882b108e21041ac86b70fee1b34289883b0d3620ac6648743092e180442944af800a22fc20e82930532462409cc0bb016e01dc4b1856b1061001645f82930532001409c918912e104e609c84af231221aa257c41d00f201dc1299189108205bc7c5830d1e9904e68c48962800b10741498299017602b403c890f0ab223142578cb5000a04e4436897b131224dc12984951ee20c347ff4139817602b4257807b0ed221bc43a8869092a106c09c903a8ed30b8c03d807904a61da47b7830d1ff91da612983590a821da2002c0bb015a12bc03d807900ee265c4c28005136224f42a084951ea60c347c848c5917e231438b4ba984360ec2487c91d0db523262488658918b1adc4b1856112d122fe378829309d6107414c80bb017202dc1c4857106e621767bc830d203d20c60b788279eaa0c347ca46f18ac615944bd441f9dbe0c34779441d81720d4e010822485cf12543a142938102237414988c505ce33121a8c96d0af50b9e0b79189119221744878359017602dc03b856b117e4af42af86df1a9e1412149c08111ba231417281dd10620a4c42e42e58a5e1fda149c16f017602dc03c8077117e15cc2b28ccf1f3d020614c8cb303aa0ccc0408830810715445d44081918a05bc487882706b21a6403d807500d601e403b853f0dda1bc437b8cd110fe334c46982531dc20d4c7cd8f4d06a209dc040808305ce0b9420e841f052606bc0bc4cd382de0d6410282ff060a0b7c086876904e60642668c90f06b20b843b48ccf84a6234a666d1010dcd332e1b988e4999318844274cc78ab21162662c1d51061330e27f87fd192b1a848784c758d260bfa5e9c54f0a521e725d4c07b00ea128c22c491d817202dc03d8389000d1dbe20d854486ff12e426743718de61ea214cc0b9016e2ea41bf829906e20e2400f80b7029e462442b88dd06b60b8c48e834f0ede1c4403b88dd026e055c71b823b0d5a0c4248ec16f131d181630086d086e30a645d4801f016e053c302853306e118165d480b7003e053c14c86048fd7094c4db477189da1bf432c476980f201dc1a98d3d0ed11b1634087708c0f1fac27646058fee0dc61b988dc85330a645d4837f123a32541ad815118ea330c199869910ba243c29f86f706a6094c6634299923a2ea414c8cbb06e60db445a429980f22ea41bf891d192a0d6c34c80bb017201ec03b863f198a33046638bd305320dc47cd86070a0a) (q (ReplayFast.packedGroup 6 0x11d420c4de586d20e5a3fcc7f909a5378e35d85da86a3158c1a84ddf8902190a6edc32f1591376615a866c9baf1ff43db90fa9bab15942a24dd38d5615949214dd1a6fe11d422e44b38af612cc8784dcf804e4dfa5d5c35717553736012802704d2031c9bf4dc7818603146e34dcb866a30726e4c1bf07091e363db878c9b730cd460f4d6f898600aa68acdb915c921c60e480c88f7b35bc68a467b8d06441a339d17708e5186633d86730cea1864438854a8cf7202c3de87b50cf5080610081f30b55371e1348dc580524dfa6e1c5e910d937062fa90f09b7f18bc2f491b29b7b0dbc5624bf3866e2fca6ddc0e9096136e61988ac09b6f1b842bf4db586ca0d745044db393c60d845764c678bfa16646334d178bfa345a6d7c49712d9369e28987f69b4717f48bc4da18d5218bc37246558caa31b2633c6b50bb519563178c668c9719543258f489b3b18b43188c689b3715842b18c4a9b3318b43188b269b2f133427a83e50af11cd626286968e471cd43914d9586662b026c8c84122ea13326c7c56518f53636262814b0fa5362e6538561193536263da87c29b0f127c6c2c4810cd9360e1998b309b03006c05f82688b7f0f3c2df461b8b2618c430d4d7f8dae201464a4d7d8c5a46ca6bdc3c71af3084c2d74d77945a044c6384d758d321a6c5824a898c5e2a226b9c051051927e61ab836513f135c62dc8d349adf0d5c1b289fc9adb27841ad8ad89a933524565835b13b135ae6b5836506ba28126b5c9db06c22b7a6b4c51b18a1359e16783969acb06d40f24d6186e6485c90286e69aab0d5c1b2835d13ed35261b0835513ad351e1998ac49a2b2b5c1ad89de9a1f1aa468a4cd5803a335255ac52d156906361ad818c822f03c408b4d0d9a1a343a16ec62d05b906be07592e6830706bc0c1454d8976153239cc29b0e711cb65e9872c99cf156467348bf838622fa418c61d10610c960dd83249a7f00048a44d3b80de01cc6a4915b1a8e01c469f92c91a764d546aa868b0d063582697c181004e476c062937f037e001a00ec0bf00be0074060937f00c24924003449b86ae126a0e0c1c10211171e2e38d2e9ac7418c83083eb1cf119ee33d854a893701bc038849a9ac316f42f2843e89fb120c27e4d5f8d4a43c26aec2a50455356e0f882289ab30c7446c4d578d2a0c8a6a8c0df014935362438d4b838e15ba6a2c04d0269350e546862518d935061b28367148934f62a784e299e71af42cc85da8e6b33cc39a4d0b81c60b6a391ccf31d8a1c8c7654cf39a1633ca06cc1130fe100fe06c803e9a73034423380349a6f16840154d358d42469c3724d33874a10b2698c5cb07a1098e0fc8262821304248d4463b88fe15ba31cc639018e18ea697c6850d161a448ce82a5044d34b6025809e9a5734ac4a6851d128934ae291851912c903de057800d01ee027a694c55509cd349e1f28ec29a4b12e42664d238f421f142bf496d92da15fa690c2170b5d333e26386968e5b017c0318ccf0a11045e01b8187022d1c16382872c9a3f16a468ec69109cd346e4bf86589a3309c473e4d178b3216a268ac62f0b7d344e34a86890a2134461f983ff1d39343e68790b7081642ea687c40108064342686c3eb07ee0fd48624d0b87ea0fc41fb90de956b1afc55a4d099d660f9c7534d0787ce3a0a67ed37d049933e620a833e99e733cc203840921a133ce864840b219933c62cc85aa99df1a44342850c8bc7180c2cc85ae8bbf178c34285de99db1a843724ce7813a1172492c1a91249335605e8019222a05f2668c06300be017471883ef1c4d1e263c48cd10d9a33546734ceb896e464a668ccd119d614cc11d8789018202f4031806107e215ac81a4ceb99a214cc67580c1017a018402e85711cd23a942d382311ca533ae3c480c1017a018c02e83e50ae23ac2674c06319d20fc41fe8f4699d3018c02e8e1707ca3852673c06300ba339486984091d6133961f883ef1d9d337e35b86cc99a3337c3c4806300ba334476483f1219d338e25b84cc99c31ae45c24cdf8f12334466f806300ba08ec1f68eb099bf018c030805d07da101c7304cdd8a42145c4b24cdb91620b0c46a4cd9845e08cc7444cd780c6017c25e850c99ab030405e86b70ae1334e463821b13212126031805f00ba3b2471784ef1d611e26424806300c2017c02e8cd10a121e247648e2f1cd23ac418684ef231e22f23c4c84919a21b4c06080af00c208ec12490470f124042668c0c1017a1fdc2b84ccf818202f42b74ccb9996434c2db90d4999716e42de90ea9093212406080bd015e018402e85330ae218042588ec312d708ec823496391521f0a424c5330a72144c66091791092258c4654849a2f2330405e80c10a6615c428980bf00c2017c6658849070e217466786b1079e25aa667c36f123d212605e80c10a6615c466585390a261b34344869f0d6a25ac1e7899112a215e43e287a103aa057c40d88490602044c44b496b817a03042b8806112ca25ac2bc87c322021b942de85b520a1332e031806100be3e0c186903499931ba4662c7411045330635c86cc996746142664c0b84222f2640082fe970b018402f82e90645265e1f58e6a930b018c03085f312e30f3c81b4963918e22f448088b8927b018c03089378b32178248ec061123a09241228fb8923b018402e8e5b0482390a487c23b1d19) (ReplayFast.packedGroup 6 0x44368868bf90a423052886c5252219492e3548b96a43f492c90f4c57829e0592626cc4d0aca315a5cfcb9f06e62d1a927c335160949361b7836d1685492e6078561182949261828ddaa48f2e245b28b7322a22e4291ec711103d268e4d1824f049608f472d523b81fa03fc34b51fb8d4247ea91ac5fd0d6a1782919c1d310e148c617888f9020a1cc4190522f82be0692916c55908b548ae2f88990a4530ccc458522581ce0b6a0d1c6db03460a2290fcbeb181e45445fc4df5866a37d290ecb2306762b9280fc48f203d486e5728ae315ba455456f4d9f9b3e2032908c05f017a0e1418e520f85520b6a6edd1271bb5407e1dd85212179376e80f8ddaa4172bb41618b2ea24f0ce4893485f8c46217a8a1c62d22d1097e8a1825f0852451a628c5250a3e31427c0c51f17d9312e292851f18953dfe35d85dc9c4b3e0471283f11efd32163548c84a40f02cc05883869b97372c5964ff38d121b3a7f4cfcd1fd2183c7f95205874a0f7a37ac4810de9480e20d8c30a4030a9c1c351ff8d7a17724c9c62d132632522dfc62b0b7d45668ac880aa3fb1aac8f086e4a3f71aac3568b7ea3f302d42b951f58a761b3a8f8c4b9097631528f7c55709c547b635d86971a6f167c69b51eb8a3e2c228f2c3bd09cd478694784f68cff19fc2a3519b8d7e466a6fbcdf7164533363d587fa8e0f0f342ed443d8e0e10f23f2cccd0fc93de629586d09bab106c6ea4f559ef23d5237ac07b0de9477e40786e8a3bb02ac1b19060a3b30ee422d496392c615ea8eac5610ac631da055c5610155474e35586ad15793ece2b08fb2a3a3164c358862b043617028e6c48110ea4dfa8e2c029098d470e20d843ca383043428984cea37f142c28684830add46de159887e908321042d451a7818a12aa8cfc4c3223146368a58578a2ef11fc6805175857e196a8b9c4c30d2d458e2bc8497189144be8428af522a22c5a160c2c10c0d443e887912ea2b31ed42a35157825e0854181478f8a421e3c8b051558ac245461dd848f0a424614692514d8ac636828a5c6e10fdd45263168658a27f0eec5d845838b061f9289dc2bd0cb544e6248880c9b870eec8b045e98bd225fc6e151358b3216b2898c3331571210602882168f1b15843c68840a07f2b041998b229b2312e420d852107763642611c3bb1e492a3661186270c3e2a32611cc230c4229f270cce19207e2902897c4b90a8d30ee009802907952a9633c8bb091f3166447c4a7f8c3e188453f48b7897222da540caa50c3e18845404aa59876189c552512b877e16ba7b7cf6f15da0d7c5224d439a8618743108a8ea24f0ccc19d8ab6a24714845c8511d82a2449a886c52717e1442e2f98b28a207440c59185211609440e293852515f943ce2928b6aa03f0cac80f48bb80ea01ec05680bb1175432e25b8bb0a14f432c2908527214d432e8798525219543ce626851f18c943ae1ed85dea1ab017c02e8164a197145c64050a78a363152852c557024e14e42718687052542162b08b16a0cf164c3158614a0c7106c7db50618ac615845834ddb9bb62bb282fc62d1a6940fe3138af48ad702d42b5503d80ee01d40d250278b3a080a80fc33516a937466e8845aa0331a943538b769ef30d747bc48a1878622827ffc41b05b93ff629c86d29ff3179c8bc4fdd857e2032542c55f0f1a43ea541ca830c3e188430e8a849a3745fc63c47418a361d02550cd1b19292a7e54f8c990c422a8254fc61d0c4a2a7a557caaf0c4218745594ab19562187c3108a8695632ac43138c469fa317f489e4fc98bfa1b427dfc6210c3a29527ddc5630a3a33146764fb7891e435a7d9c56317f53ebe23d84b08bd318bc2f486589f5b37dc196833716993e861108f9d8bc217747cdc48507b53e662b1851d1a69375625d8dd49f2b149c2fa8cc2876b0ed42d44c458bce16b2557ccb10c4a2ac2541ca83188a189c5574f91874e105a454c6a90c5e158c4544a838c4618945414f8f89ea3e2e38d87b89f13144c2724f85a17e432c1f58ec29f070d8c4e74f7d86c629d27bcc36314e53dd61b792829ee30d8c4e94f6f86ba0d8c53d4f6d8d7a168434b4df79bee30527b1c04701ba027a7afc5650ac232027a8c6910d0e3d427adcae706be28fa7aaca3d06be2b927a9c48f0af13d4611085e48e131a6438443f3880a0ffc1f990b49e9b04340c84f498b3217ec2d44f478d761a5a7a0c5370b1d3cce23a84810cdd1f6e3ed871d0b813cbe30f8f2a9e5b458c64a4f2b8c2647347934e17896e31e24ecce17137e0d7c4ec4f2986ba0d941b189c49baf375c8784f278c621aa43724f2589722ec2791c335181d3c7606d809e9e371adc34b4ddf9db2377a75fc5511d7d3c5e00984329de7158c3724edf84360f3c8044edd8b2618c42df47538b6216ac1e387529db34b343384ed7a5b619c26cbc6e10dba1b5c35584b70ac6365a76ac6bd06453b4e3008cde97631a6c5d84ebf8946163a75dc4a30cd13ace31486689d0b01240534e77896e133a43ac3b310e9390630086689c7717ec6f485df0cde33cc95d4d21805200546904e31818e02d416a8d848c27164c31886129c33188430f8a349c2f0d9c1b08a329a430ed41d38d209c2b0f2c2d74e07809202826fbc329172137d619c8c149be718c45734d239a46134a6f6c6850b5137a62cc85fb0b55361623a8d849bcf))) (q (ReplayFast.packedGroup 6 0x308c4388561095d360e19d8d82a35701448d583caa5b3438c230408b81d6022a0f4c8af03d14b5e05a82d4a5ab47242bb827104994b460f9826690831a4c0fa8840a59b3b2c901c23b20991196012846498f331e49018c88a5970e9c0154bb98a4e14945dc44af979a326c62e84af17114b1e20b859b074e16ba530c36306ae298270ac01300523852962c2cf051902460ea8090a57f0ab413450d3a1a6291267ed1c919f9492e307825a81334dfc0034091812202642ab924b0262139c953c6950601492e04c85570122492c2d786912517049c273524b8132155c048812709ce1a540248ddb242202642ab809100ea139c274868721fe07c490ec1590645467e6c2937e9a373d7c68d85631925308e553835f184543ce29390f290d7467c4354c23987e319464986271845467e94b919ea3f31ba48c3924a9e57067436d409983ae026270bc0b123f137ce64286211e5635d619a8b28990b0cd45224bd7867637ca148c69d1ae9028e3558c8481330244069807501460264289925f1792012408f805f024a059204cc0a30522024403a80991792012408f801d01ee1b6a04ccddb2422028c14880911e9201d470b85af0b621a4c342859d0bce099c8fe826f17ae026411382b10056050c19051fd8292466c3e6906f8562089a70bcddb2422028c14880911e9201d4024821725a24a242ce81f10b52179c8cd8bd79bea14f42b48bd71f6637cc8388a7b20de372a5ebcddb1bea0cec9278e17243a0da41b6831d258a2f0c5eb813723f9487619d924f1b961a6c4098bc315364a9c588521b856a190a841c48307b941be1298bac924b13cc4924f2f8a2614248534d839b060ccc5a88b45169a292490e8253091e41ba435c2e910d520261ac9216814700a414880150122166c2d782171e923cbc051473d8e7a2022797d28d0d1e4452404cd3506664872051c80901460374799473d86662d2c2b08b4c8e733a1c83f83eb21050a460488f4901a609ac04e8f2f2436154c3d7868b0b5e105c140828325220cfc003824d0cda0a541bb83810dde0a44054860f060e08fc16281eb0e721cf412d521b8122302c90d51f187d23aba70bd1f11c2d49de8f88e1718b93cbe04e80911e92166c2d7821105063cbc93b85530f5e1a343418ddb100e0edc94880070cda1bbc250832302920f8293bc59b012216bc108921b813a09ba797c59b012216bc108809d0d1e1ebc1374ad195a237cc6e58c191e5e2faa6f9cd35067237ca568c33b1b960cd45948f2f15f1201e6c28d0084df37d4137875ba4360ce490f426f867607369278dcb066a2be46c88b1a812719c4945866a812301d44038de90bf602442a9809305061b6c335801d24fa18dc0e640938eb64b1a048c8070bf602443ad92cb15a202443ad88070bf637a402580d300ea024c3918063074a047e88c9293023d024e048875b100e17ec6f4804b00ea085c01481f503e20f2c049927705aa19bc31a8ddb0d7a0c7c1378322a4ef37a40f880290b3217ec06386371c763dfc1ed4091900e17ec6f4809d01212b4640385fb257e0f0c93b875b15a149de95f83c3100e17ec6f480918122082c14192cd24ed4b4e35e92890d2d49de2fd866f0956031c23b85df19e60892926d24d24ed4afe40385990bf637a429e86bb257e0a0c06e82d50c6e0a942ee52bf900e17ec95f88070a7a1aec2cc85fb0096027404883cb074a176c966c635095619c2963c6711db24b1a965c3c315a32b4406e8670a58b2f442b18bc2a57f1d6c33852af874a235a955c3a525254a9e1708780a54b1c4c40f52a396220cd460252a1992a1ff43d0929b099a12dc94fc33b253b0ce4570529b86720cec56f4bbd97f20db45de52818646041434b50e3816602c41c24bb18c422ec2869cadb04a62cb208fc11f060133968698ce521c5201e069880700964a0406e80a3089633e488a52978d7e1cd263acc750b554a562d586930b361674181811f00554a064039281074e112c56880b526fd4a4e17582ed005549ee1e0927aa503201c940855925221d6c336528985de4a22908c061017e4842948d1a50db54a06403875b15a23cce457866c8eb7012c3ad48a1954e14845484871954e1584551480790e2169c1419281100e3ccc450528190e20a0c2d3820b012202740699281252219bc25580c7044e268a857d0e9215e1b8c8735291a50a268a945c47b09554a26178802aa50f3a0c2798e20a50b0acc11352818f5e19ac8d2d1a5000d21c604e8f9110e149ee098926ea4f30d1c36d5277975a0dcc5aa526b891e15fa934ccf90db549262b18c78989b366c6264d8180fe1b6a438c871050e034c67c878290e3012c04e8871018e0314935826890e349a4093855700ea012c0488d8110e2138c5a08091249249c60ac8869063921c687f826110e149be429830305d600aa934c27f009602749348091079600a413482ad000e1ebc936c4ab0cd948765a88631169d37ce6f98ae897af2f6c3188bd69beb37d490e5269a4da0a1c33185ab0d16166c934526d855e035c13480c5090249ae01481db000e49a608a83caa4cf148428d8afaa4cb12ec2b29192a4c7155c87f802b0242138a930d103066e443290fd21f1829497e88183352219493e9278bf8a4bb0274663525b82920c7292cc1250609495e34a831ea4ab1f5c29e525386da4962891d12316e5) (q (ReplayFast.packedGroup 6 0x1a8c19c83331126231c174917d060247f44a6810d12ca34ac25b86ff21e140e6167866a970b0ce41998b85112517262e4889320720ce491a899c970b231c4ccc6bd1709172681c8999246a267494585c906662e14463528ba07248d44ce859900c6018406b8333118d48d62cc806300c248d281cc999018202fc3204dbf85720e5a4ccc99900c2017c81c899d06720ccc44988c705d245f418e919b170a34ac1b486bd1b7e264281cc06318ce1e24031806100be2644317928b1ed640e4279918912c94a2e3c4855d00c6018402f805d19a608ec35c83231c663ad434a84f30fa62592916cd1d0b5d36d62758d2b12b214544ce4db39b6a36ca297c6b70a5d3ca604e922c93b33ca44ec527d8d7247d209cc621027149e6021918aa4eb0b3416380c88a5f14bc368526d84220a32934c7a11b85497e31184fea4bb013c1e55255829e0bb4180524981d249d2919c5371a7948c61ad84fea3ef0aa44f84ed79dae19a28f8c5250a4e3182623d1f11962188c62351f18c3a187c6244819903232528b9c28d05160b1c13451238ac2461a88bc07500f6116a885cd0d1d4647c476550f382961434841850a9f5b052c1914df3a1ce433c1fb8ec89bc74a2494b4dc982860c8a68ac3d90c6a378a568c59b078216a249ecdf317f1154e7d68d14898316c42d5859b0795028e35080a2859312e4268426f838e0e120f9c4750955035e35e85e0812343cc891408b8122022c06b821105fe0bac08f40d783e6155c06b83c3022a1a3494540d783e6155c04581d501ae3d246f485fb0b320f041e4820b1bb61af4093917f127a3e7481e92632512088c0e48159070a0c8206bc1f30aae07540488ddb2422049c0eb80d7034a139c0e484c1235104860dc81da8203105c00340d783aa022c0f985530122155c1e0826f04020f240158121034a040456880c705921cfc14480d70cdd2b466e482270639154e2ab8127207909be2d3828d0db605ec20b8cf88403167410585aa83e7022c0ea80911bb607cc6f485fb0b321af410582010aa609bc1444553a59249242ee426f9bd2084c10585fb0d7a24f47a483bf059247dc77e923124fa4dfa100c1f30bf607546ed86bd127a022c6f482131e920f2c01183a519e618d431b923283e7075c04881d5011609bc6ed921124be07cc2a98289051a01e45a082010e5e084c156831d028643ac015455383aa376c137925f03e6024404592110ab20b24397828b0416019c2a991f68e5f080413441f38122075404592110ab21cbc144828d168207cc13486db055a4aa2397c5590592199c36d911724ba339c03d8441221605ec92a834684df022c048826f05120a340f981d715a109be0ea8ddb01160244164921104de1cbc0eb820b00ce49a42a9d25f1bb601ec220910b22e614f493c426f83aa154c13752498c6e09a28fbc5590db6478e8f18006a34f06d48d451738fae1a548fe510b88fe48ca7afcf5f2492324a70acd01000d1cbe145872f1c2a080408f4e15851601e42d18e15256143b62ce8e149f4302bc06084aa9a37130c1db4ad1851209a405980c7055e49b2397c28b051a16bc164859d04d1073635f9172823f0a2c14682c904d1022e0ea808b039a1cbc7a48de90bf616641e083c915a204c481e8301023e1a2449e4ad19bb6085c35e917f1f411cbe0e6808b03aa1cbc0988305060246448fb86951ab6017461184e70b4e268a397c1cd0116024439783c308b634841e18dd08e5f075c0ea808b039a469c8bf80a3024e37d43978c85221643b41dc84e90a261d6c68d8dcb08362b42885c335221543b619a8b2916222b6c2b190ed06da4a94374472f9ede2bb453d8beb180a1cbc34e8627091e47662b18742a34f469c0eb8df4a34f0cec8bf85270bf22f5c64a848f100a1b842bc8563253907360ea81cd23b237a47a480510b3217ec6ed91a71082085c35e8221077e0c8c18f85dd1f3a053431b8384a51b085408f41cd839a4766045928d1e0f1a3c36d41cd83aa07340eb925e9be7145c60241cd83ae0732642c33515f12f5e19c8adc839b075404580911bea2f5c0e6875b1b96493c7b785611e0e32146f98621082647647924f0794f61884783475b9e462c6a0e6c1d517ae37d40e6875a97af075419d92cb1bea15845eb52d7842e4b560f8919aa5970ce457152c186762fea5ebc5f917ad49ee174892084ef094c13b524786aa28c27c0c5251f0148fe14a92d50389487e1dd8adca3ef022c098903d243e415c8fb521f89ce1a4482b84e70b5e130488c51f78792047c93d5057878212fc2734fcd8c4e18845f347358d761cd2783cc1d17f230645d68f270d360d6491f4efd80f64b2a777ceef20ae3c1c1398fd49ddf3bbc13682751df93bbe77782711f9946ae1b6834e99fb0a540038cfd046911e623c8570a21b02b405c82d4a1d7166c8fb4c23815e02fc16a473d8bbe3dfc1c144af9efe43aa0f4cd210831068606392d6811707542ab85530342022c886925f23220cec1979122811706840ea85530ab2155c045826f243e4644257832f248d022e0d085590aa6155c0ea808b04de46448d585530ab2308c2f3873c811706840ea85530ab2155c045917105463b642fd826f232207a28d5c5fb012603a433851a79e9246ac6f4473d86761cf26c1c0b1234d308e04988af0cd507a604581e91b0521c606192c0895f) (ReplayFast.packedGroup 6 0xae401e800f00f200847a48de90772081412b821719820ba44db8879120e0c04310825304ee043412687550db623e43d184d9096a13444ae4257802e107465d81790bce1af43664255807a01d403c8255051201e43bd89b7120e21e4129824b1cdd095605d80b90c7d05e6453806b866a24ca00bc5e700d605e405d80b9016e005c0568255000a32ec1a9863f0bbd095605d80b9016e005c056910d083a0d4c49b86b517b106a673a85b91cb105e601e80bb0172234c32188f725cd05d641d89bc811f01d403c828880d701ac05c80b70711021613a80851bf209b46ff408584e209cc723406b80f601d4035807900ee260401e88cd105223744db89330532241c4ca836b1c6e39c47008e931cfe388c12a825304ae033c234839f035203cc047825902f2106c8f4808502e9233601e89810bce23348bc88f71245233601e80bb0172179c8bc864311ee19ac46648f7817202ec3218021045a23dc97448cd817202ec32189a9119a2694316836f1d35265603c80771cea4bb471c48f78b7223da4c0c07500f20a24002493b935226544d289811ffe24ea6dfc335114d00f6056803c91ef02e405d864301720084116807b1cc601e47148e6d0b6a2692469c0b9004208b405b838911ee234c4d288fd0b720dcc72e48f7853202e4010822d017601e43218dbf1bfa38a42dc88cd06e623da714ce590c1e39b26fece710c1e3a6a6dfc0b9004208b403d8e931c52398c6df830f119909d66fe8e4504ea39ba976c3491d214ba675a85b71cc14b9e03c8e7500f63aac75a860f136e319c4d24d1d8aaa0f0c68e8796a5cb027416791cb072d35e61e48d78a5c70a2c96fc0dd01414b6e2ce820b0f2d4b5665d8004a59f125c58752bd83c614f290dd21b0cd9365619c8d949c4f389c33443278d7a0c9a463c8c71aba19aa189c5e510fe0c4c34b52b3856246e4958c22503f60bfa43fc2b110fd09de1ac82769fc7393c1fa8fe2a5530bac17f52a5842233c294ec4910cbd42061fe9080a3ef15541e184e09bc7378c0154e27890e47da2dfc5eb0b7d015e02a805680b70a1c67e405780ae016c713528b897a495e35f81490a1949262b08ceca2cb1a942af9164a3c31aac8f086e8a48b12dc35592830ac614548f0523781320e9c003478b897a1e2a915cbd30a9e14a402784e0a2df338c25b916ea3330dcc171834c8edf12ec3b750c782920592821c55709cd40d631786a922d10abe03c82af249140be3439256974f2e9c1b98b4e9faf0ac41124fb5855e09a27c3c47707c13d9e7b3824b048e08f47dc4f679ece08c412090129ecf3f5c11b8fc69eaf1a6c27f4dbf9b7e40bc2da90429b7f16e42db90c69ae3009c0a74d598c4a20321a9c353019134ae1fa900e834f34bc0d34cd385c60d3a572c3c100552b76038806f1dc126461848f5692e70c3481a495f865e0cac57242ab8b3217f42d541f983f20aac112447d88fa0eb40b648e985d2013418045c78b8e2ccc2d748c7856608aa198c331168a0cdc55c433186620cb456e4897825a0c122cfc59f2512466a449c221042d223e949802b02360c022cfc59f07ae1782445c4b70a3235fc267488185d24b548fe484f86d21f9c42748498d120bfa41ec37b072d20b633288208e2b0da46df46e580a23bf2210c7c5103a15e432686e4811f0e7c234805b00e606a438a92cf00d248dc9228421256605bc047478783e20892385c079055603220c2c7a10f0d006638581850032030405e857109e2172419c8563107a144c4168893118d20f6030805f1ae120b62b1806300c24a0c40c881f0bce1ffc2f09199112d1c2e0c28339111506160c28cdd12e5061600c8513018202f42b885c900c2017c0c28f670af61f0c880928306d226446ac4185a456172200cc05f00ba059406080bd0ae217240c280190ac621243c48db500c213be11d904a803300640068185026a1724278888b0e1613bc945470b8f1225cc277c33703aa24420c2ccd30f120614445897312be0434030805f065a22f418e812706d223a441e9197031a1c2c40e418599a61e2406080bd0ae2172400c81851316049c42a817d1a5620b42778fb502de240a416c05f0a363e1a0c2c3390f121724451851d030a049c4164185911e02f400c818502fa3ed40b78880a5171b3c7b34e2f8b9224bc3c486b70ac624425c2c06100be0c724cec16f257925361708357069d13c62788339170913c62e4894d1116030405e85710ac626742e4894d1116158c06080bd0ae22e1428e806100be01742788e6907ee20646b8c36913220c7443d44f18d3e017c02e8d71112e1af443d928b09e238bc1fb887b132220626b8c5bd1ae14a2e4c89197061a47825c2c94d0b922e14451888b2457158c3c450358616405a669ccd30b912e164a68b849ecf158c4b94d2b8ac62676031806100ba26725c2c5c9018202f42b88b8519bb17243c48cd38ac615844af4b8580c6018402e89730ac60cac46c86bd13560f3c4ceceb1047640d24c8c06100be0c2c1848f66930b149c8da9198929b1afc35b894d11460cac46c49658226134a4a6c6bf0672231e199887a9127018402f86ff8d261a1419145c98dfe26740318061170a231c1958893231225942e486890d6a45f44c88cd3129a0f3c4c28cdd0d9240ca2e4c6ff133a1c5c2e44b858dfe26743bd85c88dff006c5c289912456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3d0913f20ce2c048878b1f0116277c58b88b703120dfa833cdcb0aaa4b94833513fa21e2c7c293918916593fee3178ffa8bff157435085fe9d67443c28d8b1e8bff443c2ff898589d615a23a0d10f163e125c3a08823229a368c5924741a21e1d0458f45ffa21e2c7c58685ff19be2cb429385ff227e2c348c48b2d130a17e47598d34930b4624596910f163e122c2fc8f2c8bff44fc2ff89850c022cb24c2cb25221e261458f45ff8bce443c58f85ff165a149c8b3d1b5192944fe89f8b0c9bfb188c6fe513fa312459c59645db8b3224dc89f85daa2cf2cac88791a3163d44fe159913e8407088410147458d361d128acc53509c5454e0b79158a27f121c31f465d8dce459c32e511d8aca0dd2887c1e315d20cbc562927d19593f1e25e8fc68e77149439d447b88f623c2864c53b0fe941a62988508a0cf1b6c363c9df1a5e1b1c56b816f162d41962fc8c94a0b3022c4ef4ed787723d224cac5f3043640da436c99521910506520862516563d245928e19113a227c2d885a910821194348868b0d0a05040268d291602149443688050dc216c402485a90d0a1a2c58b8ed70aa22c7c82c848b2361416622b91cd0cd1372e520835915ad32be2fe8cc0932718744c94cad9b960ce419d8ae88307060c65786311961060e316862f195905ce0c192e102e540f6474888e8b83164c31885c08eaf0d9c043875704f5400e2d082689ff71f9432c4e279c4e19c239fc58d0e7d3fe62328d449f8f44742c74f478b323d1a7d8c62f151220b42e04f9f8bda47427b6c6010b553d9e170835705f53d4619083230562220a78bc2ff0d121c5a476cff305fd1bae31786ea8af723b42bd4e558ac615ea435c2e910d5010e0a491af00864a2496b4e3791020e6252ecc890a5a31ba4fbce551c6d1bae52e86ea8cff146c2af8742869f20743b687b70cfe0d3a4e2c9f7138a0d544e149f786be0d644fb4ee186ce0d6c5344a5f88fe297a3fcc063255511b634d87f8884711b42114d6f81120f6a4bec0db014911ae235897c924702b405b81e48d8b094c49140ff81fe35ba30ac6150d8a0d3276bc5a90b36374273ac13f042216ba09cc35b027139c606d8e6d808e02826fbc08907bd24a6108892910020c0a6c4d2531691154e2a98df692c715844b145458af636242a241e78ac2079c2a34c35892e123c61a4e59a59e2c2272ac23d06d538de1b5823b04623952700c5230e11114622886da9bfb125432c4df9859e19c26dfd293060532ce1e28d2891d323a41cc4c7385d221ac94b8efd0b5d010e026804302c92f66174919a974f0ba42cc886b1bd1181e34c8606967b0ba41cc9191072e0c7c0268b3e94bf0e9c9bf49af8c4644fa4d6c07b08fe26b24d4cc730ac632324d2d1d519211f6e3438695064117161e785c48c27184c2c987da932b18241fe8eae887b187c20d843d0edd252625e91f68f3b14b43ce492987820f2426f926e92471874833491986b22b4a485c1c70ae123f61078133060523de3498685063d23c615a8a5e8897112c7c848e1854a4aec0f88b3305b23d240289191042d108e1ce842285470a8c16d4829854620a2469c1f925760a2a466c663241d220e8ce822690cf0e9469844ad895a15442584861854e0e548b845d38ba6176434b485985de3d447b642a188ce0a84913429b8536492a41dca9d04d120de06280b1096120a613e82d88fd7070c0a74793856a34c4242802301911d5678b850e8c13182475183f1217918261f283eb1d8116e626c835906be2b2a2dbcba706de0db459e45b597f228240898aec8a5f4a243e644d986ba0d8c1ab8a5889a3156422a4469809e04d21b5c36b1f8e093c721436b848a091c735435387f643221a1c53b0a6615a200bc5f9002d0b5625e8f4684ef04c413b425584aa220c1ac885884db09b443342778aae40f213ac2750a32148c4b44275929214744a74273896e1464267426d906e24a448c890b11c2094c03d807500f201dc0438efb1dc2106c0b788fc84af15541e1911684ab0d5c1b1886082eb085c6f441398f26063200bc139017602dc2b78175002e02ec011915307b612f4296878b0532142a0bac175027226dc4d0895d0d3602ec05b807b00ee263c2b78561097209544a1841b1f62095c483425592ba12e42b0869b00f601dc12a885704da241c0b7835b1f621824887426d90ae01e403b8f9f02de241a12bc07b00f2444c20d834320d109562ac852100f601d422c911709160ee46594175802e008c00f800f00423fe446b4139802e02ec01185e7027214bc1ed413984aa020c4a1813910f201e44db807b00ea05d40ee8857010e263c20d8efb0353094c483417584aa24cc09c88790106250c03c89b7017202dc03d898f0836241c1c2836d04a6416209cc255197606a4499406b8d121a4c2ed403d8c3a26da00bc24f017602e403c80210bce005c01e8139044e05d43bd89b7135e241c7b3806b083a21e4129864304ad01ae0078021114e085c65d806a82eb00f40ba801684b31fac478425784ae16dc2da8ffa84af41942dc90028273005c2f38cc10572005c01e8175027224cc05680b905aa06a620e8dbe827300f44d789b7004202e411380bb00f2179c65d890710f20d6412981a91dae18c48d6813882eb179c6608174807b005c2f3803d198209562fb89bc807b005c2f38cf304aa) (ReplayFast.packedGroup 6 0x19bc8b58c2e91c30f7c1ed80b501763e6c216838300c6286c4708c7c94370e0c1ed83df016a02ec7cd842d079a018c35284bb1436159427a86dd100a37043378ca4943712ec352855f1435234e28984c9079a234c52e8ca70976157c3558a1b89ea1c6c3e3877691a70e0c1ed8483085a144c1e688d314363d7c355876f22d630fa50dc063070610b41ed80bb0906234c25d80b507be3e6c28983cd0abe1aac3b784f50e361f1c8b5866f22c5234e640916b11a523863508561234619bc64348d398f230c47af8fb68edf12ec7c7876e8cdf1a4c344916b1e9237a404585fb079202842ee866f2512234c4704971943614b41ed83830906031c1ef85390a6e144c4b88c93191e2b1464885f520bd2b1664785f90bf634d486d860f04d241d24b8c52d07060f6c24180630a7210b47cd80bb124a286c56289710d42144c33485e70965045e7a28fab022e3c4a4b8c0c70d2a326c56e8971196630dc2478ad721ad25c664d80c701764a244b88269179a2e241b990a90c1e416a56ec0bb0d2a43942478c3719664a244b88bcd17120dcc8584ac587b6120c7cd842d158a326c64e84970c5a4392562c38307b6120c0638f9b085a1a848b58c3521ae43945628ad78c1e09a48354ac5a346326250dc52d07060f7c21685390a6e0f348b58f5f0bf23d7c35084390a262b144d28ad708723d7c34c8c950ffa2b74619861f0116286c9188bc495bb158c2478c2895af10e43508ac5134a144c64a88030c223b5c2064ac593be290630e85131b82200c37e914893bf125c2488c3292e3031406380bb25120e22492c11d025600aa23dc625227503a6074847a8b831aa42e048b78a2e365a454c6ab1de5227e29990c68eab153c8ac40e381c61d522dcc26b0b7122762aa91e48eeb472c91f470b859e0a1a37ac52d251515de030870a833f067c73842af80da2b7212cc4bd245501de0dc80e9056a1bd4904801d08f6005c6ee80771aa644846f8854123ce36ac03a82af051215dc12c8d928e7f017493c446f88de2492395d19723f1174e178928088771a64661443786ca1caa1d7c355235505f61d283af09cd041e0cd85550aae136c0838e8f02fa3a441f283e91d2a3a646c180e909520794333839682fb10ac74988b71d2a10dc0be410789b615540838f3d07d60ff479f88b71e85041e2aa855709b61dd4264889f1152136c2aa810707fa0fc478590950856425c21d817d9852158c6194107899215542ab84db09aa277c44e810721323e8c7ec8d8301d212a40be8d651ace1192083c3eb12e206d40be8027020e1cfc84f83df0ba608ec80d473f88060fac39f80e9095210b40638d652146359c0d7839693bf3c2c78883eb0e7e11dc78648a98aba0c041768181036622a41f583fd12e2045c78688b71e2125c67d28fa9116f11dc39f48a99f46045c785489f840a0c1444f477581b6381c18288a9113e3cf41f583fd1e7e1dd47a148a99fb20fac1fe8fdb0eea3f7a44fc2f920c22c4a44ec1ad022d226e06d83788e0b1a6434e8b1a822f226c382811690db01348c547418d0e355a304c7410c120fd41f683e71d411d063a0886d08020fe4756486da16a101c74e474190da42da302c6850d261a2c6fb45df856208aa268caa51c010626245841309a105060c48141195906260a08ae9256a0622280c563199106260c48b01221e2c7c2ef912e8313140488785df095218145868b1f15ea2cac24a8623031214e46f0867f162d18162ef8501031214ac8878b1f15ea2cac24a8623095237844b645018a0210c458645018a0214e430245018312443c58f81410a022ba22ffc6b71ef1177e2ef91891619177e2ff8b2b221e2c7c0c485df0bfa2c94363c4970afe22a43e145df82822ba48878b1f1982177c36645ff8c02330466f8b0d0d9a18040a08ae9221e2c7c2efc6850b5236f41e188151601140635c8ac50ac6203c7ba41899d66369c586414182822cac2808b2d221e2c7c0c48b0d0ac61aac8d1450183122c348878b1f0ac605043a08b2a83132c5c8878b1f0ac20504595910f163e462459686a1234505060c48b2d0c02050466f8b0c8283140456286ad028218a48878b1f1d66158c4078ef28a031dec5968189962e443c58f85610a4e050431485f91a6905060a0848b031219b20a0c1410bce1804596910f163e149c8428f2c831305042f3910f163e06243008b2d0d32149c66182cf1c32177c4b88b250d5243c43fe87b703aa1b1c4ef8ad70db6155458b8b0109db05bc45b41418bbe25c459286a9221e2c7c0c4889d113e40e4335866919820b2c59685f11a66351c23284ed0b520504348813f1c021c240268f89160113b681c866b0cd229042ef8cc1165a1a644b882cb1a66351c4208b250be217fc245910f163e07544ef8189113a227c1dc84ed15ea127c1e1916d160247c41be878f215e0c7418f85011619351e2d891ad13ed34ce1138b330b3a16aa4b8cf491bd217ec2cc86bd00a240e496185dc8bbf25c47a48de90bf6166433586692576177c7bf8d3292e32b14592821b1a8e2cb43008e41118e17cc36686b7161a3e1c4b841899b96359c0c48b0d1d66443c58f8369102506260c48b0122fe1ef20c5c561199106260c48ed31659062689f81890ffa41920c4c6c1227e062c0c48af483171e8438786d5221e2c7c24783bb0886134c0c590588313)) (q (ReplayFast.packedGroup 6 0x7d61218e6682fb27441b28a42820f0d641ad89d2814f0ab48be82ed0d2a3bb40968305014e139c02890570055029e053829922fa1a4c26d85a8814f45f434a812d060a169c273812d060a0a64083919122fa14b48f3882b06d2179c15685130d2a48cc053868905260bb4349855503be073c1c480c7056a12ac3368d01150647ec0fa83cd0ede05f421c8819192630d466444399ebe26946be843882fb05f47af85650ac21c241ac8a9482fb20648c3881f10461c6c37084f50eee3202083c5e710560a642968513025a45f434a9233014e1a2414982ed0d2646447768305072e10cc033817d08260e0c37284e7208634a491c818103be05640e585e523f6041c1b9876f198615042b08545096612ec5bf4541a3f62e245ba81178ac612ca083c5690a2615043b78cc3020e158442e8faa820f06cc2648107022d21762b0816f103227d22a0c85d1156041c2b2856102de28520bec12d060a45f434a82ad0bce0bb4349817d03eb169c1db911882fb0a642968513025a45f434a9233014e1a2414982ed23223bb418283cd03ea22740be81d5072e06042b4843300ce05643b780ed06e622ac42e8541020d22ae7c6830d1e9d1dbe8fd88ab1ebe2dfc5b28b890ede2e6a455cc95100a1b844558b7512e22e02455c8050dc21fec3d5877709ea2dda415c12d0fb9107e800823b1cf901ae34986890d1e1a542f091b700d50ab609691910b210a660969191060a435415680ad053248540b242ad825a0c148be869509ca01441768eed15c905c615684f8814f078c8be8695025a3be4272852d0a2634a48218ef3232220ac344829305da1a4c7768305042a302c2d480a71156179c0b8841f06662ce220fc41f06662cda20fc6a521e21ff43db86930d2a234c87d83cd08260eda0b8cb43176e28045e18bcd14d23b84247855f010e189c0b88d050cfd05c62548d830bf6053c6ad8171083d3be6096830500a24644415917d0d120a4c1768eed078222ae01588ab0666240a779c12d22fa464459d868905260ccc5e84eed85d645f2772c3351479347e1e185551a3d37c61b28df09daf03840b1817709d1232631188c89da716740f885aa9d6f3d7c74e83371f653ace17c8e9c8c9b193432b908e9d3b41846478b129d2732a42928c629ce30114070850e86a70fa41a94df7a18a43441f290de9be32594089860a9bc701b40398ee49bbb441438c4dd9816e0e12211c435084533be35f850d19de1a3434a81cc9b970af41618ab29b7b43fc27341cd839a378a237c06f08dd36ae6d5832f066630126d5cb7f06762d226d3c33b168d365e35e8d6c9b27249427241a38d1e068a6b6c2e9064103c603d8d6d207900de01b80f09adb0ecc93d4d65965a278a642cc8517d5355e91e83109aa70ccc5a94d479a8a11a42d74d338d720a4a696c45306f1335e5918f6717a1334e1ad835713c50a5e253866c84b707ac14b825a999b098c8e4831e999706fc0bf4cc397160f3c5bb4c99872e077c4784c919f963bb41388fd2991f15945844769861a1da2562cac5228131e61868f7a93870d5c4e14bd7999641423bed06d1e4209c4844464fa1c2193c84340cf806e033c13880f181e2061c3be4bc581d612c25e0c07100da3be25dfc6890d2617725d7c4591a5a1152206c09d1ba1061628b9161030a1032596c33514112cae6b785e4964b47dc3488796963f0bc40f64b1786562d1a295c52b129127fe4ff87fc961b125432f479d897a1e7429686f5124a0e942704b0181c2485257ac385054e3762574c2b507092b7630e861f15ed2b5e01380150269192e3258f390c923cea085c14b02152b168418cee90e705bc25c887319a5290605c9289148129768af846894831afc8e7852e943712f43ca49ff8f420dfa4fccf570f8a123c290857e8fd71a6c34e8ade8dd336e45974035819e00d2373c33b17ad19be251867089e313c466b460b86e20bea27cc6890d1e1a5441d442d9ada0d5c1b289fe865b149c560423382061faa0fdc9f913ba27e41ad8ad283eb1a4c34483cd0a2614dc29683df0c160bac0fa81fb05de3e742f38233085a4064337832d170213d46668c94865b144c29b852d0c160bac17786930d120f7c0fd8f9d0bce08cc0fa842d0cde40641e68c950ff61eac27a832d162513d625d856509e910b6349868907be3e742f3838307b6120c2168513079a45ac6f484f90d4243c43fd91010dce2dd45bd8b590ac2418a373c6e706e62efc5e0856120c62eba373c6e922461b9c4d2862d087113e635288d321e230d43fd880522021eac37089710ac64a0c27c830f208d25c65ad85631ea523861b9918691a71a9425d855f21e2333427a42338a5a0e0c1ed84830c160f7c0fd82ef03ea0bac00980b5085a14e4469916b1bd2143c11987ad97120cac58d4233988e08cc6188c4915f22edc24b869d06ae19fa119c48f0466157c63c87ac8467123c7f68ec30466411a469c5390a6e324c653916b1bd230fc654850f083643bc3d6d03b1fce08cc75b466f96ee0cb4584460b92e214dc296853900c60f6c05d892511a619bc28988e105be0f3425d86a50d32159427a87ad0dba1edc985882319da182c87c466f8a2623841ed80b501760f7c7cd842d0706018c50d86a122d619bc6158c7f0bea12445204a1b8d420f6c24180b501760f7c7cd842d0706018c2b091a320c6) (q (ReplayFast.packedGroup 6 0x1442091c13302450ef62aa83c509c613841de88f0878b155425f85bf11e20f14274497186c227124acc1e110f51d5e31387568247048c01549538aca12ec18f832306d204dc8f0464785e23722210c5630d32108432384fe92a3050c01546538ac6477a323c6530c8e3eea305c4b70226182c26749458986228a4a0c62d1bf90d3e1ad8373224615840b7834e925f14a450d492b953a099a3cdc12d0f3524a60599132924b469c0d2428585b60a1248fc2870516037416d491d8d221a54595400d801a36f2488c00d19dd073600681cc81e30034078490f801a364a481c00d1931029e00680a68f3b00343ce486d801a21b2478c00d124923660068a408087003402140e9801a03a246ac00d1c4d232e0068928918300345d348bd801a36fa45cc00d1ce922c600689ac81ff003407f48ab801a34da451c00d23d9167e006859e911f00346394793801a1e4a43dc00d11e114be006852e90ef0034969413f801a04fa435c00d24e921a6006888e90c7003494a485d801a3bf242ac00d2519206e006886a9033003493147cf801a4a4a3c4c00d24e11dbe00692888ea700343a94769801a21a23a8c00d13e11cb600689528013003400445f5801a45b22f8c00d22311726006911a81930034064402b801a00aa2dfc00d21fd14663ec87ce8873354405280dd0cd90fde1748d6e870f2ebc04f8015228d0ab68c791c123210a8e04e828a827300948e24117813a15640d2811f004a469a07bc0e70545030611091fe817f37042fa897f119102f60758dee815f23b4031c15f060901862c486da80bf0fac814400d801a1d448c48cdd001901762c985be803b197c4bf90f080371da44c88f588033084463a400d855a018c030805d003a1d442e4885d001a268c3b783970032045c24b848f1372250433685550ab235344ac85a710aa182429e815f10c633a418081131145006600e885d001a017403089a30ea2172406080af00be122c2588fa10aaa1564226898b12b2215425c869b0a4215fc3e287a106fe04340898165114617ec29e8c0b17b20c044d589b310ee236477082df0a31003642e8751003a0ab4030805d001a006c00c82cf10ee02f47d086670aaa1564226898b13ee16a44ac8855042e1a4c4d9869b06021884481810d027102f60318061017e02f4122823b049e0ff41f890251f7a169c81b40bd8ea2172400e885d017e123c4a0855512b214842ac885519aa0ab400c82cf01ee018402e80bd1cce38d46fd818702be384205ec7510b92007442e80bf091e25042aa89590a42017c02e8231070e394470e853d061a02f446c438790ba00743a885c9017e123c4a08555055a0064167806300c20174006801b042e0fdc3918cd10a7a0c341c343f78ea20074031806100ba169c2fd8609135614f410d838797b2236205fc019003a018c030805d017e3994756823d1d8a198c71d8ec70b7a26aa05fc06300c2091411d824f017d00663a885c9003a0304057806300c212c44dc84970bee0064122823b017f3f04824903107d6169c8144019803a26e43a885c9092e02fc05782d9018212c4030805f00ba38ac7328231061a393c46c8211017a006208bc78900c20174806823b1d0d007615681e3003a045c2758db50a7a1a9427585c900c2017400c833321aa04341c3881b0dae2014878824f047a399a1c3c8b9170a26641b483f6822f00741568061022e14f41c3833310f622f4124823b170a0e548074117803a172419981170bf202448b385611181045e19c806300c2017c5c28bd90e821f5c1b491030aba17e440c401d803a1d4408b8019066604b48c888bc822f14b421c872c803b00743d985c90a3a1a942fc811687ef158c3f888190be2254205ec0c1017a15bc1fb4885848a08ec7e2487b80ba0184733805f1c5a0ab411b830d1d1222f41ca8b8490c7018c02f8d1289df13bc764485d803a1b6a3b7c76f047624723c4c06100ba092448f475183c60ab232ec55b0db5150604e828c8a3318843a844f18c46197221cc12d09e10fde031806100be1d043e9413182624a9c82142ada4220ab21c3c5250a3e2512156c2ad06760e1c156832f11b10e1e9088387065e0ab21c3c0bf070e0ab406080af00c20174300923505b60fdc46586410c5e336c487901487ef0cbc46a4387817e02f41c3806300c2017c2a0851908721e241fb89731ee51e26030805f00ba39741868e228a33018c030805f00ba146418583091c3e0fdc7b04541855a018402e833513ee268c43d821118450ab6156888506720cac49788b124fa462400c42ad855a24ac06080bf015e018c030805f00ba0b6c2a0885d10c622ac4588333125e14cc29d89110b9212c43c48497250e247e11b8e64915733844cc860290c7150405f82ad015e0b6c031806104760924804891d07d6169c803485d817e0ab405782db00c6018442e823b049234ac804485d8a8202fc15680af05b624ac031805d0ede169c1088863057e3a046838e888edf017448e82310dcb08dc7234081861602022a0c2ad017e02bc030805d05b6268a28cc06100be139e18583091ed112ae2a7858e8873018402f82b598f24082156c2ad242248a2156c0bf017a018c030805f125e0ab41728911056a1ad435c8387123e22c41e789731ee60c247b042b58e2e24ba156c92f1c5e1c5a14cc61d0c561962121c51919c5) (ReplayFast.packedGroup 6 0x1a945ff43318d4a1474384412b866604ac19d8b5085930e3c32d412b86660b242fc91270b7204ac15188fd1f7e0cc2095c5b906660b242fc83af025623f4198c43b06ba0ccc2928da682570ccc16483af0b72449c1ae86990422302c18282ff0772270408682df10161dac095852508d90b2636083310592022c1ae83330bf2154c12f88fd1b1e369c292843a8aa7449c360808b06ba084415190ed060a0bfc094861885930ccc16487970b7223f44f385f90aa51e5e310833b1491154e36085528593449c4f385b906ba0ccc2fc869904220a8c605830505fe0ee461d810d0252270430c83af0a0a1c2436b8c4b0592147c5b3461985a2028408f45b983ae0cc21aec331066617e436081d706ba449c091882b1656363c35085538e12147c6d543af8c3a36d2095cb4713d22cd45b4816f075d047612b8d1d0f2e0474095813e86630cc419986c1224e048c048833b0662449c15183330aa617e452486210875134645e922c86630ccc198833b16990cc619885b906760ccc2fc8b45168e0eec5a28b470c3e13422dcc333224e154e4e08dc90b710cc619985f90fda0cc4415812f1b1e154c29389ed16ba29445c08b3b083605bc129861893cf1a943608daa8aa71fb419985f9066220ac6c7843a86631b042a983310c3e149c21d47ed86661b041ae81270b721fb46ed435d91fa20ac1ae8ab706ca279a4e0c9c1166123f647e8d528247095c09681229bf30dcc5444be98d22139245ec2130019215603c807505150a8e20e82110e3204a408d8855077e0a8a38cc21106061c64349912a8e33084420e8303117a1a4c6bd417f82fe1c621c3c5250e11097e298855109463afc0f0838704bd1cee5fb8be90e7630325f1c381000d2f7e5ef8d2517c5378e292851f15f5377e069817b051922e612b92db0779214e31688c88fdb22e420e821110a61fb482b83c90f9d376687585f10ea502fe31680be9b9304943ee4541a2ee001a091c12306010a8e3e782fe84ef178c2d841318a8203dc151412f826209dc1e0812e85a302cc1688dc189f20a1a1aec36106ba2752535c61f14d50a6624b82989b7f187c5f44dbd8c5637f2431c41d0b561a4c4314db58c3e2d8a6c7c6210c3e292a6aac36106be271a431d15710c527061b0835513c923f61b0835f1381214e42988550b5e1a4c47e49b98b3226e2099c689026513d635584f491a714744694d2b8a3a45923a9d0eb0ea52a2e1ac8d2a81831684060488f894644da18ac06f1bc508ce18a823287c70a341f1828a8a4701ec44744d18a4613422cfc6bf0b3d184e318861293fb3d242f148cb8d323e520b9c0f302e522864fe88a0917310744654855883a22e202ec6af00b904be42a812e93fb14942938a8a939f273c1b3835913f9273e532835b139d0b562cc82d49aa7279c1b38a4896632cc41ad89e6940b29b41b38a049a930e0c22a4cb38d761a4c65987ce986b1b0461a4ccb81723762659c3d70bc9297e8ad8a5f0a21227609692a72465048e34a889d05d6048c65987ce95b30ccc665464f86b20d8c56c464d8c9a193a4c8c9911efa3d6a383c6290e0d299e5338ad906b2290a5d5cd4917562baa6a4c35506ba2b62665c339158d2cae0968bd2946312ec2b2915293af0cec6a949bf946226fc1ac89d694c718b47dd4a479aaa35224fdcb2b0e151a9e35186a6935326a42b08d8e939b27ec4e6835b14c527ee1b3835913f506fe66581bf0e331c64180412f85fe0c1409787ce8b7316e41af8355148d16e659883591491136626c85b9248e28ca518c36706b628c2074c66b072e03a433846a78d4a1a9c5bc4d9796560a1a04bc541051a025c2604d9381b60a2253cca7906be0d745214a7994f20d8c5754d83877244d266ec621131527866928b1882fb05f466e836713c134de19b8e188c170d943054d2b86ce0d8c4eb4d2985c237c268fc3971a0f073c2fa481987822062152cb4105493416082832095bb2b740a04aab8b3224dc1d28f9c95532aa45554cef8d263d42620cc411956187c6214ce9829241a259bc4c5166d31ce1e08c7299c30f0c2d44cdd85ea0d8c0be4aa98c3a18945544ad5947e0d6456a4c418c3a188c6204cdb86c60d5c5314a6786c60d5c5334c238b7e308a66ac0c301620b62668c0b306f10a9611382a5050d2aae6558621155532660a88d9698f30c5c0b24c738b320f242714c358a4e3a4a47ac8f51f5d308e478923290e3153c2438f408cdf3aec33784a310e2377c16791a5220d21c633782cf09463aec7a48de90c6a0efc883887101312f3638f800697872f7c3138a6c974f052c7a8400980120a2231bc73106390f161be83c48bbb1af431b82230bb92e161a3923b02c92cde35f90f295d306fc5744b2b9c0e0a2257ac929044d2b961a3865c93571a4c4d54ac58672386254ac0170bce16c42d583c9027d29662d484db0db526ae34289aa94832c040b24a1ba07237e40748d6693570c8c4d58320942b2ccc1cb49f1802e179c4e8cad10786347c2d4859d11e1271629689489373166c56249b39da6466a4d6c4a5093e03224d5ced320dd07b669781ec90e31b649bf8af50ce2116414188709333113436d499186ba3d6a4c5c36502261d124b9c337161525c64e2897106b60d9c52c456b816215aa38fccf90ee9138e2df8876897f1c7c40e43c5828e0c72099c695062e)))) (q (q (ReplayFast.packedGroup 6 0x109a119c5e7015e1e5c1a382e911f212d44e785ef232204341b485b9046631bc6a182f28467133c3a286d70c4a2abc4028d5f152d015e06786c111da1b4c7e8823300ae0e5a119c0cf0da623b47e8918f0b4e073c0f1823281970844065445380d608a44fb40cf819e018a065c2ff05d61a4c344868f019505fe5158c6f17b621cc64d40cfa57a05fc2d380ce883f0d6c51840cfa57a033c0bfc6cd0d12057c18040cf82fe033a179c9cf0875033e95e85a5042a084468b80570aa60e5c6ad915d03be057c04f87750db60bcc06743f788ba34021c5c2fd02360fda1c4d2bb23720e5a19ed0c51d96442c1fe8f8721bd0c4e30790e8819716bc06586da8367338c54c40cba2e6012c2298d2d25be032c0598dc082e340ac1f5903281e32c041cd40af815e0e6c58080af82e203c418280af0bf21b040f1815f214e3b2c1228ff082e305c41cb81e3015e1b040788603214e0c140af81df05fe0bac34986890d1e1a541cc8433165624ac237417181e20bfc0b88395015e1b040f190a7060a057c0ef86930d121a3c34a839910fe180c48581cb033e49b4002887b03660c4a0e5c30502520bfc1758399067903c605785f90d82084410a81cb01e2078c8538ecb07122cfc9014389849242320e3c4a9178e3762078c1cb03be078c07881c704ba02bc36090a7068e0854108809f0b4e1b6c30483830a8509760f181cf0711071e07881cb015e1b040f190a7068e077c0e786030b4e08541068211035e0b6405c8869004e053c0b282fd083d03c60e580af0d82078c8538347042a084430185a7041a464417486bd0bde03c408d815106460e2c1ca915d0b9a09740e3454388ae156a0e5c0af02ff1b0495e40af815e072c63a40af83c62c04057853d042a08340e5817f1346173c54980c71b76150a2e7c5cf072d17be64c91908b9f14f485383472566464435e811b071633cc47a872282ff077c29e8215041a006459f82d9105202e406382a910d22f142cd817f0a870f84391417f8e7a05fa147c4771789072e0e5828f07370574182428f9602072e057828f05fe0bac344868f0d2a0c141cc861902520e6c0f190a7039609dc2a18005125621a41df83b11dde274c5488aa7150e29a41ad89f88a870c1409482a324da0a1c05080b31075072e1478399060a04a4057860305fe0bac344868f0b3210cc2f181df0db634b48b9800503961fe42f2446f839617940d9c3831fd209140d9439b851e018a0d9cd09046206ca19ec27705460efc0028868851f0a3c05785a70c06078c853853d067a085410685a70736109c231c30102ca0bb40e7814e884f0d1c17e811b083f18241fbc5cf011302248a78d6e87370d1c8c886bd023618241c5c2e907ee02248a7433d83c620dc19e83899b76031c1c48396867b02bc1c581e311ea12a421a853d214e0d1c108820d05ea0c1c8c882e911f203c419e8ddd0ece36ec2f792d1084e11dc12e839b190d0976124825c851f02bc0f181af042a083410885a70c06429c29e8347051e073c0ef82d9017221a420f802705fa315a20fc53d214e0d1c30485cf01110a3e91c820d01e2115c32e41af842206bc06381e3178905fe147841e815f05fc05786cd0d120c040af86d2883f312c11e8d08851f093c11d841f20a6183c820417f9602118a057c17f015d06fe124824504763ee20d9ce4d1cae183c72241b19c96393c1f28e48830f061c732417f8bfa05fa0c3ce5f07ca398209ec13d1d1a183c737417f8f9e015e599923903c608442d3838b05ea039c1ca81cf1052072c16c80c7051e05fc6dd83e10ae206fc0ac815f00ae05ce11d805f80be0ff41f8902480bf017c81840578366015c157846f104e05cc0c380d1067a1d942a186fb0362119c75a418798da0c2418683e51ee505ce6b18e2b1c7a3a5470d818702e5209e7018e0907ca3812237cdfb1cca034423747cf841a0e5c8378d69042208540ef809f0eea1b6c0e781e30b4a169c68e892105e511b67fb882720150bce6b4839703c60c0417986950f9e11b448583e1049208ec39c83fd200d35a68c782e90d72487268ec397042208540ef809f0eea1b6c8ae820d20de073c0f185a50b4e033c490c15f046724840df41c79cf63b343078eb8837f36ec1f08608819f073c1cb81e305ea0c0417981bf0d2a1f3c119846d0712071c485828f07c2347406780d108de08dc6a9ce8107ca3a0a237ce1f1c6a39842378e689a3b37ec11b8dfe9a1338a4731439b9a120f9c1cd8e3f1d7211ac7644d099d563ac471c839d08d5321e7398ea90c1e3a7a636ce2506163a3a027c04f00a20c12067ce871c7a39e40678e1a88c723b40b0830483630f942318e2503623a92625cebd1cfa183c7684c47892e22f25ffcd0d1a112f961a282bb07ca0b12328c1830c72180c2fb90e88c9b1934874908d0ca2437a4d2d1d513492cc634983b69657302c10882a3059a1b6c6968c3b22e5279e2478c48934b31fc2b289a49217031c92841c7838e242c490c0c7071123f61198300917b463432f47f1814e1d1463747ed877618ca3cbc7970a42145c63e47979ad2318230ccaaf0546311a2dccca5190e1fc4636455382be4642236c4a91f0e111c1db418589220eec0c2400d801a347206fcedd17c9003612b83c30aaa415c6e88049001a4b6c04f80b501be4dfc8b5438f924222ac43b435d8d46) (ReplayFast.packedGroup 6 0x13600280570d7e176402686db00662cf41b4837d11823d242fd80bb002e1134334856f17b2052431485d71e5e3394027898f0ac22682027c0172365013600282e911d246441cc85d900ae0b542cc820d0a4616e445d807900ea02b405c80bb002e118c256863f08ae057c2d3804d11421df42038e8b1a323832026c01700f2193418989b0800b1764035804d000a11dc1cb81b91302071c22080db01d21e4c336849f015e17640268005130201ac23b81c70882036c1cb81b901d21e4c336849f135a0ac4396848b0bce0da432e804f027a05fc64a88050dc215fc1998b8c809f024409e89cf23e2013a06dc4a501b6115a083c1071dc228020e3c5d9009a001403584771e9105fe0bf8b9a827b04f40e3417f939e013e6c5817e800b013403585d9059e00140e5844103ee0c141809239009e0b2c22b41f78396013416785d900d63d8c0fb828f0597199c87580a8851f110422b85a70ba907de02682cf00d6001417f8693009e16ba0e5c04d059e0014035805707b2341a026c06b0bb207dc4c081cb07f601341808693009e180c2d4404d851e0134220898105960e9410688688597115c10891c6851f180c4c082ff0d26013c2d441cb83ee2604035805707ae072c30241f780d61764147859103ee0c14180923905da013c22b83ad0be107de2ec806b051e16440e5844103ee48e422b83a507ba08442a141f78c060e220e5c06b00ae1cd417f804f04ed01ae02b806b03960e5a035c5d90b2201ac02b82cb05a607dc91c838306021a543448427093e142445888d50b4e115a213c2cb084e17d21c1c06b0bb216441c1868500ae07dc026820d10d20efc68d84291a0d0e0e2c8805703ee0bf42e4811b070507de02b830505fe1a54344850c839706e40e5850880d7164403586030bb217840fb83008bc3164403586030bb2046c6ec438985fe07de1768dd88397242c2b7406b80ae1aec03581cb06020bfc02683890df600940fb85ef0bc2198c31a89028397015c35d86950d2614340e78509060a0e2493985e480d7015c2ec81cb00d60c0439ac04d041a1bea035c5d90396015c34982ed00d6169c2f88d1b0852015c0e7856f0a111bee17e80ff0236228a32ec0330bb11946328824504763f02283c5070a21194672782311cc914360af81510a19141e0aa85068c330f5c0354605860a0c0417685f08a13142418086950d12233a284c15102be14222f7c6bb115617922ecc0a70cb9013e02787f8884f06dc3a885108467109c119406380c608dc213446d88da3c7a031c0630bb21004203907e8bb33a1c1fc8e8080c7018c7444313a1b20c4c83945d5874a1d841ee86690a87031c05a82d8881742ac1fe909a87ff1c8c3b182398a8608e420583ff080a3a822e7d10b1a1a34445ff45b9841a16642d6c735128a00aa2a9c3fd07e241f22a1c2390a8610041fc8ec48a873a9c20390c0856f0adc06444b58c0616aa23bc6db089a19c4433866c880726e42d7405783aa015a1fdc4771b7508e611c840307f60ff476544039d82100c86f44af8c02022a237c59d0b5d015e053805688db101c1f88f1883632ab450a4173892a22f202fc05f02e608c40d84463815a02e416c445380be08dc0b98e830e720f9474044518aaa116a223ce6107ce397a213c4271cca10048144427880e0fe472f44099d9e08ec828438b846239a219ecea51a4e3ac211cd0c5217a102475141f583ea336472882391fa907d680781f51f850bae7288feb07e23f92031d081210d015e078806318ea018c02b83010d121b341c5405780c6015c026811b03c6057c0a886d3214e0d1c12e82eb072e2cfc18e92d50db637642ad42eb80ae018c0ef815f0da6078c1ca82eb155a268a175c395214e0d1c7a486710db61134049425d9976286a0f9c44703e5018e078806284670cf47334063846609741cc82ff0d2a1a3c344806303c60e5c853853d10fe061a031c25d00ae0e6496a830502520bfc17582330cce10cc03181e3214e109c3fc8bc8884f032c11d82311ca1018e031825d846609740f1853d214e015c1cb818703e217ec837425d846609741c5d19103c614f423143838d2e166c436425d80ae199c2d3825d070633e436d923908ae078c2ad433da0560ff4822425d80ae169c333815f0c1108ce3008056827b08dc11d813c838f3424124846c835f06bc73283ed1cc106be1fa84072061061e0c3823704763a220c3ce670492403a0b8c1711ccd033e067830d06123dda067c84b2039032e733903307e24112057ccbb059e1da443d82891b2e1144381405780ae0e6c580805681133144644851718dd017e02f818680af02bc065805703c61e5c044839905fe0c1434982eb0252001406784530ff216b2067c0af139e0c1408685e703962a0c21d8c8918de12dc3f84089819e02bc0d78233039e097417e804d023608340e3872301120bce30292050b5102262cc8797068e1c8c04485d90baa16a41d2914f095d08ce0d780af0f2e015c0679191023608cc0e382f30bf20cf4902872285e719446584233a322046c05782e911d206bc0678797068e1af410681c701121c8a0d7c0cf00ae032c3018233039e06bc12ed25502c906be02b8603041a033c0578797068e08541c5825d0b4e0e5c0d7860884bb033c06580570c0608cc2d38215041a02bc1ca825d05e623f40b242f38f2e)) (q (ReplayFast.packedGroup 6 0x98c2cc817d059a16bc1bc817706360c9e14585990b5e1af48b992c719f221cc54e431b82fa098c2cc85af012e09a6166837905160b1c61d826884c7025c360817d059e0b3416382770c060de4397828a82fb17bc10185f9158a10ea04bc1d5012d00c62cc8f9119fa31cc01881fe812f025c2cc817d051a226c2d74203937e2a2c1b289c282fb17e42f780971bd205f4541843a83ff0bbc10140318d7a4724131826704ca00c449581ff018e216419385031239025e0cf86c1012e022c18d82870c064b242d58201257e23da18dc6c10f9e025e360809703eb0a1c3b382871ace1aec23792be812f025c0f18a830bde17e42f440978bde07a40cf809703c60e5c0ef8093063613540fa875102ba2fa42d741f599fa1b6c26b846f20de07d226bc4d70b46137c3bf816489ab05640b18cfd0db6135426d88011ea10c6e341868506361b6c2d784df02ee136c0b244c1897a14b435f8149237d07a66c281e8812f1b04260883b111e025a41dc6c109821f3e0458a8303c617bc2fc8699192a1ff440186fd09fe20ec53344c18d821f3c143828d10da180c13b804b098121b6876886c8f9f233c360819f03c61f3c29e88ed0b5e1a4434586930d0a3d441cb88bf02ae07d2476c6c103c61f3c29e85ef14ba1d440b28397117e07d23b3c60304ee08043b345e991da10ec0fd89cd092e17a2476c42d087523a60a4816524ae011495748cf950617bc2fc817d087523064d585aa8f9f067c0f190ed0ab63c1c8fe4751a35a1d420bec7cf02f922ee96492bf063d22c60a48531137122be2f788a386721782447c08b0c051ce63508699197a1ce4920487389ae1b6a3fcc513214e297486347cd86721f3235dc89b0519067e2f79127111e0ccc0cf88730d761fe2447c5ef224e0ccc360887301221fe619c85ef0d82067c0458873066617e456387f9028121ce0ee819e8d7745fc87a45b98d7616e23fcc87315710ebe1d787f917312206318924888871244221483b90760d5c1b18a6119b629946de8a5a90770504418883b1b7a2b5240ccd79103121fe4f08b02907728d41ac8acc9063246451e47cd9062290c3138af6833f17bc0cf83330f9a0ce455d47cd90760ccc2f78ad90f9a17e4292833902822ae40f188739b2a1a84878897f128120ee0cf90ed0f9a0ccc2f783391572275441d8a2f0e1621b695f8d66907717bc19c814106ce149430f88278bf210ea3fcc61d0c462d8235dc6250c46292a353c36506ae2792328c5250ff1067e41387cd0bde17e441d832d1b2a19446f492c51136067c35d86a709660ce483046518bde209c41d86c1095209dc1e482d503f20ccc19c8ac7157212446ef86509077209c2f7883b065b0ce4199832c90770ce42f7883b066628ba41dc5ef0bf220ec19989d506ce10ea41dc627226120c631186251469209e0f187cc8f9f1f3c1cb83691af91df63be89dc8ff31fe41b28363138d1fe651b836713b51fc6293877d13960d8c4ee477d86ce1df23e7c14106ca3e0c0a0477d86ca28f22f0c52723d506ce2f0877d19c606ca3e6c5ef224d1f2e7c083371bc50a7e14f8d388f2f06dc0a741b3836630ba3bec62509a6338c4e48113147106ce2f086270365087e5a0821f123d1da616a8e6d016609a23b3d17319a209a23b2c2a705b51d8e11082031daa40bc0a381da8ea305ec79981768873068433640a5814a22bc21c473d8a4a2a322f7c3990bdd1ce64d4862f13491cd661380871521090e28f8d7f04851cb619d8333168d1bee15e90548b9f173c330860883fb0eec8b7413f83fa04fc05c8226850b01e403a80ad01720a12263c01f0046131a35dc52d0f95197660e862114f517266e58c1f1b96172232ac11b025200aa320d213062518165f58c1d0836303a2f7c005025517862f08c250c4e2a3a2f0c6250c4629f22ecc32f172d175e24b8fdc8bab0b8c5d445c9857e29ea2dcca550c4e2d8a28cc8310a323e7a2c8c2291ab64aa22a9c3a71c621062291c3cf132910362ac840c895b12b4504835b17590b0631282c08a1b1ce42a98d528a13127c2d744cb98aa0f3c63544ad86c20d5450044a5805603fc07c850a893f0eac66744778a3e149c4b44297911e037604f80dd052d063634c85050e121b2c36b86790d460632236c15906390d4e13787cc831b133c5078c59031a2eea14bc8af052d0a3e1478a7b051e0d4a160c35f0581118e83b84cb1e6d08b6063822c889b11b47054427934e3e1c334417f889a109c0bf444da12a3a3c1fa909a884f10041f38e908817130c78d43fb934a2a244d443f79b3a19521f9c82d15110eb634a8b30871302cc05a8640870736241b9925317410d4e1b089d286270d4c1f9831321820fb485d43539bee0d4c85e83ef216d0c4e1fc83e721990bb674d909d07fa42b216ad2e3050d0b2e5cf836d06de2cd20d4c1a910f10ac66aa8a04851f0d9c1af8a0884e3417483d82711e2909d6095924c83ef42ac74b83f12141072e2058e96838f3fcc180417f9d2e0fac85040e984ea25744d0851512ed036e3548ffa815f10a41db400581e20754002406b8ec21c8a02bc603134500160f18004809b1b64003923707ed001602b80050d1e0bfc18082110d061a348e38bcd22b61432002c057231200141cc82110099013e03a804f1175013602b800507320134440404f80f602b405d84ad08ad) (q (ReplayFast.packedGroup 6 0x15a47af90e685931f9c40e82c88ed3145c865447b8fca11ea3b3ccd315b60d9450047638ec629141ac8ada8ec70d8c1ab8a688e7b12dc4c540d99452320c06c8b26814b125c052473b98d2314c63186538d5e194a32cd14b0cb112fe25f88a880bb017414c47398c5e1dc2397c5210d520f3c2b1916e859318bc164405d8b060172387c48f0f1d1bfe29084b70ac6464a164c2c915111b0e25088710cd91aee87789e719511a4e6188c3f176e28344ce8c368cf30ce4446465b8a3a23cc4bd841f108d19463be843a8c270e5433645f58bea0324336837b0566496a303c2ef0bd308848cd45a1a4422eba1c7c38f11561d8a2b6cd990281042e262810a81af400c96480d68acf1af43b7831f064208844a8455381a64854072845c8a0739c40b2425984b2153c2cf82210f390b4e19d82d28a031e2c0dd84c089f3191c01544dfa50a2ccc33644db819221ac41e44d986762fd226bcaad064509ce1bf827325810d4e0a583531b191356061814709f20c8a269c1470c6d133e6e791a884b74b7412d44cd8ac6284a023c04707c512f64ff8c94896b0ce45784477867244c2237c37d0a5d110e19c8b1c88430b84305440394c220c21fbc027166d0e462fe89fc83ff16840ff435d8422218a19bc6ab08410c9e75b8df485cf188c17343258b3226aa166c35b22a50a1616789fa83671b9c642419f82ba3b5a052c6ab0a01014e3548612807f18bc46440318bde00fc0298de900621b9c36082850b3216ac2d7819f0bf21a840528d7907821dbc656835d017e4a7c28f8c9510061bf44298bab0e1102fe37a85d1233502960cf803f00a600c42f786e70d8216642d783b90bf24a6c29292a1192a05243fe88051bbe1e8437084d3021a0594298926b1be900c62f7803f033e014c05281f51bd21f3436082d70bf202fc293851f1bea4a7c018892e817f136421d40a5807e014c2f786c1195a1b9c6f487cd014a17e40d986a10e1202fc53c40a580a637a401f85ef0bf22764541929b0a4a4a6c34c8709102219e43d180a480a71b040298337059a014c360808b04ed0b361668053007e17bc0d9c1d703650b36360803f064e014c166808b0bde0d741dc85f9087632543fe83f70e1e1e8415c8391064a0a345ef807d08850fde3fe88030f421bf4192865b0cbe0fdc69289de864f075c02942cd8bde00fc16683b900a617e40eb84d903661c24351832717e62bfa1bcc6bf029613148df43378aae022c30187c0864b21fc19b873a843f087c15242d386722b9a06fd0f7066e1782029c19f00a6025c01f85ef0bf2291c06f41f586760ce444440df85a607d438481f50d8243c44018cad0cca0cec06f42d38a3e4a7a166cd3705990b4665c893e808f011c3b440df8c3e037c16942cd9f9a29ac53b40978a5a025a134c4bd0a5a243a0e1c54f1569047e19c8aea80a717bc01f929b00a64a7c25b87cb0bf232543fe87a1014b0cec052405380a617bc01f819f0bf21b04523811f06ba10ec16681b2823f43b408f832503860b44134435d95ba0cdc1ae8dbf18350d76311861d17cd0c9e34c84ff0ffa2a948784325a1da47f2169cc010c3e2f82166c8b10969070e15286bf03d223dc0e192bf256e0a1a134c3790b5d07d635286a312e60d72052c4cd099e487c08983bb1405014e2fc85ef007e014c05241b38d824982029c05306d200fc2f789d90bf206cc541843b03ea1b0c5418699197907d629283f68367014c01f85ef13b2067c2fc86c121da06cc35087cb03ea16bc83786930d0a4a7c656870912a629fa0fac5ef033e00fc02981b30bf20ee416941b3916216bc1668ce910c20c942b3921a80a700fc2f7819f0bf21b040d98053064e07d49308268864f1f2c134c6a11506276438441f5916216ba029c03f0bde17e402980a58d4227643608df525362b147004053836616bc342819f00a6055c0f44053833e06cc2d780a503ea014c08688b1007e17bc2fc929b11164a7a0fac19f036616bc09fc6850d260c7c0f48143027d06ce0d983b9007e17bc2fc86c103ea06cc61d803f033e2bd492d41b3a2be30ec2f78a5d077200fc0cf85f904d206cc0a485310fb623a2134c5ef077200fc0cf85f90aa6001c166826905a71f2c95042cda24a15b43b0843884d344a46744263867228ca0fad0a7254106ce3e586a121e21ff43d089d903661c220f4c6910d1633ba049ca83040613fa01fc1d5007e024c16686c1059e09dc1bc819f04c600fc04982cf0d8209a413b40978f161bd40a4908313720f042d74093812e078c2f78093007e067c0f48cd50982228a0f4c09703c6067c04988af0f161bd42608483016e0df468f40938bde025c328873d007e0ae4289819f0bf21b040f191f1214e05244dc8093186a0b4c19340938c5a181a01fc1d50d8200fc14681f519e2226c4fe403f833e025c289803f039e078c36084c10bde024c1cb836903d211dc13b80319ce200c20f4c19f0982100c2f787f10e71024e0f4839703be024c237817719fa135c36d446f9bd211bc2d7906f0d221bfc0a884e48807149c540403f83aa135404b819f0bde1b04146803f0a26078c85387f90292100a26ac6c1012e17bc34c81e323e2440c4508bb905c237943c043278b5e05dc3fc431b8c062302131c277059a05dc163828b064e180c397409783aa025a0becec1048a3faa04bc097033e) (ReplayFast.packedGroup 6 0x22c060800b0a4e17e434c86a121e21ff410184ff0d4243c43fd91010672050474e862123e633b2028c1f30016149c4d285f922cd002e055808503e632a400580ef1e9217ec6f4805110820bda077c0ab1926022c5128aa71646081c04b8c65059a044c1bf837119ad002e04280ab03e632a406080850156320464984bb1ebe07cc654808b0d562894591869d154e267c4cd8ca3079e081c5e882e102de151c3dc87bf0ebe1c6c39086f719ae13ec2ca8597129a043c088800b01dd030635e8f490bf637a455580511125028e3558f27105a3b72042c0ab0312021406080ab16362c1425c91030116028a060c50116361584588851b09761aac20191df0a8a258c5948369082618a47a485fb000e030463940a393c62b6c0b781e6810b0624055808b066a047405182cd010a3c8c5968bf9097219744c542cd8a26010c0a48de9137204ce1fb85af1a8e140a042c1890156022c08e8811010a04cc2b08aa3186e178462e41338d3a2ac43a1848f186e309c50682cd176d02160558189023a028c045814903e20f1409981490d7e07c40f4808b0b5e1d441e3886d077e236429791fd199a0df401289ad03be0e5478e8d470bea19b43e0848510060be40428c9104920fc47e743c583e20f148d78493228e448422b83dd80923c721e2c1490d7e07a42d783c7077e2364297837d1a9a26b430941f19e92124c6f44133a35e124c09983c52336496c3a0876f06f61f5c02483dd072a1f3a099caad03e2137c3d380a90265124e1e3886d0b4e0bde4d98216814702ac7af85690a7a429c6f582f701461af47a485fb0b3237a48af8841093d028e055808b01450bde055808b0ad214f48538f5f1bd6028c35e8f490b3237a44368465093d028e853853d0ad23d7c93b88110d3a13b42eb8fef10623fe496886210efe41c417b80a310161d2c306849289db15a47af824704820914118877d21163b24825817b0b8d047628080ab03123d7c2b4808b10221a7408e84ed0a362a6c6188627091e4602276c1890156022c7af8569023a204434e8ab110161d0c3da848f0d2504761e18555023a154c1ba8032859b044c2764189815607cc5978ab3193a36e434e856106c60b34638852122a231245ee8705155e0622382cc71145a35dc276c74709d90b360e78b2f193a158434e84c1191612ec0ea8bdd155e0b32351c6210281178631389f88baf2a4454d89d3084229a204bc52d0086025a0c4c4b91e4a1d0c88883b90311150e35491de8807150c93241f3815617dc0f983390bae37d451e86250bc2440c201843a8bc328f431281cf098217840ea86508baf07cc2938497067217dc2eb8625057e197c3f487ff1929175e51d85611e5907ce2fb80ab03e60a442eb8b23154e0d8c31284ff0fce45d43168ca68baf02ac0f98645155e125c14885f70c8a175c2e48f6f1019175e14885f70d461d8c2eb46a3948a2a444508aa30972262c0ea89d283e717dc0f980ab1bea2c8c34e8aa7057e0d8c55386250c8a073c64984c1101a202c7af8c8109161aec3da916b082643e20f9c5f70c8a02ac24b81f305ae17247b7838d0c4a367c25489c50c4a1a8a37fcda910191a8e7af85691b4a20321c6c815148907ce0e784c10156073c7af856903aa476c3b181f30d3a1c146a78adb02de278a0f9c4970bee0e3428d81f315350e362bc87430f8a18943db89d315362a8c4ce8a6883171a943518c7a8273125c0c540ab827202ac1c6877b0fe10e3609c80ab1a661dec65786ff23121fac1c6833510020b2459346ff827202ac699877b195e305c5fb860b2312300a305c5210593158c2bd86fe815704e40558caf1a661f9434d8f550c163b9431284ff0bee0cd41648b1c8c17304453985f70c5e18945da9174815746246998497027232bc3f5860b0c4a1f3419a80ab147d1fae290851b0ff1182e30584970bee0cd41618e9d1179182e3f5860a8f9b29b45378a750ac62402055c0ab0dcb15e43f98da08c17125c37285eb1322182a372c6e51322477481a46e58e72182e4d487428a871c6c3e38e5483e718942eb418b8bd61ce209cccaf0ef604e48c786b903aa33040b181df231246bc1ef85a7052608142f381b108da48741b488610d1e0b7c8e486db0c720174101851308a6122c0f9813d0282150c6a18aa9153e1aa40c58a230c1631f22a1c96d194a036c64f41398ef6073c09c854310c211b40ef8dee82730e5c1bd86b90526462431c86e50dde04e2372d18f02c606fa236c46d231d0e2e3728885071504e6113813911051f063e087cc883f1a7420f405d8d361a7457d814115fa2c0c02e8afe90db0efc1e3876e90c708dc848485998de322440b8ca690a72a9c54d8817152120ee31c883a907b088c398483b8306424a418c08917b628ac644842118dd205619a8a7a902335047b848039522044c4e942cd945a0b3464e47018e021e7a26bc6cf02aa0ba426b8d6c86a314541a8480198060cd458747f995f60cd45f647f198260cd459047e595fa0cd45f8438d96060cd45fb435186a20e3440a47dba51e49923e9c6a90d56313a3e7c9ad1b0e115a2e9c6b9004a089c2e947cd9e62092470747cb9a3600aa3e0c241048a384a372c8851ca506fe3e081bf0dca390a3e0c2410462091472d43f387e617023bfc5690efd1e8e1788fac8f1705340dd87db0fa51dfe7af8f4a8efb))))) (q (q (q (ReplayFast.packedGroup 6 0x290413b41b18086166435e8caf001a002c853853d036207ec10582ef071a377c1a3850883f7002c0218599001a32bc853853d036235ec01590eb077e0e440fd82a504fa4afc1cb42a58ad214f485380950a1e0a9417b84ee854b15a47af84ee83f700340218caf0a7a002c2cc90a7036235ec01583bf21d60e442e88b010ad20a9417b81fa854b15a47af81fb9d92430c1f590ce8363166435e8143170a2c046ef827681b316a42d88685042613e2050c395059901765a0822701660b1c6cb4043801a010c00a859b00ba14f430190eb0b562c04254860307fd017600680430052002c660918f00ba12a406c846d0362169c0b1846d002a07ec23e83e1016a156c050871f0db507ee2ad8be50db506c600a8029257e0b5206cc1b1054901768c781630d72002c021859b077e16bc0d8800d15ae463c66085e708da056419183690a2600a4198839508520eb41e68f87134e4afc02e80d903f60dfc2b4857f0f8e1f0c389910108220fec4b540d9934a1cec06c813d194903662a180d886ff125c0fdc1fb06fe202c880813d1512327a1bfc61d0c96288c0a0811318c1012e2b084cc8087003400580430c060f1402583cb1bda0dfa025c6030402084c0258276878b180c100853d214e0f0c0a188c100be0f14837815d072a061a1e2c1b106390f0e100802b04261d4a02fca411181010e1ef800d00161ae4021837f0026084c1e182a522e6034c254805e8787004c1d8c2130097012c1f1437f8ede0f2c1bf4043a31e002c04d815f0085026e0098213013645ca021c6b900161dbc021837f871a0cf601581430c8e41bc19040438ad233042d38ddf008607660ec83751d6608d2021ccc10b46169c35c850900860dec2e9400d80160034218833d05c21bd4260814907ae11ba19ec43106790dc635f876f174e00aa19ec60304022b44170814b8056052c0d088d9044d0b8610983c904ed07b619e83f107fa42e2006c00b05c2003445c84a90b3235e40ef850f014207b41c68379121e0cc41ea860883db16646bc83c11f2207b48f1887683db1a3443940af87aa02ba088c76f09c607b4015400d80160b842cc8d7903be057c00680a102220dfc2b3411182be002c170800d02c6144c699856907822b442f3833107aa0c6c1b886990d4243c425987fd096a04440fd925e86e312a435d8f8485c334cc00582e106e10e362ce820b0b5d0dfe1ca91ca86f31a446bc85be86e322e42b4860309522b441798639082e1224198c1cf03be136a170cd330016180c170431b9ebe0bde19c8e9c85c3080456888f1039e05648ed88c1042616fc58f802a859b364c6cb427b8ac246141bf426386623e6428e86491e5907960f2877684070a444b641e5a3060dfa0d0c6bf0f45064e0b281b9023207920b3c3bb2195027e2b180a2812f1aa47d840439a0a1a5a008c4970dc9002e00580110d82025c2988149008622c401880c1164a0fdc0b385af0116064a04bc0110d82025c045809e821f0f3c0fe409f813e00440d089d9021e1b9c313929f0bf2147c21d41a1812e0044360808b013e025c00584a30405025e00581d7012d04ce19d92ca812f027c4ec801101de4a7c28f810f0c4a209a03ec54f0a6e308c2df83c109c1004600881d70015004604f89d9001649f41c68d65002201f429880431bd20b5c2e486e9012e03066f4814904ee33c41e3886d233608842e8891080fb00440608011013e002c93e8d65071a276416b85c90dd201f404bc1b3010e18942cc8491012e354467b8757227218cc10285e71b05025e7828d9f07623a14622407d813e002c93e838d0dd218942e482d7254600442cc89d90aa2025c13b85a9040a46bc2a985e70266122c24e865f0fce1c347ab827b249e01f49bf845082673524286409787720f0c3b4924e8023002c00886bf0a620524021809703d204ca0c9c4690a05059e0a4831a8023027c005927d1aca0e3400881670916128c0d9808703260a443f6924e8327162c2518d51033e071489641678016027c93e801103c207449518d65071a080c4be81b3010e059c0d084611bde0c74817815902ae05441f0844d1a7a145c9274167a4fa359404392a30cda269c0b3924f0776098c25b819284c716d408982bd16222ca41e78f0282cf14dc25586c302cd080e0f08551175e348410181a126fd080e0f08551175e34848cf4011871a276416b85c90dd218943018011091617dc37f4011871a1ba431285c905ae07846b28603002225f40d980870bee3c22008cd6513b2274400882f30522493c89b83b902ee141439186d70a2645844b28b1083e72acc51687571891027e0f1800a8023027c00880490ea5042e178810a83e3385c2d041e78a5225220c5c5171315062627a928f1b41047e2a7879c807f17ac01f411d840e1082055c6310c421d2a028c37d06f1002e05581f3001617e402881110116047428082cd0672050451e86210ca104760058051114607cc08880c1088603040c585f921e21fec3d5833916124994589411186722c82087c33b04c50216398852e80a3002c2fc8527192a1ff404286990156022c10184ff158a014400585f90a4e0214055808b03e21a6464a87fd040613fc3fd91010672050431091f3249228ea077c33b023d021600585f90a4e07cc64a87fd0d32021427f83390d46290a042c64f0672290a028c0ab00a2) (ReplayFast.packedGroup 6 0x11666080438012223c35c86cf001600240228043004a0e34837877b0d72074c90e868f0f0601743b2828880bb07240ed4045801600243bd86b9004a169c10f921d0d1e1e0c14580f70519010e004888f0016002402186b90d9e1ae40ac831d06422d042e381a280871dec012800b0b4e087c236402583aa0022006c00d004a1a6c0218c3d134a328463f86a9021d010e0218623008a124406d404598f62c745e78c8d06ae374a021cc39185630cc3ed8a88804b317c6268c2118c6188c375400d801a204c01289a518ee45446174025804a26a42b0862f0d52125c2788c28804b00943118172804b0044616400d9b361f4c664848f092e3092004c00b001a010c01280451bd23d242fd85990bba084c68a850100ba0f2c1eb889b0e621e2c06b800880bb0114012800d0086002c6f4820b1e92025407f4045801a00940a486bf03d2002c2808045071a16bc8fe82f11a8a01745204045801a010c3bd8df5004a14040bb852100be1aa40a48045002600a4297813306d215848ef404582921afc028805d02c1009600680430ef603ec6fa80df004a05dc02286bd1e9217ec2cc83b90ac61aac25f870722dd0116021877b004a003406f80fb00be05dc1648df4804b010c00580251bd23d242cc820b04260f041bc88f10221009600680430ef6017c6fa800b0142009410592db152a0112050c00d00861dec6fa80fb0ac6017c06f800b014222e40d98f530f8644047938cac81f74a7c951404580624a8c2b180a31959010e02182ef00160804006804501f617a430140fb8d7e0bbc100820b0bfa087c8138323063e09840a68384808b002c02182ef0416003402286bd044207fc191831f04c2051c1c240458086002c10086030d721b3c00580430402180c1c680451a6630ea022c00b008608041c682ef04161674012801325b604d430186b91bbe0d0c0ec85088087010c35e800d001601140a480fb1f9237d407f84a90a0206cc0e6816194ba140a07fc6bd1f9205242cc80c1077a35ec5208ad71a8e06c42978e7121c6064a07dc00d008a14cc07d81b31bea03bc24b852d0522144c0a480430b32002c07f82770b52084c0d084c302c10686015876f11b20684462835281ff188c14880ff19e20ea410983cb02c30f5c3eb8a470aba0b9a07fc5a7006236cc10140fb80861664005800d008a14cc0778df5012a09dc0d884c307ae0edc209813305ba32b204ac599001635ec29981490d7a0efc43680950056159c46c85ad01fe03ec0b08a5f026609bc39441cda03e05de94d924e826704cc3ad40d9877e00ac0a1923b0a05011606c80430d7a07347e4800d01be37d42cc81ed036612a4022801502ee179c6788b0107fd05de0778623092e073c0bb83bb1ad507b600680430d7a07347e480df01b2166400581ed19e243ac58083c303df050c5c241ed9bea03bc24b82910bce32b430e862d0ee236cc531929e839f4a84951878f249d073606c8043195e14f20a5c63f18cd0366006800b1a6637d4077849701b222e40d984a90c46037c6f08a471b5d037e6fa80df0a364a8a06cc00b008616641bc8d79029616a42f38513001a34cc6fa80ef092e03640d9862302ee36cc1938f2c82ef03bc24b88cb2546158c8ec8c470d3a482a0a5c5990782137408840d99a6600346fa89f1064e32b42bc861d0c5a1962057c5a90b36036202fc2d31aea3062021c00d0016010c05786bf029247f40f486950d1e0bc46a38a47029637d4301829101de23042d4805f092e084c028851306e206cc1d286230fae15743a1414b8292227c29980d314820f8a057c00b001a010c0578603214e14f4179814b044e03bc30182f30296073468581770c8209da0bbc177235a0e2432640ef81de1ba20e6c14b0e46134c23c83271be5052e05980c709620c4c0bb8722821729042d740afa31e0286006805c813707b47c2405d92520564113863680a30efc43683c70679010e1bc8d330c060b84568802b11e22c7c0a18d2f064a296402f400d8016003412e82cf0bf6010c105838d0e16377c5a081be8087002c0068d67014209742fd8d6720de0df41bd82cf0ef626b404d870303be0cc428787931b0a4afc8b5870b0b4e169402181a10f95010e29e85ce801b002c006805103f601740288043001a002c65780af04ee05242cc810b09860f5c1db87d724ae11fc0e781df10d6365c2bb87888217084c050852e815f0ec435f83cb09860f5c3eb80af0b4e176a057c89b22e50176028800d001607ec02880430016017492d80a1a57e028204ac76f00560734697810a80a3010c005814b0c0e05240a585991af602bc1df80950056014429740af8296166465782770362130c1eb80af0fae073c2b741b18b3216a40a48d7b0ede14bc8cd85ad0b9a1b6437782831ba102562cc8d7b0b661afc2758307077e21b4015852f0b5a22ec262837d14be058c19f8095034e07bc26d844908be0f6439382c50f0a0e7c1e9414ba312026c301820121d6052a021c00d001606c402181fb98760e32021c1b10016010c65785990d7a0034853853d008a2b5c0fd82771482055c021800d195e14f40d890a715c907ee35e83a5074e140c0be85a7126e0c6418b8007075505f625480311bbe05f2022c04524ba351c91d827716020d1a022c4a9001607ec1098277006201140bec6bb02f907ee01583cb0286)) (q (ReplayFast.packedGroup 6 0x3404a81e3012502560078021197605d2049c1d5001a32bc004809501d20a4400b801f001e04d405f8c950ffa030404280930876023c21687bd0572264a060c0bb017218fc2cc86bd015a008c00f800f009e143c1ed853d093e31e42f240bf914e25dc42b803d0e7a257204ac009002e095c0ea8085012a1a6433c86a50de2196c3848d35085a18b43de4095920e229c4bb8857083e263a006c009017602e405b80ad10de00340a481e324b61d046a58094801b002403a800f00f200840068cbb0ef6085c05f81dd010600c44a18907114e26dc42b8879010e094c1038eea817f002405d80b7015a02e4437800f004232ec10b80bf0ef6022c0748255002e030421d8339196d030648388a712ee215c4ae811d10f102fe3bd8009017602dc056800f04ae00c42b9850f1ebe0e2a006c1e30012003405f800f015a02ec00b80b7017221bc07480c0807b00f44de40c18c06143c29e92cc817f02ec05b8571017218f4011816d015a21bc00b825712760c6c3018bd6801b002405c80bb016e02b4437801700f601d40078cc1231e34cc289850f0962002c047885508da0ae42d3836908ae0032057c895129e37c442340958046007c007802111ae1f5a042ccb905a2187c4d8400b815a02ec05c80b710de003c01082d9042e06fa004c00905d2002c04280950d1a0c0400287d117b2088c110826f0caa0f5c3eb4095810a002c004859910360e62042c00b1c6e0022028c237052901160ed92b70511002e005800900a20114174808502a23b52042c2230e623262028c009232a014202ec15106390146004805f01820114086800501ae01442fc86a1017e017487887fd0f4209ca02ec2b106762f0c21d405181ae0024002805f00a20304742820500ba03640508095127a021454882bd01b50256004805f00ba001406080d700a208147428ab1015e025206fc15d030d036e6138a111522132c39a8cff0ead036630182d70b9220ec31c81831b5a17dc0f940d7801204b402240c1808a00240288215041a017402f811b0caa37641df8603052e0024022805f00ba04b406080050d4217e408690a721e21ff43d08971031a09cc26c8621067629b2060c00900ba0114028820d042a04b4002810d00be046c32a8dd9077e180c93b8297051e214c8538859018218843a240c198d6319462a8bbd0ca502fe19d8f80810b1a6c05f85171432021454d40bf8a2e30c2057c971015e1a6c28286d7017e0af40608a191b862832060c69b0a7e1be43ab8bb706da0e4a05fcbeb1b863012057ca9b02ce2a1a050cf8707c2269c21c409597f228446138bbd15221cd415e875719f64b6467b4085857a1d5a02fc2110731017600480450d72135c1cc405187320022022d1910011002e00280098012075c02e805100160024022805f014217ec004805d0a62002c022927d00a2017c0a480a1010a05840bb85e7036604cc07780951b66178c29284bd021a2902050c1490a62166412c81610b5102562488623001249f402285e7010a0a443b8862d1959021608f82ef017d017e0a485310b321af493e81e71af603041058a4115ae129446c826f0a5d0176004927d008a014400580fb00ba37a42fd820b042619bc03e81b302ee370c3cf8cad0f6a3754099405d801249f402280fb00a203bc02e8177096e145c02f80850366291c4d74085801249f40228599001616a41dc86ab0d7a43ac43683c3028604cc19085651a4a0da4380405f801249f402280fb00a203bc02e8177096e145c52389af036600240f0927d008a03ec028805d02ee145c2cc86bd001615446bd850f010a0d1c0f7912d00be352430440858b0a1b6c88e813280bf166435e85a710da0e3c06c405d801201142cc86bd001635e403e820b05de08840ff831f09aa076a028c00900a214c40a488b103860fdc6a3850302150146004927d008a017c2f9800924fa011407d805102ee145c004927d008a017c3578cad1dba1f5436e9265026500962f5851700490146004927d008a153c0cf805f01f60f3c09985650f660b1433b8374808b078c0044043872a268a012c62f079e1abc67187a50c221994207823b0b89002601280450016010c0a483250b56084c2cf822300120754022800922fe02540bb800b0086052419285ab042602840d990eb010900960058043008a052419285a90402002404a86bf00a200940d9917f014205da021c095008617ec06b85e3012a002c004804503aa45fc0bb80af071a16640a486bf19ce06c441b83d700b9035e02185fb008a00248bf80950016169c0ea8177026202be0d980a19bea45540994095a312011202ec4c31a3618ec2884045808a166400580950b520ee467882130402009402e80fb1bea1af400480df160202840d980af10321c3c0bb40af8b3216a435e8aab0a7a2b4441e85668143274429e834701b10256012805d1bea0114004800b0bf6025405081b3095202bc0bb853d203d02be1c68557024e1342050c00b008a01742fd8095004a37d4077849701be03ec0048f2908262a140994095804a01746fa80450bf603bc24b80df001600242d38ddf012a12a41a2817d022a14f204ac5a70bf604c202eccaf008b009400580090086080402e8045012a017c07d82f3079e022c6fa81b3091e03bc25485eb219902562ac87c900a1017610080af0b6216a48378213027d) (q (ReplayFast.packedGroup 6 0x8f411d8e511c7e3b2c91c88cd01a2382a02ac0e7065e41147338f931eca035402a824f00de06ac224904d241a2334150904e81a306ac037832f053a08ec7668e2d1d82119c07980d1243102ce80e823b1d2d026604c8ddb016602f695d92a9086502ce04c8381016603ac12080bd160209d474b40bd9bb602f47f040eb9bb60e047449079160202f62f7924c816702641c0824904ea41e204cc0bd0166092412280991fa902f67e88d5c816702f47e882290456004c059850e817b3a241208e5101333f446ad4075801201d404c8b6a80eb01d45f8403b8b2618c401d4099800a0cac57e4075865e2daa02cc7e7021500ee310825305c603ba01cc68923e900d617e8d448057002439640078a2e33aa001c68b1af6011469780030b5633842d4820504220ee400392390896113c0698671052a0d140ca865707de1014162834709fa1ca462d8bcb143e34a458c4007800e143c0bd80b301ea0a22003c195179a104c22283a307de0d12001c6d9008a10d413580032592001c105827d0b4e0a0495f8fb508b61174990841322b6122c90983a324460aec0d38295038a0ddc238803b069600d2003c00325920114345843504d616bc1df8ddf034e08d411f8059000e0a340e28cf9007211149aa8d3f068a0ddc0d6829e800f4b2411f827f045e0a52001c68b00060a2c2d78287089601fa001c6d90d161a0c02285a7222e00ac001828908b61174333842522b611d4075921306ee0b1406480bd034e0934153823f0bca066c2de834917a9000e2d38045086a09ac91c807523ae484c89080070576069c126833f06ea01dc377839d08d6000c11f87910c1e096a03ac6d90b4e11548ad80d317c900ae062802b004e06e404c402b8db2169c88b802b037206dc341868f06420132022c1d5013a15640e48135008a339c6638075077e04640d281170056133c6e680c709021cdc9128e410115045e08b8130823304d40228ce7077e156403a8119078612bc09a804519ce0efc2ac80750232049a09ac1250e31011609a81c903aa0274022840d223e001c88a413583aa02742ac8027077e166c79485af22b60ecc90986db0392075c34191a9124a4484283922f06ea1b3c193412783aa00ac098404b9b8e46a2018c04b00623062035ce150db501a630e86ad0ac2450a025c005165200241958b96806300242ec40238c3a450a007c031026a003c6f4839b004601ac2d840238c02008c43382ff000a0ba41c0924d03ee01a402540238b5e173c2cd8d30801f04d4018858f0db212ac75f8b01042a049c00783ff0b4e008c2d285cf009e206c1ff8663001e173c242800512b2493403181ca806304d42c786d909563afc0188b01001e08541ff85a5000a169c2e7804f103604aa011c5cd05662a4a007c00f00460ffc1e58d310b9d04d63fa811e824f0e8409387610b4e1c8a093c239024e173a099c9f502262dca093c7f7009d047e0f180ba8197158c66288a881870ce455e40b586560ccc588408d89ce0ad2034c40707ea427a02dc1af019501464088d4113c5013600a802300520134028808d047e02d4003833f19f20e048de890b257e0014126805b03d646bc43d826b049a0ddc335829b0b4e18043a782bb011601a42118284816b005401380290826456c42e83a305762f941f491d7032a199c330877506ee066c371912106e902367eb8433044a066c0038d8501860acc40383770cda128c2b7808c80a30054026802900a208a47eb843303360e5c0958da32499014600a804d004e00a40288cf9082a456c42e83a305762f941f380eb08ea12c42c6834680a300540268051047d0136069850f016a03948de804c823b008c30c85ac82231a6c1a8410fa00a08ec73f410b8c4a45d207fc2110bdd03ee004838081df0dcc30a40e98c461d2a06dd2070ec903661758fe3080e0fb472540d797220cac59140c195f20cac5b2402b8426082c01540bf842202ee0048dda816f08f41278e5c815f2b0455d8085157902a66f3911f076901d603a807b08b10256004812a81270f440548668811f14746eb40858a2a020e2b1880f115101e62fb929c809f172c4d3404b9d220fb474a403d818e36c200fc0c32449003643a841880170d9402540098012002c03d8007015a01d4007850f0e3d002e004800b001a007c66587d0803f002400582e9007a007c26388f88043443403c8933120e21e4010836d0df5007e0058009001e02b4287800d232a007c93e841d221a02ec05c80b710de190c027808304da0cec02bc07b00f204f44db404f817602dc05680b910de003c287910d00ad00f6006800b0012007c93e841d221a332c8ca879b025a048c29b854f04da13a42d3833b002e01d403c890710f20db4138401f8012002c006919512450036002800b801a002c0049189003d002e006800900161dec00f4021835226da005c00d001202ec05c8023003e0f6c0a58009001a02b405c800f0a1e01e465f800a803f07d40bc400d801a32bc0498009012a0754004800f015a143c0f185010522052400b801f026a0594289803d0d4232543fe88050dc202fc010808f010a0ae4384842d13261ef2010c1490012003c056850f003e078c280813502ca144c03a8021009e0ee404783e3072a08143d382df015e1ddc2bf8497131102fe12a8cb509fd00f63b389bd134200f46d740938012) (ReplayFast.packedGroup 6 0x1de450b8c7b185a26a41b287f5190612540b340af8d9e1a2408683010fee3f4402d8b0b0226075450b405b8fea1fdc7e8810d0d9e1a1c8c786d30d120c0400580af02c205d427292050eaa1de425485a7010a39c406c823100b505d61958afa82c31b3c344810d0602002c05781610da60cac0f180750c0204cc5814161a31e3f443678687021a02143aa87f70ad2002c344830104360cac02c8e9d0a36412a042c5df010902be0f186d30c0202bc07486cf0d120434180813d8fee2c3c02c84c91cb2499c83086e4815f02bc074c32b001502be3678689021a0c0402c85630a2a12dc00586cf0d3e3f448c780af0af613da057c13723be0da4187884b010b35741cb400b8fee463c3fa80af01d20754005811313d627cc0f1808513d9002e0ea800b231e05844f440e9801602bc7e8918f16da044c0ea89ee801702bc34e87f5021a1b3c3438fd10fee463c8f787550ef2002c5bc89ef16be2e545c58b8306ca188c24a867e80171b3c343810d231e1de43aa91ef015e1a743fa869f0da61fdc0058b7717022e3c5ae89ed027a159431780e880171a740058b7d13e62d8c4d28b8706ca12ec8898b988017179c005813316b1002e317869d0c46125439c800b22d102be3fa86cf0d12043418086d30bce1a7c3438fd10fee463c5618ac70c5e02bc3aa877900b22ae474e885e815f04340b080ae82e704cc0b6c1e3010d059e3119180810b18bc04240af8d9e1a241808fd10da61fdc8c789d5158607743008ac70c5e02ba0b0c6cf0d1204341808fd10fee463c0b08abb157a2b0c0f1860b00b105868c786d31fa21fdc0898b6716da078c0a6c0750c0204cc5b8414b8b4e0c120a4c149046e08ec71041499c3e09247ae41479ed608ec719414386562d7a09fc69d214a0a4c7fe8fd113da1a1c3008b8b06ca47dc5c78b5d007e2ed4312862314a222e45ae413d86c20d945a680a7010d03261ad80c90ac604d41b98009092e04cc28d85790f8a1edc4ce8b831b462e2209ac51b014903262b180c904c504ce28d86c6818700240618b7e817f0b0c05f413180122c5a095c4af06b9049e1c1817e823712348b740dd866a037208cc3bb0e1d045e2f5829881fb00244eb40f5801236aa01ac0fd006903b612b89d08197034459740638a26018a064c51d066d02fe3118b0c80770d6401d40b7816e3a6411d90208153148c5fe40878152016603f808716420164300825c810f021c0a040a981122c8a043c009207e021c03a869b15822c4c25c80a90bce17f458e85930c561ac42ea806a815301641008ac10c8a17dc6d18b1d045218ac10d863920a5021e02c808715e2000c019408796261874248841b017e0ee48e180a90f321c742ff8ac10bfa021a05fcac11a2e146458e40a996262c24647843c80b301640448da31645016605f8a3d01522c840a08b1d0bda01ac36287d900b102fe0548b210c5a0502054c00915820224591917b163a462458483cf0c02231c1798994811300246ca40879f3e2c7203fc00912be2d3419a8ac080f700241958b9c80ef18946cf406b80ee01ac5d2407780120cbc59d406b80120014569832b1675018631680ca80bb160c7cf405783f246e41434049801201240a0405385ea02ea024c32b173500860998ac8801f00848648061001e154436d808b00060122007c1e300c217ec01085a700ae162c2c48581001e19b42e385e7219201ac108886100a604ac02e919080a700c45588053010d01ae0f190c90175015e0f1806100422c042fd90c900d6128425386670cc200246ed8d5b02560744108805725a20e0415b406b8042432405f802100c2432404583dd0bf62c042d386db17ca11045e6406180d601842c6867101ce19a476c858903a2078c064863509024a42035c0610b1a19c42c4806a80c301842c3858111aa19c4035c07b1b01018675f8061015244b4035807700fe19aa030c00f0cd100860108f6d0c0210ba010c1e3023e17bc004924d07020224010816303360182044c00903c60e040354021823e078c2f780090702075c17a809903a237a4044858f01ea008446a85e7006203b412f81f081db2ac4029c32f0436307430280528113047c0f185ef0012493402a838103ae0bd404c8de90aa2153c2c082ff17920c142c890ed258e003c34a86891ce20544023801b01da142c1338245046238a404440f58546150436d406b894612842c5806a81bb0cbc04c40498946169c2fd845d00920372079cf27105a1702077c6cd017502660048ac9010f00240778a5716860d64043830105fe04b41028b730d362e6c3108253000a02645aa4087800a0b7c0048b4301de295c5aa924d0702021c09180f316e5021e00480ef14ae0af45b280f516e604bc44b89f5040a3a140438cfb0ead03d600480ef14ae0b7c079c69b0f022e6a077c82b0546302c108830524b230ec02340eb8be62d3a06acabd0aca2afa068c00915b1023e35285f91a56023c245841322d502ce30e862d1541026615e91088043332c01040558702026480e80b301a208c40338fe0805f0e0404c805502ba0d1c0c38151019e00bc09480d501ee0b5c06fc2a304220b5206ac7f502562d52068d01d046e41e202ac09901be4ab41c080990166046c0a88125068e060402a80d51cce093c068904c81ab0d1c11e823b1d9603461a0912d1251015607380550462)))) (q (q (ReplayFast.packedGroup 6 0xa4037807300da221c48b869d0e921efc36f86ed0a0a10dc4868927001a026c014861f0066242202fc02900de01cc036805f122e1d243df86ed032204348c888b3069e237a02fc06f00e6126439987b50e92017c19788c2822b4624489411380120cbc41740e980de01c447f8725125901ae035800d013600a44849107123501ae03980710c2e1f8437b800d013601bc392806b220e238a057c2110555028e30d80ae813b00a404e400d8052003404ec0dd1261003601480a30019012e1b7806f00e61d2494c9122801b0024025800d00de01cc0368be30702027408988ad06de03a2089c00d009602741c08be300de01cc036836d01d33e9c7958f0e813b01bc039886511be246c4598359242e1dcc36f80598e92245a025c04b032e01640368071013a03ec77b409d818e002404e40c786de0dcc46f409d91660db445640598096003493f404b801a012c1328267018e3712025c2af1a761e0a006c059001a01cc03683151a06044a006c09d00b2012c08a82af00da01c467a8ae91dee4454038806d055e06f476d8eff19ea10ac0068bc109e603a208ac059055e045495c8288822b01b402c80711e02027477f86e31ded012e9aa812103b6012c04e805900de01b408a4121813a4d5402c806f00da04840da81159dce3ba43718ee2813b06ec02c863b228a01cc0368d03062a24e40e086970ade01b403980711df6031c24384832006027421f411383321b6a074c91306da23aa04ec21d16823bc202cc0591a76045404e810901d21e7c0898935122e23bc4a583550d36202c30f8982822701bc03987490ac21efc36f86f71046044c46f890d0936238425c8887055a22ca089c06f00e61d243df86f700e21c94471915511cd0426037807300e2246c4bc806b00ea19cc39240e980de01c43b580e9122e1c9447740e98f6a01bc0398748801b06f421586b71a26144400680c5021101660ce80590db5028e3d7805980e601b40388d3b00b233d40258d0280b346ec69d404b9b9a012a014c059005214ec005409b9a5e34ea014c05900de01cc4c680a30dbe026c2a5854912b612ec2ae854f005225d2051c059001e26ec4da807300e21f7c30b409b80de01cc36f84731319016602c80a3120a01cc037805901462634074895b08e61efc37b849b013503a602c80a3014e2294004832b11b5028e00280a31122002c29c894b2312258445b8773093623ba051d189001614e405187b70f8a144c3bb40af9b4610fa051c06f00e611cc87d894680b3267c4bc918912ce12ec0378073000a152c02c87bf0dee126c035409b800a2292041c009105d016e2a7802997a624bc2948fc6804b265c8164015802a35cc134400b8da61804002800b00b61b4c2f387f7231e009455e802901460502014c00b0fee463c06a402580161fdc0148acf0fee00a4005802500b61b3c3438df910421bf401f8aef23ee2bec0f1813c8053009402d800b02e50096002800b0282009402d86d30bce027c0b6402580161fdc0028b0e80170cac0f18029004a463c3fa8b710fee2df40058817171d00a63fa80af004a1b3c3438fd10fee463c3ca8569134a468404184a9013600a411980d904763b2206cc0d908020fe476140d9a17e101c75240af8da6180401286d30656169c73881e30fee3f44902805b231e2df41e786cf0d062e3c074851b01b209147574025815e0ee434e805b00161b3c34386d30fee463c19581e303aa044c1b2802523ee04fc09981390c462d62012c02516ee2d9c24b85211a450096012814c822727ac09989ec815f044c8c786cf00160cac02d83cf0c5e191434e86d30bce1a7c34286870b5e08140a180af02c2059c30e83af23ee2dba0b3ccbd09fe213a0b0c05b0266463c1ab86a703ba01aa0a1c62f0f4a1e7c3d486650dfa44043798d0f151219f41b482fb072e1b54419411386561a743fb918f03c62ddc089836503aa27aa089c7f7231e1b4c02d800b0bce1b3c34384970e72188c5ac91f716ce2dd4290827a815f145c73b40a582e2111c20083f5204900a61ef83e1005208b2041c15d09c9016e7e8918f00b6020c089918f0da63f4402d8601015e463c3fb8fd100b6029424b918f0da63f4402d86cf0bce1a7c2b1802306562e4a089c32b171503a64cc84a881071b3c04186830f65020e041805b1fa21b4c8c78601015f0cac5ca408380b63f448c780830c46050c33d86ce8107077402d8fd10fee463c041832b16d9020e04180a586562de2041c4b70656062c4f7405b83c6020c36985e71fa2001402c856300b62bcc3008b270a36123c05286230e2a22f202dc0051fa2016c57f86cf0d0e47da041c05b1fa21fdc58580a7189d016e7e887f700b60014585405b800a002c0f1881700b1002e02d86cf0d1204341808fd1001603a457f80af0a2e1fd40f180590ada020a005c6d30c02016c7e8810d0d9e1a1c3aa87790d120c040058059162a2bcc5938fff0281002e3678687021a1de43aa91ef00b63f440058a21141628745148fff144d002e1b2869d021a1b3c343805b1fa21d543fb89a90ef202bc0058c43192e12ec8898caa80171b3c343810d0ef2016c7e88c4100b63f4408686cf0d0e1d543fb89a90ef2002c36985e70d3e490c1b48373072e0ae44068bb3092a01aa057c05b0d9e1a2408683010d0e3f443fb8b0b0d3a02bc62791ef0eaa) (q (ReplayFast.packedGroup 6 0xf3c8c987b10cca170c2c9814080bf009401486010a7614e42898da323120034004805f19862ddc5c78b8b00de062202fcda30012017c5be8b7900de004202fcda30abe12ec004805f092e15e43e3871b232601845c9405f80122dc43058b9480530094289800d001200a4195833903c601cc02f805901062e74034806a8107125c0308b9a80d3157c25d85fb011600c44fa91931f16267202fc5130a5a0176195800906722dcc34e85e722aa2d94010805b092e01240228a56804300245b9808b00420792014c1e3005101460048d2b011e020a014c513004a021c2f3800900520ccc02886a10bf643c456187fb22020034440814080a3179c28980d1092e02cc0a04029804a021c00685e7013200a402d804f892e01a40a04029801a026401280870bce17ec018821b0ac203cc0a040258a260034004804f0a6614b4298829100f6035c012832b16e600a45ce85f7092e012452b804522aa2d92022c00916e60114010827a80930d8c15f8d588053002412e8a570972022c5cd8cdd13e9009602785330a2614b4298807b001a2c1425c80250be617dc01880cb1e92022c12e8049077201445d88a44804b003402785330a5a14c4289807b00be43ac58284b9114e0264004802904ba291401283b9011601240288bb0804b3d242d885a90062356c04984650d221a2c342821b132a1cfc01240298132002406b80cb00520ee42d480490b3200c402e81168053125c00680290f421f148d8405f960a002406b805f1b22050203dc0890bf200342b09166809f0034027807b0bf2078c02c80090a7a02240768d2b0107123c23b407b80f6013c02c81e30012003425d8513172214f40768b65091e1e3420d8b9a80f7003402780590976144c004832b0666078c29e80d701da017c247878d08360502039c00901122e42027c00d001214ec1a1804f00da3a74195806f8ac215945bb406d80da08f4118807b1fe901b68288247049e092c7e28e6900ce4042027d17900120212006c00d005a0cac199804f00da002c8c48da30a762c1c58a80870be6027c0a0404f800a0032016c009009e2e24016800d0012368c5c1800b170e462429d8b7502662e02027c009009e0032016c009001a00b45c4804f8672001455f402d801245ec5c18601001e1b347fe8b810d0a1adc5b485a916ea0ee4397400d801200345a58335157e0cec06e802d0d6a45ec7e885fd254a47d41498b870a66293c5c08b690c4a04445ba402d801a00245a58335157e0cec06e8073005a08446ad8a4f009e2e1c300800f0da6337c5c08343010617cc03d404f801200345a586a90bda18bc975847a805b00340048b4b066a2afc19d80dd16720db478b8b870bda1aa40048a890c5e208423d86fd149e00fc1518b5a801b0034197832b0666303c48a8ae30d5a013c92c8ba3140e0b8c1b9835b00de30342fb8da300e6086c6fc80970c5e207440f88210b2e1654019876d0e221c7437e816902d60d3418885c50216094409d8a71005a037a037c32f009e0cac57188490139013e199832f181e026c8fa832b15c60a4c5f78c070a42027460685f7042229c40378625009e311c7e885331f65013e197809b013a30341958ae30666303c8fa8c0705262fbc108806f05ae14840048d5b00e6086c0278533201d0276199832f0e2e303a04dc32f06562b8c1998c0f00121a2435b86b517f6356c039874d079e013c30084271329013e2f9821b17f6303416b862f00de3b7c80a804f2025020e0048fb30ac60cbc5ba407b88124144033886280e70024604832f170501c605680b905b501be15f82c314e101b600487ac80d700245a1832b15b5017e00480c080b701ec0654059816a030a01cc5fd15cd00ce3568d6080532c146928b1a801b00a419d800c805300a4002800d06660034004833910f900a60068009066622ca006c00d00b600a44438059065622ca006c05b00520164459803310ca01bc00687330ed6202446f400d801a00a4019805b10ca0d9c037806d00be246c7a680390139017e014805b013a0164459800d006621941b3807111be031c8cc86f7104a4a0c08a4059801a00a4019805b10ca0d9c037806d031e1ccc3da802900b6027493e891b00de01cc02c405b8066016c197800910b5016e004800d06c201b403882bd00b609e4310832f11a1016e00687590d961262006c029001a044c41a404b8abe43ec25d86af079e146c7c7403980720c02019c033013a01bc039805b12f2017c03a804b0e661ed42a6843112cd012e019805b009600a424c891a80bf00a4264810880b7012c02f87e10dda00a402d8499122d016e007804b013a017c3ef86df00b61f643f387e10dee16ec019802900de01cc239854b0cea020c29a8fd101d201ac01f843e810724344ab83610c3a202a02fc09d00de01cc038805f00b6185c30d843f001e3f444c3853508e6255a02dc06f00e6260c239854d0a9225544b7855d00b5017e3df86f7005201bc038805f124e1c9447d405f813a01cc03880a2809700cc006807300e2211402587bb0d02213430b800f10a1012e04e800d108601bc03984730a9a20e4218883e806700340148033106a210c0258082806700a4037807300660d841b28917110e1d243dd8681124e027403980710c3602bc21f403380be01bc039803309321ccc3da874911220ca400488c28067) (ReplayFast.packedGroup 6 0x540168015048e001c00480190702006c0a98304803300540078007065e337c44c92150bee15ac6018c130ac601b200bc00706d6268c00c80b70616387c0108015002e003c003832f00460b5c00f802b005b17dc575402b801208241078cdf1ae221a2010c019016e001c1998009249a0014007802300490066007802300320084012c5f7019500860048005070100664d1800f0012036c00ac00f004645e400285f30bee2c9a009c0a5061205fa007c00706660cbc0118009003a003c576917b0c02337c57388c715c20bcc291400f801e20ac1088c0b02560a8c61d80470609003e0038333003a0cbc0098a7b001e17ec018800706660cbc00a400f800e0cbc0098333003a29ec0078cf10062005660e803b1759003e003832f00260ccc00e8a7b1266002400a80190062356c10d800f0be205141c0924d011a02dc12580672009003e0078c150b362b4487585a917f22fac04583b90d36123c3198a088033083410a80090b3221a4026811c802b083410a8007065e004c199801d1266003c60a80f510d22b448758bf902322faa009c01d001e001c197800922f6180466f88c7003200840508fb301523042003c009002a15d40098007004a0b9455e91f50d6a2b0c1e791d301aa00ac2a8854f15722aec28b81fc8057005400987c923e9009600a82f5004a026419d85f90d42075c0028009116a270400785ef01fe03f410a820d149201f431283870055009600a82e5000a00248fa853b00521ad40128b7916da145c2db8054804b005407891f50d1214ec44c82e5000a002401283cd079e0e0409385a705fd009600a80f123ea1ad40028025005a002400a82e5169247d435a838124a600fc9028f87134e0bb43188b7a807f3a4411d9016805b00242c84025802a03c48fa86b50012164400a91f50d6a1a2429d82e5000a00240128677240a3e1c180800d005e159406c4025802a14ec44c8025048a08ec7de85a70149009600a80290a7600140048eaf0a2e0e041658e90804300248bd86010da6231c1a1806c802b00340098015001200845c7917b0c021b3466f88c7228a01bc03640218026368c004801d002a00945a98021001a004c0148b7122aa2d8c1518a5506be1a6c2b08b950d5202ac5cc4025801a1584009800922f6180436688c7228a01b2010c01d0026008c00a800900fe2b1c004917b15861aa43008cdf0da603bc55e85130a721a142b183cf02362aea00ec0050021004e0098021012a026200ac015002700140094015802a17dc00480530176026419d80ff0d422d3452484970a4e189415f801c802b00240118015004a14e40148fd100fe2b0c09984311579009600480250a2600b429085170fee2dda016c0250a26002403a851b0fee2d9a012c015007e008c2fb8009004a010403a8b4716ae125c01640418c8a008c2fb802509520054004804516ba2d1424b82c300820ee460582d70b72292c1af8d9e80830024020878f16b1011632280230bee009425480150012124431183bb00820114161802d00f22ddc93487e6808b2d343c78b48808300242998cdf005e052c85e403f802a008c2fb8009156e01fc55d84970a42009455c802d817e36dc3f74015804617dc0048da3000a002c56185132312005455e8abb079e00940c28ab880530a4c09687e2804b002401281230a7214ac0438abd1fa204cc5614025a312368c0048025157a2d9c5bc800505461a6c3178b4905822932012c009004a01d40998b6c804b00940048ac3171600141518497116e2d3c52987ef21f9009634d8009004a021c00282a30c5e2d341608a50804b125c480855f0059008e0108025000e002419583350052337c5a4802316a645ec5a780eb013e2d42011cb490d56158c2fb849700462d42014c00906560cd430085fd16a62d3c09991891691001e19a8009004a0cac17a807f05ca2d24006856523ea1ad45a786870a761b4c3008b531b42207c410871b0dfa001c01f813123ee2d12012c2f500210086195805305ea004a00ac5390015004600680110016004c195833303aa278c0f18087069e2b6a009c01100160034004802500b2078c0398029008202640098091129245fc5b289f5091e158400a8a5704ba359c2fd83690afa1fcc395401586ca1a74313918080270104008800b00120034012805903c601cc014809911ba004c00a89c50041005600580990012295c1b1869d001a2d9424786270ac21d0a009c00b001209746b382cf00ae077c0c3850f01a6017400980148083078c020402983c600a4020c009065a01ea014c00d0022002c012805903c601cc004809900b61a742fb84970092295c0148009138a0244022402996ca3ffc5cd402583c60044005800d001201cc01283390bf2234c695805107ca090c55d4025801a004400580730abe00940048099130a00a40208ec90492091411d908b1fde4aec825404181ca143c90a80411fde0be47a540298abe002c00490dd092e123c5ce8b6500523b24069804b0ce2038c036404b8abe13ac2fd8031079e012c8678413240a115a014c009049e092411d90e72116412c2fd8d5c804b002c00481e30a3e146c06b4011805214ec01291890bce144c006860100be0cac0438061161e3a746d18011161501861958da30976157c3598061164e125c2bc87c70e3613dc185813480c31acc2af84bb0436))) (q (ReplayFast.packedGroup 5 0x58c00587dd05ad00560038333003a0cbc000800f183e00645fc800300120054067802102ba39c4605924d05ae17242314021803a000c007800b02ca0b5c07b81250252037a00ac01d02be058c3ee8014803f086c31780812045004e10d862f028e0c2c811400b8006001c0a4830d0616009a001c00b000a000c00780090026007c010814e8027004c0124021804a05543fb8020804b002c3ee8024804f39741249004804b003c16b800b00260c14005800f05ae004c01083010d1247d40108003001e0b5c00085fd0b4e46240078009029e02c40628837242a0f842294013804200042fe800b0052000c003800902a604a40aa8125005e06fc01a85a70b4a083400980630882235c7c38be3081500860008021001e180a010c00b000a002c001802102a6009417f821100290096003832f0666049450481290012054c499800f05fa2eb425681bf003e053c6598629001a05bc019402180160c1410881570029006644e80070666029c2f3800f065e305424b882b024604bc08382d714f6172425480768017006434486830d0e000c09b8001001e001c19780230016003c00486031e8e1e5a00cc0110046001c0008333065e2bb400bc5fd000e0cbc0118019010e003c575833315da2b9c099918915c1000e09b800706660cbc011810301f2000c1818145004200945768acb15c247d41498373002e021a012c0f90006040c18180108043001c0118001001e0cbc005802102da02ea010c0070046003c199832f0016016405d80cb00d603240ea89e2803347d408f400381f204140818027026e000400c83010042169434b8003020100860038023001e0cbc00580110175002e34f86c90d6a002c5758ae71596086c6fc82e306e6355a00cc0f90eb9005600782d7000e0ccc004924d0b92043a000c00700020c34184821b065e008c00e801501762b9c66f8899227a2b840438539002f491456f4015803a00241c0801d000e00041848237047a003c199808d016e41ec0a98d0b0602056c154868921662efc36881828003001c011801500ca0004127836b1346006404681b702a23cd400b826b05061b6c77a80cd006e3e5c0cc91da802f0054127800f00ca268c1b580e7105240040038019011a0ccc011801702b21b4c8694017800a005a00cc017002a01940214017802a01944d1800f0012007c900801500ca001c1998009016e493400a8065000e093c04689a3001e00f400f82d700e20dac197802319be22640158ae10ae2021c2b19050802b00547358157003a005400380090702023200ac00f0046005c00a8025002a00140038333001e0cbc2fb8c1e802b003c003832f0046) (q (ReplayFast.packedGroup 3 0x44003832f0046003c5758001043217dc0018ae702822b2c1b983f28007008c0078007065e2bac2fb800d06662bb435a91f5009e021a000c00300220002001c005000303ec000800706660cbc011801d002a2bb401c8001003a005c00c815d0016039c4668007065e008c00a800f15d6000c00940178046007400a800706660cbc57680010d92005a00cc01d000e0cbc0118015001e2bac1998aed000600040b280e1003223347e8801f15cd0066003833300460074197801515da3f4400e8007065e008c00a800f15d6000c573821b0c5e2c0400d82410c72405200ac0150032071c00c815d004100660af801d001e) (ReplayFast.packedGroup 2 0x600140038333065e004c0088009000207e40018381001e0acc00582110019002e0038333065e004c008800f00020acc00481f90702002c143800c8027000c00080090f0e4ac2008c0010012000c6d18590801b307c9268bad14f6239460e400b8006000400480bc8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37050 : (runProg 6 (evenMask 217) (s37050,get4 s37050 0) p37050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h80 h84 h93 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37050 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,Z7576,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4977 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1833 36),(R Z5621 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u114 Z2703 114),Z6722,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z261,(R Z4258 u93 93),Z7708,Z261⟩,⟨Z1108,Z5261,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5800,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6831,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4412 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5378 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2225,Z6076,Z2225,Z2225⟩,⟨Z3341,Z6981,Z3341,Z3341⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4632 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5481 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),Z6448,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3644,Z7267,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,Z7603,(R u65 Z29 65)⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨Z1893,Z5710,Z1893,Z1893⟩,⟨(R u62 Z2781 62),Z6753,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4304,Z7778,Z295⟩,⟨(R u7 Z1149 7),(R Z5289 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,Z5844,Z2064,Z2064⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6858,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z473,Z4451,Z473,Z473⟩,⟨(R Z1390 u92 92),Z5400,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2253 36),Z6172,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3425,Z7029,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z691 80),Z4668,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1677 1),(R Z5512 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z6516,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,Z7342,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,Z7621,(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5204 u117 117),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z1949 u46 46),(R Z5743 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2876 u127 127),Z6778,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4338 u109 109),Z7810,(R u71 Z329 71)⟩,⟨Z1197,Z5320,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5922,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6874,Z3071,Z3071⟩⟩,⟨⟨Z519,Z4546,Z519,Z519⟩,⟨Z1450,(R Z5428 u93 93),Z1450,Z1450⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3503,Z7139,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1746 114),(R (R Z5555 u93 93) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2635,Z6604,Z2635,Z2635⟩,⟨Z3756,Z7496,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),Z7662,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R Z5228 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1981 7),(R Z5770 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2910,Z6811,Z2910,Z2910⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4372 u93 93),Z7845,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1242 57),Z5343,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u122 122),Z6008,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3230 63),Z6920,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4591 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1516 62),(R Z5460 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2404 63),Z6376,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4949,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1816 u100 100),Z5599,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2663,Z6673,Z2663,Z2663⟩,⟨Z3809,Z7535,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,Z7581,(R u1 Z17 1)⟩,⟨Z895,Z4989,Z895,Z895⟩,⟨(R u36 Z1837 36),(R Z5627 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2729,Z6726,Z2729,Z2729⟩⟩,⟨⟨Z268,Z4264,Z7725,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z5268,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2024,(R Z5812 u117 117),Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z6835,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1346 28),Z5383,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2237,Z6088,Z2237,Z2237⟩,⟨Z3378,Z6990,Z3378,Z3378⟩⟩,⟨⟨Z658,(R Z4640 u109 109),Z658,Z658⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5486 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2493 80),Z6468,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3654,Z7314,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3966,Z7607,(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z5048,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,(R Z5717 u109 109),Z1898,Z1898⟩,⟨Z2825,Z6758,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4313 u93 93),Z7784,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z5303 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u100 100),Z5850,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6862,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4456 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1395 28),Z5410,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2269,Z6192,Z2269,Z2269⟩,⟨Z3441,Z7044,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4700,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6525,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3715,Z7365,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,Z7625,(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5209,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨Z2881,Z6798,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z333 71),Z4344,Z7823,(R u71 Z333 71)⟩,⟨Z1212,Z5325,Z1212,Z1212⟩,⟨Z2136,Z5950,Z2136,Z2136⟩,⟨Z3105,Z6878,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z529 76),Z4556,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6272,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4928,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u114 Z1758 114),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2644,Z6628,Z2644,Z2644⟩,⟨Z3762,Z7506,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4212,Z7675,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6815,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4386 u93 93),Z7851,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5348 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2188 u122 122),Z6024,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6931,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z602,Z4596,Z602,Z602⟩,⟨Z1553,(R Z5465 u109 109),Z1553,Z1553⟩,⟨(R (R Z2448 u109 109) u127 127),Z6400,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3586,Z7225,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z817 1),Z4956,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1821 36),Z5605,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2671,Z6688,Z2671,Z2671⟩,⟨Z3828,Z7553,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7585,(R u65 Z21 65)⟩,⟨(R u114 Z908 114),Z5019,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1843 36),Z5633,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2738,Z6735,Z2738,Z2738⟩⟩,⟨⟨Z287,(R Z4283 u109 109),Z7730,Z287⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2042 36),(R Z5820 u109 109),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z457,Z4434,Z457,Z457⟩,⟨Z1367,Z5388,Z1367,Z1367⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3386,Z7004,Z3386,Z3386⟩⟩,⟨⟨(R Z677 u46 46),Z4654,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1617 28),Z5492,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2507,Z6484,Z2507,Z2507⟩,⟨Z3668,Z7327,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,Z7613,(R u1 Z37 1)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5194 u93 93),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5723,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u63 Z2836 63),Z6762,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4318,Z7795,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5308 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z5869 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3033 57),Z6866,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z485,Z4463,Z485,Z485⟩,⟨(R u28 Z1401 28),(R Z5418 u93 93),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2275 76),Z6216,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3447,Z7084,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z4712 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6572,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3721,Z7385,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4111,Z7630,(R u65 Z71 65)⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z1965,(R Z5757 u117 117),Z1965,Z1965⟩,⟨Z2888,Z6802,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),(R Z4355 u117 117),Z7828,(R u7 Z338 7)⟩,⟨Z1224,(R (R Z5332 u93 93) u109 109),Z1224,Z1224⟩,⟨(R Z2161 u46 46),Z5968,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6883,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4570,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1471 u61 61),(R Z5439 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2388 126),Z6284,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,Z7182,Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4934,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1777,(R Z5570 u93 93),Z1777,Z1777⟩,⟨Z2649,Z6644,Z2649,Z2649⟩,⟨Z3787,Z7516,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,Z7682,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5239 u109 109),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6820,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4392 u93 93) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z6048,Z2204,Z2204⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨Z615,(R Z4608 u117 117),Z615,Z615⟩,⟨Z1565,Z5470,Z1565,Z1565⟩,⟨(R Z2452 u127 127),Z6420,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3594,Z7233,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R Z4962 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),Z5610,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u20 Z2675 20),Z6704,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3833,Z7562,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7599,(R u65 Z25 65)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨Z1876,Z5645,Z1876,Z1876⟩,⟨(R Z2744 u61 61),Z6742,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z291,Z4295,Z7771,Z291⟩,⟨(R u7 Z1143 7),Z5282,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2048 36),(R (R Z5832 u109 109) u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6854,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4440 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R Z5394 u109 109),Z1384,Z1384⟩,⟨Z2245,Z6136,Z2245,Z2245⟩,⟨Z3413,Z7018,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z682 80),Z4662,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1659,(R Z5503 u117 117),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6504,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3674,Z7334,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,Z7617,(R u1 Z41 1)⟩,⟨(R u20 Z976 20),Z5199,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1927,Z5733,Z1927,Z1927⟩,⟨(R (R Z2872 u117 117) u127 127),Z6772,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,Z7800,(R u71 Z325 71)⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5898,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6870,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4535,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5423 u93 93) u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u76 Z2284 76),Z6240,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3456,Z7123,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4722,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1712,(R Z5544 u93 93),Z1712,Z1712⟩,⟨Z2623,Z6588,Z2623,Z2623⟩,⟨Z3737,Z7490,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,Z7654,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5222 u93 93),Z1044,Z1044⟩,⟨(R Z1974 u118 118),(R Z5763 u109 109),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2899 u64 64),Z6806,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4362,Z7838,(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),(R Z5337 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2169,Z5988,Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z6904,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4582,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u62 Z1509 62),Z5455,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z6356,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3533,Z7206,Z3533,Z3533⟩⟩,⟨⟨(R u80 Z798 80),Z4939,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1808,(R (R Z5581 u93 93) u117 117),Z1808,Z1808⟩,⟨Z2659,Z6660,Z2659,Z2659⟩,⟨Z3803,Z7531,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,Z7701,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,Z5244,Z1100,Z1100⟩,⟨(R u71 Z2012 71),(R Z5794 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z6824,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4405 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),Z5371,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2214,Z6060,Z2214,Z2214⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩,⟨⟨Z624,(R Z4623 u109 109),Z624,Z624⟩,⟨Z1574,Z5476,Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),Z6436,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,Z7262,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z4972 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1829 36),Z5615,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z6717,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩,⟨Z3854,Z7569,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3862,Z7577,(R u1 Z11 1)⟩,⟨Z859,Z4980,Z859,Z859⟩,⟨(R u36 Z1834 36),Z5622,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6723,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z264,(R Z4260 u93 93),Z7713,Z264⟩,⟨Z1114,(R Z5264 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5808,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6832,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4414 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5379,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨Z3372,Z6985,Z3372,Z3372⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4635 u109 109) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5483 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2485,Z6452,Z2485,Z2485⟩,⟨Z3645,Z7275,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z7604,(R u65 Z30 65)⟩,⟨Z961,(R Z5038 u117 117),Z961,Z961⟩,⟨Z1894,(R Z5713 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2786 62),Z6755,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z296,Z4306,Z7780,Z296⟩,⟨(R u71 Z1158 71),(R Z5290 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z5845,Z2070,Z2070⟩,⟨(R u57 Z3020 57),Z6859,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z476,Z4452,Z476,Z476⟩,⟨(R Z1391 u92 92),Z5401,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2254,Z6180,Z2254,Z2254⟩,⟨Z3427,Z7040,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z693 80),(R Z4695 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1678 1),(R (R Z5513 u93 93) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2589 114),Z6520,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3710,Z7362,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4091 u109 109),Z7622,(R u65 Z64 65)⟩,⟨(R u20 Z982 20),Z5205,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1950 u46 46),Z5744,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6793,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4339 u109 109),Z7812,(R u71 Z330 71)⟩,⟨(R u20 Z1200 20),Z5322,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2123 121),Z5926,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u28 Z3081 28),Z6875,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z522 76),Z4548,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1455,(R Z5429 u93 93),Z1455,Z1455⟩,⟨Z2313,Z6260,Z2313,Z2313⟩,⟨Z3505,Z7140,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4923 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1755 114),(R Z5557 u93 93),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2637,Z6612,Z2637,Z2637⟩,⟨Z3758,Z7497,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4202,Z7668,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5230 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z5771,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,Z6812,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z366 71),(R Z4379 u93 93),Z7846,(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5344 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u122 122),Z6012,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3231 63),Z6923,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4592 u109 109),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 Z1518 62),Z5461,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2407 63),Z6380,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,Z7221,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4950,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1817,(R Z5600 u109 109),Z1817,Z1817⟩,⟨Z2664,Z6676,Z2664,Z2664⟩,⟨Z3823,Z7547,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,Z7582,(R u1 Z18 1)⟩,⟨(R u114 Z897 114),Z5007,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1838 36),(R (R Z5628 u109 109) u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2731,Z6727,Z2731,Z2731⟩⟩,⟨⟨Z269,Z4278,Z7727,Z269⟩,⟨(R (R Z1127 u94 94) u118 118),Z5270,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2030,Z5814,Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6837,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,Z4428,Z436,Z436⟩,⟨(R u28 Z1347 28),Z5385,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨Z3382,Z7001,Z3382,Z3382⟩⟩,⟨⟨Z669,(R Z4642 u109 109),Z669,Z669⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨(R u80 Z2495 80),Z6472,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3656,Z7320,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,Z7608,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R Z5052 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1919 u109 109),Z5718,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2826,Z6759,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),(R Z4314 u93 93),Z7787,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5304,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),(R Z5863 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6863,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4458,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5412 u117 117),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2271,Z6200,Z2271,Z2271⟩,⟨Z3443,Z7047,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5518 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6528,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3716,Z7367,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,Z7627,(R u65 Z68 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5211,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1957,(R Z5753 u109 109),Z1957,Z1957⟩,⟨Z2882,Z6799,Z2882,Z2882⟩⟩,⟨⟨Z334,Z4350,Z7824,Z334⟩,⟨Z1217,(R Z5327 u93 93),Z1217,Z1217⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨(R (R Z3118 u122 122) u128 128),Z6879,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4559 u109 109),Z535,Z535⟩,⟨Z1464,(R Z5435 u109 109),Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),Z6276,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7167,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z787 80),Z4930,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1760 u100 100),(R (R Z5563 u93 93) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2645,Z6632,Z2645,Z2645⟩,⟨Z3763,Z7507,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4220,Z7679,Z194⟩,⟨Z1076,Z5236,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6816,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4387 u93 93),Z7852,(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z5349,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6947,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,Z4602,Z605,Z605⟩,⟨Z1554,Z5466,Z1554,Z1554⟩,⟨(R Z2449 u109 109),Z6404,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3589,Z7226,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),Z4957,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1822 36),Z5606,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2672 36),Z6692,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3829,Z7557,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7586,(R u65 Z22 65)⟩,⟨(R u114 Z909 114),(R Z5021 u109 109),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨(R Z2740 u61 61),Z6737,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z288,Z4286,Z7732,Z288⟩,⟨(R u7 Z1137 7),(R Z5277 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2043 36),(R Z5821 u109 109),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2962 121),Z6850,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,Z4435,Z459,Z459⟩,⟨Z1378,(R Z5390 u109 109),Z1378,Z1378⟩,⟨Z2242,Z6120,Z2242,Z2242⟩,⟨Z3388,Z7006,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4655,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5499 u117 117),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u57 Z2518 57),Z6488,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7328,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),Z7614,(R u1 Z38 1)⟩,⟨(R u20 Z973 20),Z5195,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5725 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 Z2839 63),Z6763,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4319,Z7796,(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u100 100),Z5874,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3034 57),Z6867,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z486,Z4464,Z486,Z486⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5420 u93 93),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u76 Z2278 76),Z6220,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3451,Z7101,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z4714 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5537 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6576,Z2613,Z2613⟩,⟨Z3722,Z7387,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,Z4112,Z7632,Z87⟩,⟨Z1032,Z5217,Z1032,Z1032⟩,⟨Z1968,Z5758,Z1968,Z1968⟩,⟨Z2890,Z6803,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z340 7),(R Z4356 u117 117),Z7830,(R u7 Z340 7)⟩,⟨Z1228,(R Z5333 u93 93),Z1228,Z1228⟩,⟨(R Z2162 u46 46),Z5976,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6884,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4571,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1472 u61 61),Z5440,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2390 126),Z6288,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,Z7183,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4935,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1791,(R (R Z5577 u93 93) u117 117),Z1791,Z1791⟩,⟨Z2655,Z6648,Z2655,Z2655⟩,⟨Z3789,Z7517,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),Z7683,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5791 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2935 57),Z6821,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4396 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),Z5368,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2207,Z6052,Z2207,Z2207⟩,⟨Z3323,Z6968,Z3323,Z3323⟩⟩,⟨⟨Z620,Z4614,Z620,Z620⟩,⟨(R u63 Z1566 63),Z5471,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6424,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3595,Z7258,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),Z4963,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1826 36),Z5612,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 (R u20 Z2676 20) 36),Z6708,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩,⟨Z3835,Z7563,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7600,(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R Z5029 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,(R Z5647 u117 117),Z1879,Z1879⟩,⟨(R Z2745 u61 61),Z6743,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,Z4296,Z7772,Z292⟩,⟨(R u7 Z1145 7),Z5283,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,(R (R Z5833 u109 109) u117 117),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6855,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z469 76),Z4443,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1386,(R Z5395 u109 109),Z1386,Z1386⟩,⟨(R u36 Z2247 36),Z6144,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3415,Z7024,Z3415,Z3415⟩⟩,⟨⟨Z683,Z4665,Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5504 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6508,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3675,Z7337,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,Z7618,(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5200 u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1928,(R Z5734 u117 117),Z1928,Z1928⟩,⟨(R (R Z2873 u117 117) u127 127),Z6773,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,Z7801,(R u71 Z326 71)⟩,⟨(R u20 Z1183 20),Z5317,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2095 57),Z5906,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6871,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4536,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5424 u93 93),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u76 Z2287 76),Z6244,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3458,Z7127,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4723,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u36 Z1723 36),(R Z5546 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2629,Z6592,Z2629,Z2629⟩,⟨Z3738,Z7492,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,Z7657,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5224 u93 93),Z1046,Z1046⟩,⟨(R Z1975 u118 118),(R Z5765 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2900 u64 64),Z6807,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4363,Z7840,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1233 u84 84),(R Z5338 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2173,Z5996,Z2173,Z2173⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6905,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4583,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1510 62),(R Z5456 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2396 u109 109),Z6360,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3534,Z7209,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z799 80),Z4942,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1813 u100 100),(R (R Z5582 u93 93) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2660,Z6664,Z2660,Z2660⟩,⟨Z3805,Z7532,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4254,Z7703,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,Z5245,Z1102,Z1102⟩,⟨(R u71 Z2013 71),Z5797,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6825,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4407 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,Z5373,Z1313,Z1313⟩,⟨Z2215,Z6065,Z2215,Z2215⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨Z625,(R Z4624 u109 109),Z625,Z625⟩,⟨Z1584,(R Z5477 u117 117),Z1584,Z1584⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6440,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3613,Z7263,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R Z4974 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1830 36),(R Z5617 u109 109),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u114 Z2693 114),Z6718,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3858,Z7571,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3863,Z7579,(R u1 Z15 1)⟩,⟨Z864,Z4981,Z864,Z864⟩,⟨(R u36 Z1835 36),Z5623,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2722,Z6724,Z2722,Z2722⟩⟩,⟨⟨Z265,Z4262,Z7714,Z265⟩,⟨(R Z1123 u94 94),Z5265,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),Z5809,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6833,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4415 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5380,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2233,Z6081,Z2233,Z2233⟩,⟨Z3373,Z6987,Z3373,Z3373⟩⟩,⟨⟨Z652,(R (R Z4636 u109 109) u117 117),Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5484 u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2487 80),Z6460,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3651,Z7278,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z7605,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5040,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,Z5714,Z1895,Z1895⟩,⟨(R u62 Z2787 62),Z6756,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z297,Z4307,Z7782,Z297⟩,⟨(R u71 Z1161 71),(R Z5294 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,(R Z5847 u117 117),Z2072,Z2072⟩,⟨(R u57 Z3021 57),Z6860,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4453 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1392 u92 92),(R Z5408 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2256 36),Z6184,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3428,Z7041,Z3428,Z3428⟩⟩,⟨⟨(R Z703 u94 94),(R Z4696 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5514 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2590 114),Z6521,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3712,Z7363,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,Z7623,(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5206,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1951,(R Z5747 u117 117),Z1951,Z1951⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),(R Z4340 u109 109),Z7813,(R u71 Z331 71)⟩,⟨Z1206,(R Z5323 u117 117),Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z5934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3091 28),Z6876,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z523 76),Z4554,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1458,Z5432,Z1458,Z1458⟩,⟨(R (R Z2316 u46 46) u61 61),Z6264,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7142,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),Z4924,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R (R Z5559 u93 93) u109 109),Z1756,Z1756⟩,⟨Z2638,Z6616,Z2638,Z2638⟩,⟨Z3759,Z7498,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4203,Z7672,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6813,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),(R Z4380 u93 93),Z7847,(R u71 Z367 71)⟩,⟨(R u57 Z1253 57),Z5345,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2186 u122 122),Z6016,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6926,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4594,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 Z1519 62),Z5462,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2413 63),Z6384,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3581,Z7223,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z808 80),(R Z4952 u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1819 36),Z5603,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2665,Z6680,Z2665,Z2665⟩,⟨Z3826,Z7548,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7583,(R u65 Z19 65)⟩,⟨(R u114 Z899 114),Z5010,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1839 36),(R Z5629 u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2732,Z6729,Z2732,Z2732⟩⟩,⟨⟨Z270,Z4280,Z7728,Z270⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5273 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2031 36),(R Z5818 u109 109),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2959 121),Z6838,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,Z4431,Z440,Z440⟩,⟨(R u28 Z1349 28),(R Z5386 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2239,Z6100,Z2239,Z2239⟩,⟨Z3384,Z7002,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4643 u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u28 Z1607 28),(R Z5490 u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u80 Z2498 80),Z6476,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3663,Z7323,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z4058,Z7610,Z35⟩,⟨Z969,Z5054,Z969,Z969⟩,⟨(R Z1920 u117 117),Z5720,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2827 63),Z6760,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4315 u93 93),Z7790,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z5305,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u100 100),(R Z5864 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6864,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z482 76),Z4459,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1398 28),(R Z5413 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2272 76),Z6208,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3445,Z7062,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5519 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6529,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3718,Z7377,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4107 u117 117),Z7628,(R u65 Z69 65)⟩,⟨(R u20 Z989 20),Z5213,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1961,Z5754,Z1961,Z1961⟩,⟨Z2884,Z6800,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z335 7),Z4352,Z7825,(R u7 Z335 7)⟩,⟨Z1222,(R Z5329 u93 93),Z1222,Z1222⟩,⟨(R Z2157 u46 46),Z5960,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6880,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z538,Z4562,Z538,Z538⟩,⟨(R Z1469 u61 61),Z5436,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2321 u61 61),Z6280,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7176,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z788 80),Z4932,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1765,(R (R Z5564 u93 93) u109 109),Z1765,Z1765⟩,⟨Z2646,Z6636,Z2646,Z2646⟩,⟨Z3784,Z7508,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4224 u109 109),Z7680,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5783 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6817,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z387,(R Z4388 u93 93),Z387,Z387⟩,⟨(R u121 Z1271 121),Z5350,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6036,Z2196,Z2196⟩,⟨Z3319,Z6954,Z3319,Z3319⟩⟩,⟨⟨Z606,Z4603,Z606,Z606⟩,⟨(R u63 Z1557 63),Z5468,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6408,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3591,Z7229,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z828 1),Z4959,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1823 36),Z5608,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u20 Z2673 20),Z6696,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3830,Z7558,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7587,(R u65 Z23 65)⟩,⟨(R u114 Z910 114),Z5022,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1873,Z5636,Z1873,Z1873⟩,⟨(R Z2741 u61 61),Z6740,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z289,Z4288,Z7769,Z289⟩,⟨(R u7 Z1139 7),Z5278,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5828 u109 109) u117 117),Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6851,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4437 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1379,(R Z5392 u109 109),Z1379,Z1379⟩,⟨Z2243,Z6124,Z2243,Z2243⟩,⟨Z3390,Z7007,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z679 80),Z4656,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),Z5500,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2521 57),Z6492,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3671,Z7329,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,Z7615,(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z5197,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R Z5729 u109 109),Z1924,Z1924⟩,⟨Z2857,Z6766,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),Z4320,Z7798,(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5313 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5878,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6868,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,(R Z4523 u109 109),Z491,Z491⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z5421 u93 93),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2280,Z6224,Z2280,Z2280⟩,⟨Z3452,Z7105,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4715 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6580,Z2619,Z2619⟩,⟨Z3733,Z7392,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,Z7634,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z5219,Z1038,Z1038⟩,⟨(R Z1971 u118 118),Z5759,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2894,Z6804,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z341 7),Z4358,Z7831,(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z5335 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2163,Z5980,Z2163,Z2163⟩,⟨(R u62 Z3192 62),Z6895,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4575 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1504 62),Z5441,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3530,Z7185,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4937,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1803,(R Z5578 u93 93),Z1803,Z1803⟩,⟨Z2656,Z6652,Z2656,Z2656⟩,⟨Z3791,Z7518,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4244,Z7685,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2936 57),Z6822,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4403 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,(R Z5369 u117 117),Z1288,Z1288⟩,⟨Z2210,Z6056,Z2210,Z2210⟩,⟨Z3324,Z6969,Z3324,Z3324⟩⟩,⟨⟨Z621,Z4615,Z621,Z621⟩,⟨(R u63 Z1568 63),(R Z5473 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3596,Z7259,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1827 36),(R Z5613 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2683 36),Z6712,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3837,Z7564,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7601,(R u65 Z27 65)⟩,⟨Z943,(R Z5031 u109 109),Z943,Z943⟩,⟨Z1885,(R Z5648 u117 117),Z1885,Z1885⟩,⟨(R u62 Z2774 62),Z6750,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z293,(R Z4298 u117 117),Z7775,Z293⟩,⟨(R u7 Z1146 7),(R Z5287 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R Z5835 u109 109),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6856,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4444,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1388 u92 92),Z5398,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2248,Z6160,Z2248,Z2248⟩,⟨Z3422,Z7026,Z3422,Z3422⟩⟩,⟨⟨Z687,Z4666,Z687,Z687⟩,⟨(R u1 Z1666 1),Z5506,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6512,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3689,Z7339,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,Z7619,(R u1 Z43 1)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5201,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1945 u46 46),Z5735,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2874 u117 117),Z6774,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4334,Z7808,(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),Z5318,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2112 121),Z5910,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6872,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4540 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5426 u93 93),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R Z2289 u100 100),Z6245,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3500,Z7137,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),Z4724,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z5549 u93 93),Z1743,Z1743⟩,⟨Z2632,Z6596,Z2632,Z2632⟩,⟨Z3739,Z7494,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,Z7658,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z5226 u93 93),Z1047,Z1047⟩,⟨(R Z1976 u118 118),(R Z5766 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2902 u64 64),Z6809,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,Z7843,(R u71 Z363 71)⟩,⟨(R Z1234 u84 84),Z5341,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2177,Z6000,Z2177,Z2177⟩,⟨(R u63 Z3228 63),Z6911,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4584,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u62 Z1513 62),Z5457,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,⟨Z3550,Z7216,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z800 80),Z4945,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1814 u100 100),(R Z5584 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,Z6668,Z2661,Z2661⟩,⟨Z3806,Z7533,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z247,Z4255,Z7705,Z247⟩,⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5798 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6827,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4408 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5375,Z1322,Z1322⟩,⟨Z2220,Z6068,Z2220,Z2220⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩,⟨⟨(R Z646 u93 93),(R Z4630 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,Z5478,Z1585,Z1585⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6444,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3619,Z7264,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4975 u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1831 36),Z5618,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u114 Z2694 114),Z6719,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3859,Z7572,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,Z7580,(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R Z4983 u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u36 Z1836 36),(R Z5625 u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2723,Z6725,Z2723,Z2723⟩⟩,⟨⟨Z267,Z4263,Z7723,Z267⟩,⟨(R (R Z1124 u94 94) u118 118),Z5266,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R Z5811 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6834,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4416 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5382 u109 109),Z1341,Z1341⟩,⟨Z2236,Z6084,Z2236,Z2236⟩,⟨Z3375,Z6988,Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4639 u109 109),Z657,Z657⟩,⟨(R Z1604 u127 127),(R Z5485 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2489 80),Z6464,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3653,Z7287,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3914,Z7606,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5047 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6757,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4308,Z7783,Z298⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,(R Z5848 u117 117),Z2076,Z2076⟩,⟨(R u57 Z3022 57),Z6861,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4455 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1393,Z5409,Z1393,Z1393⟩,⟨(R u36 Z2259 36),Z6188,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩,⟨⟨Z705,Z4699,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5516 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),Z6524,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3713,Z7364,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,Z7624,(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z5208 u93 93),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1952,(R Z5748 u117 117),Z1952,Z1952⟩,⟨Z2879,Z6795,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z332 71),Z4342,Z7822,(R u71 Z332 71)⟩,⟨Z1210,Z5324,Z1210,Z1210⟩,⟨(R Z2131 u109 109),Z5942,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3092 u64 64),Z6877,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4555,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1459,Z5433,Z1459,Z1459⟩,⟨(R (R Z2318 u46 46) u61 61),Z6268,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7145,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1757 114),(R (R Z5561 u93 93) u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2643,Z6620,Z2643,Z2643⟩,⟨Z3760,Z7499,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4204,Z7674,(R u36 (R u20 Z160 20) 36)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5232 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5779 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,Z6814,Z2923,Z2923⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4383 u93 93),Z7849,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1254 57),Z5347,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2187 u122 122),Z6020,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6929,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4595,Z599,Z599⟩,⟨(R u62 Z1520 62),Z5464,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2432,Z6392,Z2432,Z2432⟩,⟨Z3582,Z7224,Z3582,Z3582⟩⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R u36 Z1820 36),(R Z5604 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2666,Z6684,Z2666,Z2666⟩,⟨Z3827,Z7552,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7584,(R u65 Z20 65)⟩,⟨Z907,Z5016,Z907,Z907⟩,⟨(R u36 Z1842 36),(R Z5630 u109 109),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2735,Z6734,Z2735,Z2735⟩⟩,⟨⟨Z271,(R Z4282 u109 109),Z7729,Z271⟩,⟨Z1129,Z5274,Z1129,Z1129⟩,⟨(R u36 Z2041 36),(R (R Z5819 u109 109) u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2960 121),Z6848,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,Z4432,Z446,Z446⟩,⟨Z1358,Z5387,Z1358,Z1358⟩,⟨Z2240,Z6104,Z2240,Z2240⟩,⟨Z3385,Z7003,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4644 u109 109),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u28 Z1611 28),Z5491,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2501 u128 128),Z6480,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3666,Z7326,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,Z7612,(R u1 Z36 1)⟩,⟨(R u20 Z971 20),Z5193,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5722,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 Z2830 63),Z6761,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4316 u93 93),Z7792,(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5307 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,Z5866,Z2080,Z2080⟩,⟨(R u57 Z3032 57),Z6865,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z483,Z4462,Z483,Z483⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5415,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2274,Z6212,Z2274,Z2274⟩,⟨Z3446,Z7067,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5533 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6532,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3719,Z7384,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u117 117),Z7629,(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5214 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨Z2885,Z6801,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),(R Z4354 u117 117),Z7827,(R u7 Z337 7)⟩,⟨Z1223,(R Z5331 u93 93),Z1223,Z1223⟩,⟨(R Z2159 u46 46),Z5964,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6881,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z545,Z4564,Z545,Z545⟩,⟨(R Z1470 u61 61),Z5438,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2386 126),Z6281,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z7179,Z3525,Z3525⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4933 u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u36 Z1773 36),(R Z5567 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2647,Z6640,Z2647,Z2647⟩,⟨Z3786,Z7515,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,Z7681,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,Z5238,Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R Z5784 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u128 128),Z6818,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4391 u93 93) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5364,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6040,Z2198,Z2198⟩,⟨Z3320,Z6955,Z3320,Z3320⟩⟩,⟨⟨Z609,(R Z4607 u117 117),Z609,Z609⟩,⟨(R u63 Z1560 63),(R Z5469 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6416,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3593,Z7232,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z830 1),Z4961,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1824 36),(R Z5609 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2674 36),Z6700,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3831,Z7561,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z7598,(R u65 Z24 65)⟩,⟨(R Z911 u84 84),Z5024,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1874,Z5644,Z1874,Z1874⟩,⟨(R Z2743 u61 61),Z6741,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z290,Z4294,Z7770,Z290⟩,⟨(R u7 Z1141 7),(R Z5281 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2047 36),(R Z5829 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6852,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4439 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,(R (R Z5393 u109 109) u117 117),Z1381,Z1381⟩,⟨(R u36 Z2244 36),Z6128,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3412,Z7016,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z680 80),(R Z4660 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5501,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2522 57),Z6500,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3672,Z7330,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,Z7616,(R u1 Z40 1)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5198,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1925,(R Z5730 u109 109),Z1925,Z1925⟩,⟨Z2858,Z6770,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z324 71),Z4328,Z7799,(R u71 Z324 71)⟩,⟨Z1177,Z5314,Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z5890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z6869,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,(R Z4524 u109 109),Z493,Z493⟩,⟨(R u28 Z1407 28),(R Z5422 u93 93),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2281 76),Z6232,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3454,Z7119,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4716 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1706,(R Z5540 u93 93),Z1706,Z1706⟩,⟨Z2620,Z6584,Z2620,Z2620⟩,⟨Z3735,Z7394,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,Z7639,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z5220,Z1041,Z1041⟩,⟨(R Z1973 u118 118),(R Z5761 u109 109),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2897,Z6805,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4360,Z7834,(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),(R (R Z5336 u93 93) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2167,Z5984,Z2167,Z2167⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6901,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4579,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 Z1507 62),Z5454,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2393 126),Z6352,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,Z7202,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4938 u93 93),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1805,(R Z5579 u93 93),Z1805,Z1805⟩,⟨Z2658,Z6656,Z2658,Z2658⟩,⟨Z3801,Z7520,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,Z7697,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1098,(R Z5243 u117 117),Z1098,Z1098⟩,⟨(R u71 Z2010 71),(R Z5793 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z6823,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4404 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1291 28),Z5370,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2212,Z6057,Z2212,Z2212⟩,⟨Z3325,Z6973,Z3325,Z3325⟩⟩,⟨⟨Z623,Z4616,Z623,Z623⟩,⟨(R u63 Z1569 63),Z5474,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2459,Z6432,Z2459,Z2459⟩,⟨Z3608,Z7261,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),(R Z4966 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1828 36),Z5614,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z6714,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩,⟨Z3839,Z7567,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,Z7602,(R u65 Z28 65)⟩,⟨Z954,(R Z5033 u109 109),Z954,Z954⟩,⟨Z1888,Z5650,Z1888,Z1888⟩,⟨(R u62 Z2780 62),Z6751,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R Z4300 u117 117),Z7777,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,(R Z5843 u117 117),Z2059,Z2059⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨Z472,Z4450,Z472,Z472⟩,⟨(R Z1389 u92 92),(R Z5399 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2250 36),Z6168,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3424,Z7027,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z689 80),Z4667,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),(R Z5511 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6513,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7340,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4087,Z7620,(R u65 Z62 65)⟩,⟨(R u20 Z980 20),Z5203,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1948 u46 46),Z5736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6775,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4336,Z7809,(R u71 Z328 71)⟩,⟨(R u20 Z1195 20),(R Z5319 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2117 121),Z5918,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z6873,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4544,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1449,(R (R Z5427 u93 93) u117 117),Z1449,Z1449⟩,⟨Z2306,Z6248,Z2306,Z2306⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1744 114),(R (R Z5551 u93 93) u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2634,Z6600,Z2634,Z2634⟩,⟨Z3741,Z7495,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4197 u93 93),Z7659,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5227 u93 93) u109 109),Z1049,Z1049⟩,⟨Z1977,Z5769,Z1977,Z1977⟩,⟨(R Z2904 u64 64),Z6810,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4371 u93 93),Z7844,(R u71 Z364 71)⟩,⟨Z1235,Z5342,Z1235,Z1235⟩,⟨Z2180,Z6004,Z2180,Z2180⟩,⟨(R u63 Z3229 63),Z6914,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4590 u109 109),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 Z1515 62),Z5459,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2402,Z6372,Z2402,Z2402⟩,⟨Z3566,Z7218,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4948 u117 117),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1815 u100 100),Z5598,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2662,Z6672,Z2662,Z2662⟩,⟨Z3808,Z7534,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z259,Z4256,Z7707,Z259⟩,⟨Z1105,(R Z5260 u109 109),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5799,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6830,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4411 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5377,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z6073,Z2222,Z2222⟩,⟨Z3337,Z6979,Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4631 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1600 u93 93),Z5479,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6445,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3620,Z7265,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z4976 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1832 36),Z5620,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2697,Z6720,Z2697,Z2697⟩,⟨Z3860,Z7573,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37050 ok37050)
