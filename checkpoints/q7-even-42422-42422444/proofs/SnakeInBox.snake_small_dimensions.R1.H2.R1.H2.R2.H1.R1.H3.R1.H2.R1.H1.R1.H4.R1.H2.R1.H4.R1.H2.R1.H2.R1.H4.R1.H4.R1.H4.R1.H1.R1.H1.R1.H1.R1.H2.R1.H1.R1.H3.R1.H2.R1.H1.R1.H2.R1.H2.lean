import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s18311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864776895999770652) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 122058139828318) (lf 819750800901554310) (lf 819750800901554310)) (lf 14161600663) (lf 3211601)) (node (node (lf 80999653353768227677749252) (lf 11543412780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 483379) (lf 6051207677487115059220) (lf 483379) (lf 483379)) (lf 59930162274341) (lf 9060286488)) (node (node (lf 46731190542357) (lf 8412634137495366893632) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197744825) (lf 891813892295540772) (lf 141300197744825) (lf 141300197744825)) (lf 974947) (lf 475147)) (node (node (lf 6375596059) (lf 720657313366802452) (lf 6375596059) (lf 6375596059)) (lf 42336231399437) (lf 3408153) (lf 3892641816))) (node (node (node (lf 1335431) (lf 1144000075715477532) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 6124985642184786214924) (lf 1417261) (lf 1417261)) (lf 990912328639266970) (lf 3211615)) (node (node (lf 1187979) (lf 7527136373262611120182) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 7674584206371291693076) (lf 101717107957927) (lf 101717107957927)) (lf 61029942616103) (lf 85767544340491)) (node (node (lf 12282224791) (lf 13690830920) (lf 12282224791) (lf 12282224791)) (node (lf 14161584323) (lf 828759099868315690) (lf 14161584323) (lf 14161584323)) (lf 2105529) (lf 589831)) (node (node (lf 35736342749213) (lf 1044917586049695766) (lf 35736342749213) (lf 35736342749213)) (lf 5436465227) (lf 3211559) (lf 4832313368))) (node (node (node (lf 13221568645) (lf 981884780365135912) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 6272586616372495335436) (lf 3288719399) (lf 3288719399)) (lf 1826911) (lf 3285391)) (node (node (lf 2214731789) (lf 12214599734) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 6272613645666841002010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1044962122311188646) (lf 126453166161960)) (node (node (lf 981871590655615114) (lf 139651667968076) (lf 981871590655615114) (lf 981871590655615114)) (lf 112163408068740) (lf 140203773386943) (lf 119853210615819)) (node (node (lf 2617548835) (lf 792723703497883684) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 3473717) (lf 126450682986520))) (node (node (node (lf 79174032212100) (lf 786472) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 828755799320117260) (lf 16040452263) (lf 16040452263)) (lf 1585320401457348640) (lf 3359103)) (node (node (lf 1543675923) (lf 13690830906) (lf 1543675923) (lf 1543675923)) (node (lf 96114251522628260181950494) (lf 7453376403172240179226) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15973564586) (lf 100064618512438)) (node (node (lf 103914654638221) (lf 101165002874900) (lf 103914654638221) (lf 103914654638221)) (lf 1477237857751474244) (lf 3195149) (lf 15435874315)) (node (node (lf 6778363941) (lf 1071947979906990118) (lf 6778363941) (lf 6778363941)) (lf 1794259) (lf 3440961) (lf 85767544438812)))) (node (node (node (node (lf 286731) (lf 105563585773596) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 891820487486259268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232909840411) (lf 3342673)) (node (node (lf 95118293082253) (lf 125355869110316) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 828747003763834900) (lf 12282388627) (lf 12282388627)) (lf 13134568224772871192612) (lf 119852807421963)) (node (node (lf 85771907383428) (lf 1144019866924777536) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288670369) (lf 8560181053094384680996) (lf 106115288670369) (lf 106115288670369)) (lf 811091) (lf 105559559241739)) (node (node (lf 10805829787) (lf 101165002981396) (lf 10805829787) (lf 10805829787)) (lf 100344237589254090412032012) (lf 3277083) (lf 6442778648))) (node (node (node (lf 1597579) (lf 10469769244) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 7010429357724455305228) (lf 26941055082509) (lf 26941055082509)) (lf 6241869909) (lf 3342687)) (node (node (lf 1695889) (lf 8486367065097252634678) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 828759098391920660) (lf 105015642841255) (lf 105015642841255)) (lf 108203214782563847118569510) (lf 10469212171)) (node (node (lf 1261025489527685140) (lf 786504) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235342531) (lf 936849889374634032) (lf 15235342531) (lf 15235342531)) (lf 1007707) (lf 112155823800331)) (node (node (lf 53330676293661) (lf 101165405634586) (lf 53330676293661) (lf 53330676293661)) (lf 5302214727) (lf 3326247) (lf 475160))) (node (node (node (lf 11074183301) (lf 475176) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 7305604284502109274124) (lf 4228243499) (lf 4228243499)) (lf 105785658228184424664121374) (lf 3359091)) (node (node (lf 5436088337) (lf 9371981917422762115126) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 7453223280784909303834) (lf 12953559213) (lf 12953559213)) (lf 57731273498697) (lf 1138728)) (node (node (lf 18143888236565) (lf 139646433230932) (lf 18143888236565) (lf 18143888236565)) (lf 125358017388676) (lf 2105599) (lf 14630871130)) (node (node (lf 11476967587) (lf 936838891574001700) (lf 11476967587) (lf 11476967587)) (lf 1712209) (lf 3424567) (lf 1026940568519524376))) (node (node (node (lf 9664798854) (lf 819749694074175532) (lf 9664798854) (lf 9664798854)) (node (lf 35737416605737) (lf 828759097855049740) (lf 35737416605737) (lf 35737416605737)) (lf 6913040483) (lf 3506559)) (node (node (lf 12013707411) (lf 139646433132602) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 828752502127362080) (lf 864796144030826654) (lf 864796144030826654)) (lf 7315497005) (lf 1026920779659116598)) (node (node (lf 6936696433977169445004) (lf 693631317556019212) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12175256455500754599946) (lf 3326221) (lf 85764591550488)) (node (node (lf 125355869642914) (lf 882798994580340778) (lf 125355869642914) (lf 125355869642914)) (lf 14698569875) (lf 3162439) (lf 774704903452196892)))) (node (node (node (node (lf 548899) (lf 918820091528314908) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 1071964472581406788) (lf 57727649128485) (lf 57727649128485)) (lf 104576584816600607743361050) (lf 3490133)) (node (node (lf 112710479093893) (lf 918834384642457654) (lf 112710479093893) (lf 112710479093893)) (node (lf 169328146415636) (lf 828750302298767380) (lf 169328146415636) (lf 169328146415636)) (lf 128108474179749) (lf 196619)) (node (node (lf 85771907383428) (lf 1035933474257371200) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545760) (lf 855785095410728998) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1859795) (lf 12885426187)) (node (node (lf 10671579287) (lf 693636815114158102) (lf 10671579287) (lf 10671579287)) (lf 112713566560397) (lf 3391773) (lf 94563637493784))) (node (node (node (lf 7158066364012550996100) (lf 139648446742556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 7674512144379207122956) (lf 95119232770189) (lf 95119232770189)) (lf 6510321693) (lf 3514795)) (node (node (lf 1302663) (lf 112162400469046) (lf 1302663) (lf 1302663)) (node (lf 855785096552530086) (lf 936849887495585812) (lf 855785096552530086) (lf 855785096552530086)) (lf 131407277777063) (lf 105562444922920)) (node (node (lf 85231410240267290920763402) (lf 112156629172300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 909834889216999492) (lf 46734412161093) (lf 46734412161093)) (lf 2105565) (lf 1144026463994478603)) (node (node (lf 106113677910173) (lf 747685508200841248) (lf 106113677910173) (lf 106113677910173)) (lf 7449731143) (lf 3309867) (lf 12885426200))) (node (node (node (lf 1105927) (lf 589864) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 6051252709085342334988) (lf 11879702699) (lf 11879702699)) (lf 17114587355) (lf 3219847)) (node (node (lf 11879456909) (lf 105559559241786) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 7674611231267590848538) (lf 1564735) (lf 1564735)) (lf 15638257893) (lf 864785690750451723)) (node (node (lf 10478164982626875818004) (lf 14630518874) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12027736546106405347334) (lf 3252619) (lf 139646433230859)) (node (node (lf 12013854883) (lf 101166210940966) (lf 12013854883) (lf 12013854883)) (lf 12396644407632502292496) (lf 3506491) (lf 126450683084824))) (node (node (node (lf 221195) (lf 9371765739143089799212) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 936849886958714892) (lf 106114751766673) (lf 106114751766673)) (lf 1876195) (lf 85771235328024)) (node (node (lf 14161207443) (lf 786490) (lf 14161207443) (lf 14161207443)) (node (lf 1144019320927797406) (lf 8560036935707285307424) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1648386740299874350) (lf 112155286781963)) (node (node (lf 8117414155484147122316) (lf 765688911594078220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13758980291) (lf 3293455) (lf 864776894657298456)) (node (node (lf 125355869642884) (lf 936845488643768368) (lf 125355869642884) (lf 125355869642884)) (lf 1531274456545656852) (lf 3293511) (lf 819740900531290140)))) (node (node (node (node (lf 1204357) (lf 85768350105628) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 5534689831825006821388) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 120410684874907) (lf 3440987)) (node (node (lf 385035) (lf 1035927976698921014) (lf 385035) (lf 385035)) (node (lf 11437512784544503578662) (lf 828752501322055700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 125909249589412) (lf 819740903416971292)) (node (node (lf 84022336846697872777953286) (lf 9371972915721065496640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 936849888703545382) (lf 5033730115) (lf 5033730115)) (lf 8523800679) (lf 9060483144)) (node (node (lf 14966579351) (lf 882787999464062998) (lf 14966579351) (lf 14966579351)) (lf 990906280989769868) (lf 3178785) (lf 864791188308672536))) (node (node (node (lf 4630814725) (lf 94563637493800) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 6272568601973985820684) (lf 846771849111306380) (lf 846771849111306380)) (lf 14832853197) (lf 3457381)) (node (node (lf 1695903) (lf 12214501430) (lf 1695903) (lf 1695903)) (node (lf 855784546461073558) (lf 855785094336987158) (lf 855784546461073558) (lf 855784546461073558)) (lf 127008828350631) (lf 9328820264)) (node (node (lf 120407194837147) (lf 13690994764) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021381) (lf 999913478834339920) (lf 55531042021381) (lf 55531042021381)) (lf 2089087) (lf 125351037141003)) (node (node (lf 864779649745649808) (lf 891800696276959264) (lf 864779649745649808) (lf 864779649745649808)) (lf 14966989007) (lf 3326257) (lf 13690830872))) (node (node (node (lf 1122439) (lf 688168) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 7453205258689818394636) (lf 11745452199) (lf 11745452199)) (lf 17114587295) (lf 3441021)) (node (node (lf 14026940553) (lf 119852807815226) (lf 14026940553) (lf 14026940553)) (node (lf 34638576148527) (lf 909828290133966874) (lf 34638576148527) (lf 34638576148527)) (lf 16040681643) (lf 1144008871808172043)) (node (node (lf 88521223397517) (lf 15301640288) (lf 88521223397517) (lf 88521223397517)) (lf 44535120453701) (lf 3449251) (lf 15301959780)) (node (node (lf 1351717) (lf 909818393321357350) (lf 1351717) (lf 1351717)) (lf 114912791199888) (lf 3309887) (lf 15435874328))) (node (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 105564995960976) (lf 7674755338759085572108) (lf 105564995960976) (lf 105564995960976)) (lf 1859779) (lf 100064886702104)) (node (node (lf 1220629) (lf 15435874362) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 828753601907441700) (lf 175926223028256) (lf 175926223028256)) (lf 17114718415) (lf 9328918586)) (node (node (lf 4228128799) (lf 936825697434468364) (lf 4228128799) (lf 4228128799)) (lf 8043708269824413548682) (lf 3227927) (lf 1035913683047514136)) (node (node (lf 88858040197222780681601030) (lf 107764488667204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1827015) (lf 3195211) (lf 85767544586268))))) (node (node (node (node (node (lf 155653) (lf 8043645193033766928412) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 127555697967208) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14966907031) (lf 3244369)) (node (node (lf 81000833945388945089052676) (lf 119858310889516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417811) (lf 6051225691885624573972) (lf 417811) (lf 417811)) (lf 13134568226422340206660) (lf 9328721944)) (node (node (lf 5704458261) (lf 9371864829330008408128) (lf 5704458261) (lf 5704458261)) (node (lf 106115557171377) (lf 936849888569327652) (lf 106115557171377) (lf 106115557171377)) (lf 974899) (lf 139646432919563)) (node (node (lf 4228112407) (lf 738671711876317204) (lf 4228112407) (lf 4228112407)) (lf 59928820162629) (lf 3490073) (lf 105557411561496))) (node (node (node (lf 1597575) (lf 981870487116922908) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 6272559594774731063308) (lf 26941055131685) (lf 26941055131685)) (lf 999919527894007962) (lf 3244383)) (node (node (lf 1187975) (lf 864791189650931766) (lf 1187975) (lf 1187975)) (node (lf 101717107957911) (lf 8560027921910960783380) (lf 101717107957911) (lf 101717107957911)) (lf 57731273252903) (lf 85771235786780)) (node (node (lf 819742003734659206) (lf 688200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 855785096081817648) (lf 15235326147) (lf 15235326147)) (lf 1908921) (lf 589835)) (node (node (lf 53330676293663) (lf 738675010411200538) (lf 53330676293663) (lf 53330676293663)) (lf 5436465223) (lf 3227943) (lf 119852807700504))) (node (node (node (lf 10000375941) (lf 1026920777309929512) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 828747003226963980) (lf 4228259887) (lf 4228259887)) (lf 69825498701915) (lf 3309935)) (node (node (lf 3288473613) (lf 1144014369366736950) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 828750302701420570) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1071984270166769830) (lf 327687)) (node (node (lf 981870491076804746) (lf 119853210615892) (lf 981870491076804746) (lf 981870491076804746)) (lf 1026932878448541828) (lf 140754603065566) (lf 119856096346202)) (node (node (lf 2885984291) (lf 101166076723236) (lf 2885984291) (lf 2885984291)) (lf 14966972615) (lf 3506485) (lf 688152))) (node (node (node (lf 79174032212100) (lf 15301640232) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 7010528436916257636364) (lf 16040583343) (lf 16040583343)) (lf 12986944728738600452128) (lf 3383707)) (node (node (lf 1812127763) (lf 1144026463994478650) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117047) (lf 8560199061995336056858) (lf 140200686117047) (lf 140200686117047)) (lf 15168258218) (lf 100064886947894)) (node (node (lf 121506840682637) (lf 1044925281758674980) (lf 121506840682637) (lf 121506840682637)) (lf 1663051) (lf 3244301) (lf 15436177510)) (node (node (lf 125905692565667) (lf 792727002032767018) (lf 125905692565667) (lf 125905692565667)) (lf 1728707) (lf 3506497) (lf 85768349745180)))) (node (node (node (node (lf 548875) (lf 9371810766343270563868) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 909834885995774020) (lf 26940786663461) (lf 26940786663461)) (lf 104576584825608357357961290) (lf 3375445)) (node (node (lf 112710479126669) (lf 126455380754476) (lf 112710479126669) (lf 112710479126669)) (node (lf 100067571941522) (lf 7010456383720266088468) (lf 100067571941522) (lf 100067571941522)) (lf 128108474425541) (lf 119856096296984)) (node (node (lf 85771907383428) (lf 981890278326222912) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695665) (lf 8560226089090658467876) (lf 141300197695665) (lf 141300197695665)) (lf 811059) (lf 1026926274868150283)) (node (node (lf 10805829783) (lf 855765302188163092) (lf 10805829783) (lf 10805829783)) (lf 114912724082885) (lf 3293467) (lf 125351036780568))) (node (node (node (lf 1335443) (lf 1144000075715575836) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 7231790286609372577804) (lf 97318390292645) (lf 97318390292645)) (lf 6241869853) (lf 3408225)) (node (node (lf 1302667) (lf 105565330604086) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 855785094202769428) (lf 105015642841239) (lf 105015642841239)) (lf 128108608643271) (lf 94567328481320)) (node (node (lf 153933775577108) (lf 15301640264) (lf 153933775577108) (lf 153933775577108)) (node (lf 14161633475) (lf 1044936280431722544) (lf 14161633475) (lf 14161633475)) (lf 1007675) (lf 112159514853452)) (node (node (lf 53330676293657) (lf 909811796251590682) (lf 53330676293657) (lf 53330676293657)) (lf 6375989323) (lf 3457321) (lf 139646432919576))) (node (node (node (lf 13221666949) (lf 105559559241768) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 7453178237092054122508) (lf 4228243495) (lf 4228243495)) (lf 12913288357932668928030) (lf 3252619)) (node (node (lf 5436219409) (lf 105557948629050) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 828753601236353050) (lf 12953559197) (lf 12953559197)) (lf 57731273498665) (lf 139646432772107)) (node (node (lf 18143888236557) (lf 15301640276) (lf 18143888236557) (lf 18143888236557)) (lf 12027628456416746422278) (lf 17249067201) (lf 1144034160575987723)) (node (node (lf 12013838499) (lf 1044925282631090212) (lf 12013838499) (lf 12013838499)) (lf 53331750395977) (lf 3359035) (lf 1035947767908483096))) (node (node (node (lf 9664798852) (lf 7084369473998944649260) (lf 9664798852) (lf 9664798852)) (node (lf 11215841098488869093392) (lf 882806691430170636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6913024067) (lf 3539327)) (node (node (lf 14161191059) (lf 1026940568519524410) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656622) (lf 8560027928508030550048) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1957999) (lf 12214919222)) (node (node (lf 8117288054694580748428) (lf 720652915320291340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 120410416455883) (lf 3162383) (lf 774704900767711256)) (node (node (lf 1026915284114751620) (lf 101166882029616) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1531274456545771588) (lf 3211591) (lf 8412490002516081475612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820092333621276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667527872548) (lf 936857583271673926) (lf 1333122667527872548) (lf 1333122667527872548)) (lf 122610245066955) (lf 3539285)) (node (node (lf 112711552966797) (lf 100061195747382) (lf 112711552966797) (lf 112711552966797)) (node (lf 20669825044) (lf 7010483405318030360596) (lf 20669825044) (lf 20669825044)) (lf 127558718603460) (lf 139646432641035)) (node (node (lf 10470203524) (lf 12885688384) (lf 10470203524) (lf 10470203524)) (node (lf 9445602263833815416992) (lf 882806693175001126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859763) (lf 1144019866924613643)) (node (node (lf 12819095707) (lf 747680010642702358) (lf 12819095707) (lf 12819095707)) (lf 114912724033677) (lf 3440925) (lf 1026915279751708696))) (node (node (node (lf 1409392645) (lf 819749693805658152) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123812) (lf 8191020978444014092300) (lf 846773498580123812) (lf 846773498580123812)) (lf 6241820749) (lf 3539297)) (node (node (lf 1433735) (lf 9371864823832450269238) (lf 1433735) (lf 1433735)) (node (lf 855785096552530070) (lf 7010456384819777716246) (lf 855785096552530070) (lf 855785096552530070)) (lf 128108608413863) (lf 9060286504)) (node (node (lf 85232590831888008332066826) (lf 13690896460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 936856486981271620) (lf 55530505183301) (lf 55530505183301)) (lf 2105533) (lf 119852807913483)) (node (node (lf 106113677893777) (lf 792721504474628128) (lf 106113677893777) (lf 106113677893777)) (lf 7449862223) (lf 3178801) (lf 1144019866924613656))) (node (node (node (lf 188423) (lf 1026932871938015272) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 6272613637970259607564) (lf 11879702695) (lf 11879702695)) (lf 14967070879) (lf 3375485)) (node (node (lf 14026940557) (lf 1026926274868150330) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 8191120065332397817882) (lf 35738356244535) (lf 35738356244535)) (lf 15638249700) (lf 94567328809004)) (node (node (lf 10478164982626875817996) (lf 125358956118106) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12027736546106338197510) (lf 3260675) (lf 139647305891936)) (node (node (lf 15235080355) (lf 855775197792813094) (lf 15235080355) (lf 15235080355)) (lf 12396644407632502259728) (lf 3522875) (lf 786456))) (node (node (node (lf 352267) (lf 864785690750566444) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 1071957875780075532) (lf 864788446912544912) (lf 864788446912544912)) (lf 15369789635) (lf 9328459800)) (node (node (lf 12013756563) (lf 139646433230906) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 8560081971703559094304) (lf 1581121) (lf 1581121)) (lf 17114718439) (lf 5637619723)) (node (node (lf 8117414157133615890572) (lf 792710509358350348) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14698520779) (lf 3326223) (lf 85766739034136)) (node (node (lf 30239321546787) (lf 1044931879700856880) (lf 30239321546787) (lf 30239321546787)) (lf 1827027) (lf 3342663) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 1026906483659014172) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 5682263784414951669772) (lf 11745468587) (lf 11745468587)) (lf 999920078253867210) (lf 3490139)) (node (node (lf 647179) (lf 12214288438) (lf 647179) (lf 647179)) (node (lf 11437512784544503578646) (lf 7010501419716539875348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 127558718357668) (lf 85771235573788)) (node (node (lf 10256524826167014998022) (lf 126456722931776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 999900283486847014) (lf 5033746499) (lf 5033746499)) (lf 8523800631) (lf 125353386082376)) (node (node (lf 14966841503) (lf 891795198718820374) (lf 14966841503) (lf 14966841503)) (lf 990904631520952460) (lf 3277089) (lf 100062001020952))) (node (node (node (lf 9463472261) (lf 94564442800168) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 7453160222693544607756) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853149) (lf 3506533)) (node (node (lf 1695919) (lf 1144014369366638646) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 936849887629803542) (lf 12953526455) (lf 12953526455)) (lf 131407143297191) (lf 119856096297000)) (node (node (lf 120407060603027) (lf 125358016593996) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 8560226106682844512324) (lf 125907840311491) (lf 125907840311491)) (lf 69826438225983) (lf 126452897726548)) (node (node (lf 105563922088080) (lf 1044923083607834656) (lf 105563922088080) (lf 105563922088080)) (lf 16040730831) (lf 3375413) (lf 119852807913496))) (node (node (node (lf 1237127) (lf 14630469672) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 828752500785184780) (lf 12819226795) (lf 12819226795)) (lf 1144036915530023070) (lf 3473789)) (node (node (lf 11879587985) (lf 589882) (lf 11879587985) (lf 11879587985)) (node (lf 34638576148511) (lf 7453340374375221149722) (lf 34638576148511) (lf 34638576148511)) (lf 15235375275) (lf 100064886734902)) (node (node (lf 103914654638235) (lf 15435874400) (lf 103914654638235) (lf 103914654638235)) (lf 57729259987013) (lf 3514795) (lf 1144039658134208523)) (node (node (lf 3020234789) (lf 936839991085629478) (lf 3020234789) (lf 3020234789)) (lf 14027440272) (lf 3350935) (lf 17046683672))) (node (node (node (lf 1400971) (lf 9371810775139363586092) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 8191264172823892541452) (lf 105564995944592) (lf 105564995944592)) (lf 1859747) (lf 3892510731)) (node (node (lf 1946329107) (lf 1144040757645852730) (lf 1946329107) (lf 1946329107)) (node (lf 175926222913568) (lf 828755800930730020) (lf 175926222913568) (lf 175926222913568)) (lf 17114718383) (lf 125351036928011)) (node (node (lf 6375612447) (lf 1044912088491556876) (lf 6375612447) (lf 6375612447)) (lf 1679437) (lf 3277079) (lf 10469212184)) (node (node (lf 88859811084653856798556166) (lf 108864000294982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1826967) (lf 3342667) (lf 85768349892636))))) (node (node (node (node (node (lf 286725) (lf 864776896805077020) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 130854232850542) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 122059885166742) (lf 3260753)) (node (node (lf 81000834017446539126980612) (lf 1026915279752134700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 6125012668180596998164) (lf 3959873587) (lf 3959873587)) (lf 13134568226422340206628) (lf 112159514787864)) (node (node (lf 5704491029) (lf 105559559405632) (lf 5704491029) (lf 5704491029)) (node (lf 106115557171361) (lf 1044936279626416164) (lf 106115557171361) (lf 106115557171361)) (lf 1007699) (lf 139647305891898)) (node (node (lf 6375596055) (lf 747678911131074580) (lf 6375596055) (lf 6375596055)) (lf 44535388872717) (lf 3522841) (lf 5637472280))) (node (node (node (lf 1204363) (lf 119857237147676) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 6493920523659648335884) (lf 26941055131661) (lf 26941055131661)) (lf 1810525) (lf 3277151)) (node (node (lf 1302673) (lf 864791190456238134) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 828753600833699860) (lf 105015777091751) (lf 105015777091751)) (lf 61029808136231) (lf 981870490002604060)) (node (node (lf 18143619768341) (lf 14630469704) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 882806693846089776) (lf 13624729795) (lf 13624729795)) (lf 17181769912) (lf 1138760)) (node (node (lf 35736342732825) (lf 747682209665957914) (lf 35736342732825) (lf 35736342732825)) (lf 6376005711) (lf 3260711) (lf 6442926104))) (node (node (node (lf 11074117765) (lf 12214255656) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 7010456379322219577356) (lf 7449485359) (lf 7449485359)) (lf 69825364451407) (lf 3342703)) (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 7010483408616565243930) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1071983720075411622) (lf 1105960)) (node (node (lf 981871590588432522) (lf 14630469716) (lf 981871590588432522) (lf 981871590588432522)) (lf 125357547602052) (lf 140754603065534) (lf 1026940568519524363)) (node (node (lf 2886000675) (lf 855774098281185316) (lf 2886000675) (lf 2886000675)) (lf 16040714439) (lf 3522869) (lf 139646433132568))) (node (node (node (lf 79174032212100) (lf 15435874344) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 7453250294686092181516) (lf 1450033) (lf 1450033)) (lf 1585320401323032608) (lf 3408255)) (node (node (lf 10134659219) (lf 6443139130) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833775) (lf 6125057710773940551712) (lf 140200551833775) (lf 140200551833775)) (lf 7315693645) (lf 981884783653765174)) (node (node (lf 103914386137229) (lf 666609719791747084) (lf 103914386137229) (lf 103914386137229)) (lf 99739700883462732043010058) (lf 3260685) (lf 1144040758518464614)) (node (node (lf 125905692565637) (lf 101166479376426) (lf 125905692565637) (lf 125905692565637)) (lf 1728659) (lf 3522881) (lf 1026906483658653724)))) (node (node (node (node (lf 286739) (lf 85767544700956) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 936856483760046148) (lf 57727112241189) (lf 57727112241189)) (lf 104576584825608357357961242) (lf 3391829)) (node (node (lf 112711552868493) (lf 864791188308705334) (lf 112711552868493) (lf 112711552868493)) (node (lf 20669939748) (lf 6051252713483388846100) (lf 20669939748) (lf 20669939748)) (lf 128108474425509) (lf 125351036649483)) (node (node (lf 10470203538) (lf 119859653066816) (lf 10470203538) (lf 10470203538)) (node (lf 141300197630113) (lf 828755801064947750) (lf 141300197630113) (lf 141300197630113)) (lf 679987) (lf 1026926277485690944)) (node (node (lf 12819112095) (lf 891794099207192596) (lf 12819112095) (lf 12819112095)) (lf 121510062301387) (lf 3326235) (lf 327704))) (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 7305577262904345001996) (lf 97318390292621) (lf 97318390292621)) (lf 6510321749) (lf 3440993)) (node (node (lf 1433739) (lf 12214403126) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 882806691967041556) (lf 100617327796375) (lf 100617327796375)) (lf 128108608643239) (lf 9328607272)) (node (node (lf 1269787) (lf 15435874376) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 882809992917844030) (lf 15235375299) (lf 15235375299)) (lf 893021) (lf 981896874993221643)) (node (node (lf 53330676293649) (lf 1044919785072951322) (lf 53330676293649) (lf 53330676293649)) (lf 7449731147) (lf 3195179) (lf 105558753935384))) (node (node (node (lf 13221798021) (lf 1026926274868150312) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 8191048000041778364428) (lf 7449468967) (lf 7449468967)) (lf 12913288357382577569822) (lf 3449251)) (node (node (lf 9731940489) (lf 918839882200645690) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 7453232287984164061210) (lf 12684992669) (lf 12684992669)) (lf 57731273269289) (lf 139647305891880)) (node (node (lf 15944730714125) (lf 15435874388) (lf 15944730714125) (lf 15944730714125)) (lf 98531217785703672605851654) (lf 2105537) (lf 125351037239307)) (node (node (lf 15235063971) (lf 765703205245239334) (lf 15235063971) (lf 15235063971)) (lf 101553310987325458780586000) (lf 3391803) (lf 14630469656))) (node (node (node (lf 1138699) (lf 8412535047308448284716) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681342992) (lf 891813890684928012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6913024035) (lf 9060286475)) (node (node (lf 10403111059) (lf 1035947767908483130) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287656606) (lf 6494001599448057430048) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 69826438291503) (lf 105557411708939)) (node (node (lf 8117414157133615939732) (lf 738667313829806092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13893214411) (lf 3244303) (lf 819740897712504856)) (node (node (lf 125355399856260) (lf 855780695350951984) (lf 125355399856260) (lf 125355399856260)) (lf 1531274456545771540) (lf 3227975) (lf 94568469331996)))) (node (node (node (node (lf 1106053) (lf 112160655638556) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1044943974328762438) (lf 1400875) (lf 1400875)) (lf 122610245066907) (lf 3359067)) (node (node (lf 139275) (lf 100062001053750) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 8560009907512451268628) (lf 1499191) (lf 1499191)) (lf 127558718603428) (lf 139647305891864)) (node (node (lf 1237015) (lf 1144019866924875840) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 891813892429758502) (lf 1597507) (lf 1597507)) (lf 1728691) (lf 9060384840)) (node (node (lf 14966579355) (lf 792716006916489238) (lf 14966579355) (lf 14966579355)) (lf 990906280989769924) (lf 3490077) (lf 11543085080))) (node (node (node (lf 2483134469) (lf 864785690750451752) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 8559955859918876213260) (lf 792728653582860428) (lf 792728653582860428)) (lf 6241820701) (lf 3391845)) (node (node (lf 1695879) (lf 981884780365381686) (lf 1695879) (lf 1695879)) (node (lf 828762948696850582) (lf 8191048005539336503318) (lf 828762948696850582) (lf 828762948696850582)) (lf 131407143526599) (lf 4832165899)) (node (node (lf 85232590957989897410068490) (lf 119860458373196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 936857586492899398) (lf 55531042054213) (lf 55531042054213)) (lf 1810621) (lf 119856096297044)) (node (node (lf 88521290514576) (lf 101165808287776) (lf 88521290514576) (lf 88521290514576)) (lf 14027448523) (lf 3244337) (lf 119852807815192))) (node (node (node (lf 319495) (lf 13690830888) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 828750301761896460) (lf 12819243183) (lf 12819243183)) (lf 140202699612367) (lf 3391869)) (node (node (lf 10805715081) (lf 1035933474257109050) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956091) (lf 828759098794573850) (lf 69823350956091) (lf 69823350956091)) (lf 16040878283) (lf 981879286095626284)) (node (node (lf 10478164980977407000588) (lf 126458467762266) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15503777987) (lf 3318163) (lf 1035953267681312868)) (node (node (lf 12013887651) (lf 882796795557085222) (lf 12013887651) (lf 12013887651)) (lf 14027440332) (lf 3211583) (lf 139646433230872))) (node (node (node (lf 614411) (lf 1144008871808286764) (lf 614411) (lf 614411)) (node (lf 105564995961004) (lf 7453340366678639755276) (lf 105564995961004) (lf 105564995961004)) (lf 15369789603) (lf 94560952975371)) (node (node (lf 14161240211) (lf 15301640250) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 855785095008075808) (lf 35738356162593) (lf 35738356162593)) (lf 16040911055) (lf 9328820282)) (node (node (lf 2214846491) (lf 101164466110476) (lf 2214846491) (lf 2214846491)) (lf 14698537163) (lf 3162391) (lf 85767544340504)) (node (node (lf 30239724216359) (lf 1071953477465129008) (lf 30239724216359) (lf 30239724216359)) (lf 1728711) (lf 3490121) (lf 9371765730346996776988)))) (node (node (node (node (lf 1597573) (lf 1035913683047972892) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 5903624713299868942348) (lf 11611234467) (lf 11611234467)) (lf 999920078253867162) (lf 3539291)) (node (node (lf 647199) (lf 1144014369366425654) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 7231862348601457147924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1892455) (lf 864776894657298443)) (node (node (lf 10256632915856606773254) (lf 9371981922920320254016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 1044936279760633894) (lf 13356277955) (lf 13356277955)) (lf 7986798647) (lf 126452897726536)) (node (node (lf 8191210140627843104918) (lf 909809597228335126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 990906280989720716) (lf 3326241) (lf 12214255640))) (node (node (node (lf 10000343173) (lf 11543085096) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 6051225687487578062860) (lf 1433647) (lf 1433647)) (lf 14832738461) (lf 3539301)) (node (node (lf 7600842271574581133446) (lf 981884780768084022) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12886417590) (lf 8191210135125922136086) (lf 12886417590) (lf 12886417590)) (lf 1071984270166999238) (lf 125353386082344)) (node (node (lf 711654513434574986) (lf 9371972922318135263308) (lf 711654513434574986) (lf 711654513434574986)) (lf 125907840311429) (lf 14093884496544902529086) (lf 688139)) (node (node (lf 105563922071696) (lf 747687707224096804) (lf 105563922071696) (lf 105563922071696)) (lf 13893198023) (lf 3391797) (lf 6443139096))) (node (node (node (lf 1368199) (lf 1144034160575987752) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 828753600296828940) (lf 16040452267) (lf 16040452267)) (lf 53332689952801) (lf 3506557)) (node (node (lf 14027071633) (lf 139646433034298) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705591) (lf 7674701303260138422298) (lf 69823216705591) (lf 69823216705591)) (lf 15973761226) (lf 100064618414134)) (node (node (lf 103914386186381) (lf 17046683744) (lf 103914386186381) (lf 103914386186381)) (lf 57729796874311) (lf 3383707) (lf 1144039659006836836)) (node (node (lf 55528357437477) (lf 999890385868931110) (lf 55528357437477) (lf 55528357437477)) (lf 14027423888) (lf 3375425) (lf 774704900767809564))) (node (node (node (lf 1663115) (lf 11543314476) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 8781559983183671934988) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 9328607256)) (node (node (lf 5704425491) (lf 12885491776) (lf 5704425491) (lf 5704425491)) (node (lf 106115691421881) (lf 828759099465662500) (lf 106115691421881) (lf 106115691421881)) (lf 140203773452463) (lf 125353654517818)) (node (node (lf 2080595991) (lf 675621317093015572) (lf 2080595991) (lf 2080595991)) (lf 44535388921925) (lf 3293463) (lf 1144000075715018776)) (node (node (lf 88859811120685952352403462) (lf 111063023550538) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630359) (lf 3457357) (lf 10469457948))))) (node (node (node (node (node (lf 155659) (lf 8486367050803601473564) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 1071961174046523454) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1794139) (lf 3293521)) (node (node (lf 81000834017453136398098442) (lf 11543511084) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 6272586620770541846548) (lf 12282388643) (lf 12282388643)) (lf 13134550210374361710628) (lf 9328820248)) (node (node (lf 5704425477) (lf 12885590080) (lf 5704425477) (lf 5704425477)) (node (lf 106115557105825) (lf 8560172045895129923620) (lf 106115557105825) (lf 106115557105825)) (lf 1007667) (lf 105562176553024)) (node (node (lf 6375858207) (lf 792714907404861460) (lf 6375858207) (lf 6375858207)) (lf 59928551661581) (lf 3244315) (lf 119852807553048))) (node (node (node (lf 1335435) (lf 1035913683048071196) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 828743704692031500) (lf 24741897609229) (lf 24741897609229)) (lf 6510321755) (lf 3318163)) (node (node (lf 1433745) (lf 8412580088802280210486) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 8560036929110215540756) (lf 105015777091735) (lf 105015777091735)) (lf 108203214782563847118798886) (lf 85771235885084)) (node (node (lf 1261025489527685140) (lf 1144034160575987784) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14161600707) (lf 891813893100847152) (lf 14161600707) (lf 14161600707)) (lf 1040507) (lf 139646433034251)) (node (node (lf 53328528777241) (lf 765696608175472666) (lf 53328528777241) (lf 53328528777241)) (lf 7449747535) (lf 3309863) (lf 126450682773528))) (node (node (node (lf 13221601413) (lf 119852807700520) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 7231817308207136849932) (lf 3154468903) (lf 3154468903)) (lf 12913153249393756454942) (lf 3482023)) (node (node (lf 3288604689) (lf 9371972910223507357750) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 7453205266386399789082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1908841) (lf 327691)) (node (node (lf 1286173) (lf 786516) (lf 1286173) (lf 1286173)) (lf 1026932878448541828) (lf 140754602934462) (lf 14630469643)) (node (node (lf 11208532131) (lf 891802895300214820) (lf 11208532131) (lf 11208532131)) (lf 16040845519) (lf 3359031) (lf 119853210615832))) (node (node (node (lf 9195012228) (lf 17046683688) (lf 9195012228) (lf 9195012228)) (node (lf 35737416622125) (lf 8781415867995595816972) (lf 35737416622125) (lf 35737416622125)) (lf 1859683) (lf 3441023)) (node (node (lf 10403094675) (lf 688186) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833759) (lf 6493992592248802672672) (lf 140200551833759) (lf 140200551833759)) (lf 7315693613) (lf 100064887046198)) (node (node (lf 121506572181645) (lf 675616919046504460) (lf 121506572181645) (lf 121506572181645)) (lf 12175202411205714526218) (lf 3293453) (lf 17046683659)) (node (node (lf 94569074278532) (lf 855777396816068650) (lf 94569074278532) (lf 94569074278532)) (lf 14698569923) (lf 3547567) (lf 10469310492)))) (node (node (node (node (lf 548883) (lf 10469572636) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 1044942874817134660) (lf 57727649128487) (lf 57727649128487)) (lf 104576584825608357357895706) (lf 3424597)) (node (node (lf 95118293049477) (lf 100060390441014) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669939732) (lf 6272613642368306118676) (lf 20669939732) (lf 20669939732)) (lf 125909316706469) (lf 1105944)) (node (node (lf 10000416900) (lf 9371927879724791709760) (lf 10000416900) (lf 10000416900)) (node (lf 9445602264933595545776) (lf 828759099599880230) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13651140118577370775602) (lf 1035933476740448320)) (node (node (lf 14966595743) (lf 1044916486538067988) (lf 14966595743) (lf 14966595743)) (lf 114912724082829) (lf 3375389) (lf 864785690750451736))) (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 7453151215494289850380) (lf 103915460059301) (lf 103915460059301)) (lf 6510321741) (lf 3490145)) (node (node (lf 1695883) (lf 1144014369366540342) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 891813891221798932) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777095) (lf 105557411561483)) (node (node (lf 50031738724379) (lf 17046683720) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 891820490707484740) (lf 1613893) (lf 1613893)) (lf 208915397443676) (lf 13690830859)) (node (node (lf 87046201075363972919820304) (lf 738678308946083872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 6375989319) (lf 3260715) (lf 1035933474257109016))) (node (node (node (lf 7231862348606289805445) (lf 12885426216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 8781343810401557757964) (lf 7449600047) (lf 7449600047)) (lf 14967070927) (lf 3187075)) (node (node (lf 10805715085) (lf 105558753935418) (lf 10805715085) (lf 10805715085)) (node (lf 105565801250972) (lf 7453250302382673575962) (lf 105565801250972) (lf 105565801250972)) (lf 57731139051561) (lf 94561892663307)) (node (node (lf 18143888187405) (lf 17046683732) (lf 18143888187405) (lf 18143888187405)) (lf 12027736542807803314182) (lf 3195139) (lf 786443)) (node (node (lf 11476983971) (lf 792724803009511462) (lf 11476983971) (lf 11476983971)) (lf 12396576851988690042896) (lf 3440955) (lf 1144034160575987736))) (node (node (node (lf 106507) (lf 100067101294636) (lf 106507) (lf 106507)) (node (lf 11215908654132681310224) (lf 909828289194442764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15504023779) (lf 85763786211339)) (node (node (lf 12013723795) (lf 14630469690) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287591070) (lf 828753601639006240) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1648378493358686254) (lf 9328721978)) (node (node (lf 8117414157133615939724) (lf 747674513084563468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 120410282221763) (lf 3260687) (lf 85765799510040)) (node (node (lf 1026915284114751620) (lf 891809492369981488) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12544200348022960848916) (lf 3260743) (lf 7084369465202851627036)))) (node (node (node (node (lf 1138821) (lf 981870486714220572) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1044949471886901328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610245001371) (lf 3391835)) (node (node (lf 253963) (lf 1026920777309962294) (lf 253963) (lf 253963)) (node (lf 34638307581975) (lf 6125057704176870785044) (lf 34638307581975) (lf 34638307581975)) (lf 1044961022799544484) (lf 774704907143184412)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (node (lf 4765294659) (lf 909828290939273254) (lf 4765294659) (lf 4765294659)) (lf 15168323762) (lf 9328820296)) (node (node (lf 12819095703) (lf 101165137199126) (lf 12819095703) (lf 12819095703)) (lf 936861435992506508) (lf 3522845) (lf 100059450884120))) (node (node (node (lf 4630618117) (lf 918828887084204072) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580123788) (lf 8781316788803793485836) (lf 846773498580123788) (lf 846773498580123788)) (lf 6241755165) (lf 3424613)) (node (node (lf 1433759) (lf 100062001266742) (lf 1433759) (lf 1433759)) (node (lf 855785096552431766) (lf 828753600967917590) (lf 855785096552431766) (lf 855785096552431766)) (lf 131407143526567) (lf 9060384808)) (node (node (lf 87421711769747) (lf 1026932871938179148) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 1044943977549987910) (lf 55531042086981) (lf 55531042086981)) (lf 17181671612) (lf 9328918612)) (node (node (lf 105563922088092) (lf 882793497022201888) (lf 105563922088092) (lf 105563922088092)) (lf 14027448519) (lf 3309873) (lf 589848))) (node (node (node (lf 581639) (lf 125351037141032) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 7010483400919983849484) (lf 16040468655) (lf 16040468655)) (lf 17114587343) (lf 3416479)) (node (node (lf 11879456905) (lf 12885426234) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956087) (lf 7453277323980437848090) (lf 69823350956087) (lf 69823350956087)) (lf 16040878251) (lf 94564442800139)) (node (node (lf 10478164982626875768844) (lf 139652607492186) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1035941177349128326) (lf 3350935) (lf 1035953267949748324)) (node (node (lf 15235113123) (lf 891803994811842598) (lf 15235113123) (lf 15235113123)) (lf 114912791199888) (lf 3244351) (lf 15301640216))) (node (node (node (lf 1155211) (lf 8412580083304722071596) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 7453376395475658784780) (lf 97318457409680) (lf 97318457409680)) (lf 1892579) (lf 94567328481304)) (node (node (lf 7748434236364146507923) (lf 1144039658134208570) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 936849888300892192) (lf 175926223028272) (lf 175926223028272)) (lf 16040911023) (lf 119852807700491)) (node (node (lf 2214846487) (lf 855760904141651980) (lf 2214846487) (lf 2214846487)) (lf 14698504387) (lf 3211543) (lf 1026906483658555416)) (node (node (lf 56628540153895) (lf 104465953783870) (lf 56628540153895) (lf 56628540153895)) (lf 1728663) (lf 3162443) (lf 864776894657544220)))) (node (node (node (node (lf 1204359) (lf 10469670940) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 6051198665889813790732) (lf 783720904639398026) (lf 783720904639398026)) (lf 999920078253801626) (lf 3162463)) (node (node (lf 81605370723245044590002182) (lf 864791188845625398) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091763) (lf 7453223277486374420500) (lf 105015777091763) (lf 105015777091763)) (lf 61029942616135) (lf 864776899690758172)) (node (node (lf 12282159251) (lf 1026932871938015304) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 1071957877524906022) (lf 13624713411) (lf 13624713411)) (lf 2105577) (lf 126453166161992)) (node (node (lf 1318945) (lf 999881589775908886) (lf 1318945) (lf 1318945)) (lf 1695823) (lf 3162407) (lf 105557411708952))) (node (node (node (lf 11074084997) (lf 100059450884136) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 6125012663782550487052) (lf 3288719403) (lf 3288719403)) (lf 121510666272924) (lf 3457383)) (node (node (lf 1187857) (lf 119858981978166) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 6051252716781923729434) (lf 34638576050203) (lf 34638576050203)) (lf 1071984270166999206) (lf 126452897726504)) (node (node (lf 8043492070650799079562) (lf 126457528238156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 125358017388738) (lf 14093884496544902398014) (lf 139646433132555)) (node (node (lf 1335331) (lf 765702105733611556) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 3424565) (lf 125351037141016))) (node (node (node (lf 1630343) (lf 125351037239336) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 7453232280287582666764) (lf 12819226791) (lf 12819226791)) (lf 1585320401457348688) (lf 3539325)) (node (node (lf 14027202705) (lf 1026932871938015290) (lf 14027202705) (lf 14027202705)) (node (lf 96111964126363120197550110) (lf 8191210137324945391642) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15973761194) (lf 100064886849590)) (node (node (lf 121506572230797) (lf 720657312494387220) (lf 121506572230797) (lf 121506572230797)) (lf 57729796874309) (lf 3178765) (lf 15436144742)) (node (node (lf 6778331173) (lf 1044926382142717990) (lf 6778331173) (lf 6778331173)) (lf 6107603027) (lf 3408193) (lf 864776894657396764))) (node (node (node (lf 1155085) (lf 1026915279752036396) (lf 1155085) (lf 1155085)) (node (lf 450611) (lf 5682272796012252938260) (lf 450611) (lf 450611)) (lf 57731139018789) (lf 105557411430411)) (node (node (lf 1946361877) (lf 1144019866924679232) (lf 1946361877) (lf 1946361877)) (node (lf 106115691389089) (lf 882806693040783396) (lf 106115691389089) (lf 106115691389089)) (lf 1144045712428351662) (lf 126453166161978)) (node (node (lf 4228112411) (lf 693635715602530324) (lf 4228112411) (lf 4228112411)) (lf 44535388921869) (lf 3326231) (lf 94560953106456)) (node (node (lf 100617059360931) (lf 114361558433872) (lf 100617059360931) (lf 100617059360931)) (lf 14967005383) (lf 3178833) (lf 1144000075715264540))))))
set_option maxRecDepth 524288 in
private def p18311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c17b4013823615ec0094301860214da5e3c31d06810d3e2d485f3069d2f0e0fc8295178e0ba25c6c14702212d8e08d8be3026513c631384f08cc70ba413185428cbf0c5c1a6465d96be122232dc52f0bca0be2191c3230642145a32bc03d16ad195601e80668ca316942bd811c8bab16b42ea464f81c60472222c187088907c602a81f08a7f149c29f464d80be2d8a2ebc0550bad085e03982168c8f0e945f3464584862fa2321c3b317d504660bb811880cb017c03246418a562f0a31bc5271719103e294840e881714a4205413180e204c20fcc05503f102160378084843301cc10c413380e204ca09ac07102690d3e02b834e869b015c1a6408180de02021b3c07506cd0d2e02b834a86a7015c1a9435180ae0d420fec05503f907ee02a81fa823b014c08e436580ea0d92041c06f0105021e037808686d301d41b442c18a560b02208c52908211036294840c858f14ac16342c58a560b12161c52b058514f6293853c8b9319342e446318c9a18da2fbc6570ca9164632b85908ad7193c2b545e78c9e17da2f2c5e70bc9174e2f385d28b8b179c2e245978bce165a2c2c5e70b0918be318862e8c3718c430d46118c6218422fac6310be9165631885948c7f191c31f45fd8c8e17f231cc6470c71143e331850e8bb7176c32246298bb618a2304c5db0c11189e31386428c4b1904312459b8c82166a2a7c6510a9d14be32f852e8cb3197429746558caa14ba324c65b0a5d154e32c852e8a1f192428740138aa6004a2a7c54f00252e9e02a8bf696df01ec5b7422f80f608ba1bcc07d06f1080602e820084130174104420580ba0812101c05d0405081e02e8206843f01ec10f4b4380f62d0a1abc05f06ad048e02d812280d30164034413f80f204fa09ec0790279050e03c81428c3f010430f4b3d80ba2cf25cec05b174d168e23c803082d7016c0c5812282d305ac29a8168888b154408e84450afa168c170464b81ba0f6a2ecc45b0b5f0f8421045898b5e16222d1c6270bb10b7e125805502fe0b7c2d18b9c8baf092c0bf82bf173a0b842d1c5a30c96175a2fdc5db0bf52ea603780c3045200d4040411981c2049408c456f81a209e204fc09f0ade1904312844696b300fc5ac403b807601645d440618042006c030406b808201aa5fdc25704f12fe6071817d0aa12fde1238b9c97eb17ac2fcc6510bf12fce03d8251017917a62f4864f0bfe0f4a5f8c05d04a602f25f7c0a9017609da5f6c0a904f115ce2b9809e97d714ec2264b5588ba2d522b5c56b013d07c60f881fa85bf0afc16f4be985ea09ba5f3c45d07a52f9605280b704f12f8e2bc85868b63189c2d84be181760f6a5efc1c9046d17ce2ed85f297772eec04f4bdd808a08c45edc1c903cd2d5604f83d316aa15aa139c0d104e5085e15f821697b3064c12a82ee97af01cc10b4bd585aa0bda2e6c6570b9916be32085ae9713036c13c45698c12176c2b445678b62189c2b345578aae18222d5c5c10c8e16aa30bc6570c2d172e5c485ca8ae315c404f460d8cae18325e9c281051d2f46140828c979f064c1784bcd877602f25e5c1c703cd2e8602d819717412f0e1408bc2979300fc0334bc785e609ba5e2c64b0b45046e029811a8aa3014c2a84bc3851a2e041614bc18cc6172a5dfc0dd03752ef601e861e8ac319442b0455d973609aa29fc55d0a7d16b632885ac976b01545da4bbb8ad6193c2af4bb98be6155e04f85570ae515b62b6809e8bdb192c2f64bb78aaa09aa5dac1c503f52ece01f8b568b6f01f41da80bc8af3192c2bc4551813e15b42a88579023909b604f857104da15562aa85b68aeb193c2ba4bb18c8216225d7c25f05692eb632785e8828301e40a04bab813e15b42a8857902352ea60668060974f03940914ba5854a0bc25d1c14b0d2d169e2aa85a697430a9c0914b9f84aa034413b41f18b4e027c2aa857083d307a400d81f0828b01e40a24b9d838a07e20a2c0ed02892e6e04f85b30c9e15aa5ccc0a5014e0bc2330c01d005e079a031c04100c51576330855d0ca7194c2974b9781ae09da176c07902890bae17680b705d52e5605c82ee97032e042e54b9383a2074c28b4b9181160e725c7c12f02a116f632b85bc8ab718bc2ad85e305f12e3628d853e971706ac17c4b898aba177417c4b878bba171e33185c6970b117c5c1c60d0cae18aa2dfc5270a7d15662df82f90ab217825c0c6630b752dfe1478b5d8a5e2d742df4b7d84fe07dc14c4b7b8b26183e326860e96f304ac2c1c55b0b0507ae02481ea96ef186c31885d08c2b198c30a4b758ab2172414d4b738b262dc632685be96df096c10f43dd88720dcc1ca43d587aa02a41ee4b6d8a9214925b5c51b05ae0a625b4c019005a0d02117c1c9045e087a033c05900cd2d461928b508b3f09ac2cf864f0b652d9e2a582c90a6d2d9605480b9036915ee320857a96c70d5c255851696c302bc05a803096bf14bc31b8b5d8c9a19620e6c1cb039a145a30fc0d516ad06f6327861e836f06f405281b696b70ee41ed4b5980b2035c0324b5780b201925aac64f0bfd2d4e12b84fe96a301f41de8378969701f418f8b4a969f017c18e8356969b01641db835680c7016406c806296970e2c1da8378969310f45a3c2cd0a6d2d1621e85369687073c10f46358cae18d25a0c0eb01ea05b259fc6630cc12cf60e782590411) (ReplayFast.packedGroup 6 0x82c4f94707859a3112340c7190d0206ac3834c6b851e2dc431646bf8d66017c02e8059004600545098a1713b60d6c2518a0d0d7e307e54583449817040c4c749c980be017402c8015004227240f68a8b1426285c4ed84a30ebd2ec64d8820f13652d8e21d853696bb01644c04a9f98e22f4a4e4c059153e272402e8059041a276a54fc059142d2a6e4e1820b13d52a5e02c89fe9517017c02e8a8988de1302543c05f00b227ea542c0b501460f6a540c05d00b60b8c15b4a7f81e603a40b64a57838225f612681fa8b630104033458b96c20d5a2b3c3c506ad15961c88415863e0de2098c41505d900165c9820080070afc11280050262000c0068566800b162c5d885b10aca085c00280808acf08fc2b3464f82fa193a40dc053030a15c2196c3e3065a145a3dfc0a301420c7c025803086d710e41b58c1e8ea705f40718149024a2d8a2edc5db09dd1cde39b87770206206a39bc0ff020a1efa39ac50b05211cae1718c6c8df30f8420d8349080908be2388bff045e137237ac37307351b9e24a8493009a30fa372c53106da0e62371c4270886102a36dc2cd012608da36ac2d705f11b4e03e807b18151aee2a6852488c7110423146b984522982352c0ad004e0802351c0af014201f403b8c6a8d3731342304699887a0e62345c4eb0a791a1e03e807b17fd1a165488a890296289a33ec6390b8119e613f80ff051d19de13f828e8ce72a340a58a1e86132d745e8412780f62a1c093814b029a2a3a093ca8700ee01ec511814914a5042663380ad004e080408482cb0cf20b2c63782ff061231bc0cf8077004a005c03d802700f2043c0b88425087a10ec11b81e7024e1aec39a868b0daa040c0ed8a81152e0a5c54d412784fe049c33e86f502060a3c6388742824f09fc0938bd3051a1a14081867303b619da342c6b903b61b4a093c5290b8a049c34281030e561a1c36946858b8a14a434286770d0f13a429741278b861844050801716ae01f403b81270ce61a1c342867707be076c1f78a9f0702287a093c5c30b06049a33cc077004a005c03c86db0cf21b9c1408699051e170c308810f0dc605c4216843b07da0f7c372469982061b8a084c69502121b6c33c869905020a3c2e1858318ee1b9a34ac69501fe041434346958ce2040c351410982121a5421a842d0d4d04260128017021202ac05086a3036a1a1c050801716ae26040d387368d2b009400b8109015a009c10080a116ae319c05586950d360a1414785c30c2226144be829713160fb417883df15161a9234ac69504fe0a3c2e185830df1049e093898b052e26123a1c3df07d91be633e8c770df11a560128017021202b4013820101422d5c63380ab00f21a543a981b50e8604bc4bf474398ea1d0a3a9c28500f21a2c147812f0b7629fc5428bc1052e0b0a34ac025002e042405580a1036a1a5454580ad01560bc452b87528d2b0a1405680ab051e170c2c18c7715160bc434a8a5785ba295a63bc1a7025531d60d3898098e70a3c638c5c50c2531be03b8025002e01e4087816898db152c2a34a8780ee01ec03c8a411582053c5434c65815a028413c4b7588de145a562c017004e07b2545c07d00f20f84228842294af01dc03c8a8b18ca2a4c0a68a568ccf2dd43334a8b95162b12635c3db073131a6221840c98cf00940558122985f30bc2a94a8b9516053c5224c658292052c5144c6384b2073c1014c6183aa075c28b4c5f838e080a4b5c0c3018e25aa62ec5190a79316e0c680bc98b3036c0c780bc845709441158c578392087a62ac37f06fa28aa629c3c50a8531461fc83290a8612d41ab4567844a159a627c049021d159e040856717ad31363178658989701ec12d80bc989303cc1764bab80a62eaa623c04d0061086611f81c304460862030c0bb015201841014349877a0d2213dc19304b60ba213ac27b014e09d22f0cb710bc1311621e809302e519a6230862f0cd1044e2a68536821b044c00c810c845f09741174c4381a60f621a4c32506ad0cfe19f801d069131060238391187f0c7c1a04c3d8886109c2304c3b85aa0b1214dc27f05ae0a6a61cc5cf16e22f4a61bc441083930d623884dc986710e41b9841a881f110c2074c3180e201d420883df0c3230be30783ec985b096c17741538862054a615c3e108391046214841082ab04140aa4c299782163a163c65305022f041634c2785020b1a0a9c07100de06a40a9441187be10425e7c25b179d309602a85f10bda169c2b6800903f52b7e03a83ad0ad52af603b80cf01792ad600c81e6956710e421042e1857e0b82503c04903d927d6503817d13e9281e5038ab3030a2b7a503c18302fe061c55a49f5830205fc55e424f940e27b412789f4984700cc02980c1184604642bac5750abd308e0a78080984311dc26e4a07848a090c5034a7794fa129453b416b81da05aa60fc44f07c2106a60ec19101da04f260dc0d700d50f5e0628037070a021213bc27701760f5a2d1c0df04ed0c9e23d85a2861b0ca41938516860f0c34183853698330edc1ab4c1781ae01a260ac0df04f1304e1d2856a86070c0c29b4c1188e2124a607c54b0a89303627f8c0b88ee138a604c3170695301e0268340980b0c8c1a24c0383f600441a64c018556145a5ffc47109c52ff623b84c097ef0a041604beb870a020a5f4c01900cd2f9e01781ec97c7)) (q (ReplayFast.packedGroup 6 0x31ca67fc103199d33f6249804d03cd31362378c4c99f702e41ec43e387c6145a5c2c33107962e141f54cf98c32183c1f54cf78796248a639c10318e61a023aac3cb0ea933d6213894499e7251c219893899e310bc4994cef82061a02676c2610401125e237849699d711042a34ce9803600bc1a04c6987be31a2644c43d012232225c8c26905ed037606e8b9099cf0efc1e08cda99cb06ec0b74ce382da05c406781ba99c30b442a34cdf8736311606983da8a7b311429e4cdd83b624c234dc1a70d35336e2a4854299b3139432c4cd7834e05422c9c5930b2e2dc42978507051d31fe2188c7e99ab07840ef883a8e6b2dc439a445f8796117a401c803084e201242fc1db10bd250e4a18427085620624a1c9430862205a41ac1e103be20d2411c43510452e4621e8b908c4f189c2f84cd382060fb2411c429085a208a668c04d0689328e0d48ca290af076c42b4ccf98e60fc2287c27f0a3a143a666c1df1071332e07f87bc8eab06ac3aa4cc988ce076424a4cc78c261614095493184fe0a3235fc6bf0a5d10de21884371261204e219842d086a204a31ec1a90cb518ee31d863d0b8a1844663829099470b5c6514cc78a1a0fba662c12d185514162e185c50c2214bc28283ee98fb31f41f74b5f96be1212661c06f00e2293c5248ca100e201bc3b08c63094a28fa660c3b507b532fe1648112997b15242a34cbb83260bba65cc02d003a043a65bc27f052132d6081828e9967146c16b853c996303e40968170995f152c2a14b8197022fda656cb77082132ae308863a9953075c0e48494994f0644076813e994b14341f64ca38ab219da650c4d108de12f22bfc4d10afd327e29189b4993b0414081877c8dc70f7c3714c9b87ca145a64cc0ed0809325e08281030ee103de08f83e501ed32565548aa504162a62649cb710c31324600e81ec984f309c5c08bd0991f01341ce4c8d8c26171433b4c8b867a079424c4c89867a0e72320c2d50c81321e1288278990b0414641c3f1190331c41494c7f8352054263ec50d051d0b1e29582c68007090c001471b818e1c6a5f5c0cb04dd0b8612482e08dd700d437546f588721bd2323c0c517d5103e213840e842f092410b46458192191a321c0c70c89061e0c3864297eb07445fa499b8742266a3f5c1950fd51c66019871880a310f40284c7b85ae18da618c42918610466029811880cb035c0324c79894a1d82098c195026131be2a48544968709645a14c6d80e201cc6134c4d89a20fe425e4c1f838e0802129c253040d302e015801903d92fd61508204976b071c1024b8f8a2613025aec47109292a6e28a82b4950f0f1c0cd854108b52a062288c2a942701240884a0f8fae1ee419b87c2941326ec4bd89a11846263a098c0f5026127262158b8e93370c641be83648acf12bc2b3441981ea1064176498d81aa01a23f5c3bf082e116a3f2c47906e213723eec7dd03b6077c3f547dd8fba07843f2448389ca120a1c4c42f071125f6252897c8ebf10f40b9471b829e1c6a1f5c42907be0faa3aacc4d08c91d0e20b813e8e77145415c471d82ee046e070811a8e3708a4040416182c214da38cc14f0182020a38ac9fb13f20d644ff466d8cda2824509835f142919b63368a0f06b2285a336c35d0cd91bae11480848aff11bc249430b888e18a42bf430386160c0a2abc55707a11ba6291898e8dbb07040fc46c58a22101235fc5c505251af628a84048d6f07140f846b3848e2ed2347c38106c91a0621487428af717bc2f6857b0ada001c08d466d86b6283219cc46f092907ce38c89de836b105c176402380460d4a05ac177143102c61b984dc80a3024c1ce402397ea0d92010c31b06c9007e0ef8bd0802b1afc010801f0a46014454380b30146017402c8023002a0d644e889f9068a1b1424882791535016e2ac8bd280a302c401080a30376007c29180590d0226d200fc0210d7e1a3c05880a30376017c02c801f002a043c05a805100b604944c7835d131902d600f8015021e02c405181bb0d0202d438a4117885a118205ac10316b9016e02f805b00b226841ae899a80a3017c02c89bb06ba26e2010c68f0a9a02d405880a300be017402d801f002a0084291805115020ad428a810f080a116c08b81b518da2d8a08bc05913910146010875f0046005435f8755068a148c02886b300b21adc60586bc80a31d5436e849d0dd6008c00a834500be016c02c805103e6265c4fc89fb022e0e8c18b835906a219b438a871b0bd60ce42a746dd804600541a2805f00b21cec37486dd03ee27e44fd83590e391b7602c86dd18170cd44fc473b8e761ada3aac7550d891d7e010852300ba01644e8402180421b8615d86ba80431afc02c801f002a31bc010835d0dc2043c60586b68dc3008402c835d06b2283c0118015183e0164010835d00ba277c00f80150ebe07dc0878c0b0dc1008602f805d00b2005401089d7142a31e4266820d138e07b4545875e98f3016402f801f002a043c35b8103131931be36e805d00b2007c00a8715021e040c4c286b300b2005401081f70e3a2a2c38d81ed03be260a54bc10307e11d5626886eb03ee1d7a374c6e903ee1d5239dc73b03ee1b824e4c9c91312016c02c8a85824a265a4e4c0591369194632881fc8d7f2a1454b852313921afa636c0b1014606ec16581b4988b0bdc2f2866a8e33) (ReplayFast.packedGroup 6 0x25e2062c0c3018a03044f88bbf136525c64b889bf0452278a5d2c4771b351d663698758938f02b40558ba48eb3271c3ac84cb0d91275e1f08422938f1b040568017004e080c4eb820d03da271a1ccc34918320e62145c02f005a0a2a66accd50ff610b43fc4cd5886210d4472490b805a0f9c5598d910835241648284311001200e40184310856242a141c4510a8503ee14180fb051d2f9e16a8d731a7522160268be70689217e66a885f11090a36285828c85c3032c1704da388ee137a253c51d094d368623b84f309bd367e21a8b7e9a5b34b459d4d9d8a2e131464dcb931935366e27984bc9937097c1548200989b313466d4c59993600c25f5c3c718b12cae22c854695870f8469f49cb83ee2faa0f9c1f31395295622e81ae923b14d411b48d591aa2b0c52a459f8452030c2cf48d5829e2952454c91d11aa0b744544b059b362c14595820b1639366e6cd8211041a2c3a6cdcafd041e2be2241c333090517de21a85f69b3300745ab4a5594aa05245214ac3829a2b0a436c1df03b621b26cbcb93040536560e68a0698c3318410f41cf839e12c41014d9398c22dba6c8c195027926564ca8986973701cc0388a4085c309145cd82e09b1f04945134d8d81b201a2413c03f092607b2403c8270ef206ac4034d8b88de134424a4259839e09641004d7f9afe081c07880b7024505b6671818b02d91f5601e810e8f6703540dd4011984a0d34005801103e11df63be89150f66069c405477d8efa20ac0d287d48efb06ac0d4877c8c4f127c1a984ef8c4e13ba6c4c3731565361e13082069b0b0e841e74d8382020fc26c0c3bf06f1310e1bb841a8ccf01346a0438f871e310a31bc4510ac9058e28d86670c6d05860b181609aff2e4c10246ab80f601dc11a86aa9afb01ec12c80bc9af70ea418d834a8aeb087c0eb84dc82331c642ba81189af311c426f4d739ae6177a675c2d119d535de5b981509aeb0b4c1614d738b9a0b0a6b8c1050ced0b0e14082c297d70a1414c494393a212944fd471b80661c6a170c24517d505fe0bf82e08e3b049438e49418126250221bc435086d208e41189428dd7030c3754d6f8a9235ba695c43b1a552fe60388bf8888b014c222457b80a615ea6b7c54304c6151a27ec4fd0a8935b60828bd296f72dcc5e943ed88560f7c08083ed16f6272262cc25718b1343e6878d3a9ad706a421884609ad3110c31b4ce580f201dc6724d6780f201f42104d65869230641ca4d63823e0ad264dcd25193502ce03c8077014202ac0594d618a2a0aca6afc28105aa15626aec5e50da9265609289949ab7144c1594d5983360bba6abcc2d031a064c0b74d5588ea078c24a4d5383120bb267cc17302de039c62746e399f21b8a542c9b5150a26226a8c2811a99353e0c68d3503752e46299817295f70b545c846b996421ae457d4ce5814202ac6724d4180fa3502434c2d705aa21a26a6c2d50585352e6928d489a5704ec6954d4987c2145a6a3c5d9083d0946128825709bd33ee0528cfa9a5f11c424a8d2f1a8b01342494647806e191a67ec513039633f2076c19101da048a6a1c19305d92ad60158ab49a830c7c0184d3f86560de2051c471014515662ac828c9a7b097c101429b8a360a6a69dc2d505f134e66928516911f0b544474755885e1d5269bc1db184d324e64989c29a6b029c05282ee9a670d744fd4d3187e60732697c47109c62f6c24a4d25850e3492694c2a30a2d349e1fb85168acb0f842b24c93992627aa051c0a309bd3496144803099e709841014cf1835610bc1e584649927082c4e8436187960d8262ec3e50512145a5fdc0930d312e1616a82c09703012c0874b2d919e0b744514abd82421012075c0e901d6145a545c0a9017206ea53fcd2713d5250621e839a8acb10ec20d438997a20b545c040b3837605a2051c471071212540f18493009a138c18f83c100fa0b340518d290aca02ca2feccf3085a33c22b2c43b08e213dc5458517006203a453f80f302e210740c78abc81670b3423884e30712124c24a804d03c6028c21d831f1a520f0403e84ff016602dc018813b0a2e03a467140a3863e0f0403e82cd06f2159421e86db04ae09e405180db00621c1c073816e87132fec248857f07110676090819c87b3313c0b4438988e2138c1e084ff08e2138c1e084eb059a029c12b8263071210ec69243898db60f6423884e306f20cac23884e30db60b3411b807f092207641b1851704fa34942128941165a0e2449a893311c21b8c6498bd087132e1414685c10b7617f459f86151a5e0f2c1c4833111ce253416a8c5c9a5f248c3718924970b23f44838b8512192cb62918b2c92832574497894f12820cc41e58d2d8a462cca596c929122624e44a388f106620b545964b8588862e12695c3e908392fee1668239046602245fd4d29878201f41f4803101662a2c27f4d27841e2742692c51f0a6d33360f08ccc87a315a41e84d23899e216a690c5690799347e28984bc9a3b115c2a14d1b866e0cd44904cb581221d7a318c27f196918b6318862c8cd319a42df4ca58206154c5bf860f194933d62168cf49a33077c41e4d178b0a18ca68ac0d502e5344e12e8c6e9a232e2c687c5e1051d34362de8580894f07dc2534d0b8a9231bc1e385469a13006c015810e9a0f05b40b78043021d34160818c829a0709840024d0184fe))) (q (q (ReplayFast.packedGroup 6 0x12cc10143a1814a01a21b3c2111766287a18cc3a106320d9a328cd8d146107f66cc8b4c801b060c0298297001215b42a88bc5001a07f2004c007001219423b5c17702f228641578a288ed30e945aa4765896601841ab476380b2035c05e4717828e04f2191c323188d1c3e06583590c0618f2104c5f10411187e0bb870e8413032402b83a100ea305c51281cf041215b40bd81770e1e28ca0e7c23d047e09041228a231442073c51b45f186b206062d88a2a82d7082c0e082410746015c06580a9078e0f045198a2f00ea05ac50e817b0ada17b46bd83590e2d05ae03a83a300ae187c6bd85f10bda169c2b681f9030a060414a8a1902d6286a0e8c1d303a21a923aec20b0d8212942f885a714ad0f4e06583d28c3f0d644b2861f14551d661d883508eaf0a94513471f86321c5e0358a2a8d6f01cc35b470f87f62862386cbc912c91b3636686028dbf031c0bd81f08bb71b7c51185db0d651b7e1e1819b00b2312c06a8a1d02ee1b7a382c3b1076628b437fc3f9146507c6250820f048207c400481fb0bb7176c2d441f1848201540f8855d037e07141108b6f14451bf650c840314651b7e2018a1889df091424f835d074613bc1a846cd8bda0d42362c3fb14651b06252831707620d4a342c8d50d091ac645488fb05a62322356c8c712320b4c47b46ab8d56229c16e88d28d570b5c16a88968d4f22a416b82d511311a961fa85168d3f1a7c435887305ba21ea34fc86910e20b4c43a4695993a1f12347cd2505651a0e34180ff02061fa2341c791020a1daa1cac43d072919ce00e83568087010c08846718096044231ec37d1b09189e3c281050ed115a62b483ce8c430c7c1a2400f975615ec007834a8bf7280c4e8820d138517663bc8103103917564bd8973041e25ba2c6ca7f140505f60bf858d141205f41078993184625ba0bec99502fa25cc0a787788b1b2ec44dd44cb99fa07a223fc4cb08fd162e4d7820d1361161e16a82d71129132e26581ab034e1f7a265c84b034a1f8a23fc7890f0606a43b4402388b6008c05e417f930e05fc4c741f381e604f20bfc20f130904d60f9817f026a05fc4e0444d85ae223a11ac8bb11d20b4c48441ed906a21320bfc1f3042208344e74135841e26f2093c1ab068d042e00d802f068904260d489c8804f04146cf4025850231ca011c0af015601f403c8d468007008c0148025002e009c2c580a10006005c0558109037601dc03c8169004a043a062c5310a663392001c017004a042c08480ab014206e4056807700f6009c263869500061494299827902fe04d2001c109014202b413c8109057a005c012810b0d2a049c0508b57015606e40118077004e01e409a81ed07fa0fd41fc8b75053e27d44bf8981130e03144c5800312c904d600b80a116ae04d2093c0ab014206e403d8127151e19c434f81ab0d4d04d603d8077046a01e44bf8981026a2e8c4b24109898e1b8408486ba86cb10c431e43478502343a123c6731505085e5288abf029a2a32104c5ed1af505fe11b81e682fb27bc25189ce826b01dc03d8971026a25b41118972826b089411389c080471a1c0114115943e11fc51540238046038e050801716ad008e08a80e300461d6409a849f094614e414a80ad00ee005c03d802700f2131c5b6820303da26f44e689a512de27840e1822702fa274c0bf85d5042d05f629c82a70a82264c1a389dc826b02b400b807b004e01e426387570dfe1b8438782030d8207b40ef8bd1134626fc4de85bd057e083c5f1411581c6008c05680ab098e04543b286ff0dc20bbc38782d5015a005c01382030d8207b44e9820d1389045607180230eb2131c2518115099602b405580270dc20bbc10186cd0d5a1ac44e94115815a02ac013875d0dfa1b84177870d05aa080c4e940e380461d6407180ad015e13fc03e807b09c1038e05680270412038c08a89e1093e1d8a08ac4a300fa00a400b807b0e3e0d141ad89e91416284412383a90636189a071c0e309461d5c38f84cf0d81038e05680270412038c633899281c702b401382090a720d1c4ee854100f6273403c89a513a60afc0be80e3022a00a400b813506b60d144ea41358dbe1a0c6808716822b01f44ec831b075201e44d28029002e04d42c3858d0bda17ec08a434780f226940be807d13b20c6c1d48029002e102422686230c4217b42fc811586960d941ad837b06862752011c5d90d56008c08a84c7068e1b1425e434792d60d1a2ecc07d00f2275c4b586a5098e02bc05680ab00fa01ec03c85d90a62303426189c70a490d1e05780ad00fa01ec6064023893a1d6401183fb0d56101c03e899d06360ea403b89670052005c03c83e106a62acc2f583470bf21a3c4cc46ab92d61aaa011c023098e25ac35280ad01560bc41578bfc804712743ac807d00f226444cf899d08120ebc18d802300fa267403b89670052005c1bd838106862662352c96b0d491bbe2f6834c8d5702bc055845a8d4b131c35586a517f91aae26386e10d561c1435886fd0d5a133c37746b1802e009c0f6807b00f20b5438689770d611c1600b802703da01ec03c875d0e0a1b344bbc1df12f11aae00b802703da01ec03b897713ce271411386ab138a02b4050821104f227b2355c0ad014209e4355497993460afc4df496b898e2e92001c14b000503160558077018a25cc4b580cb177e) (ReplayFast.packedGroup 6 0x1dac511801b143e2d5c039800f145a015c0048a35017e035c06c8a25146208fc111821107461572007c09d146e003c0328a2103a233ca032c009146a027451b8065144a05d45e48a1f0422263450e81b50c0e15543218a290c062f140538789074209040e08bc2836b003c0048a35013a28dc0328a2502ea03645188789078a06d41ab400f801228d404e8a3700ca28940ba80d914621e240018059109a127425d8a210482083c00785b50b722f1430481fb037e070450f803f006206d618e8325145628bc1af863c801f06d4511809d146e01945128009146a12ec510820f048212740ba80d914621e244c68a1d001e09ac50c8221038a169c50f41c5807e2f6a0dac09d146e01945128009146a12ec510820f048212740ba8789131a28743598bc50b6a003c50c817710361ada0bac09d146e019451283c5001228d4001898d143a01641d080bd047a098412e82631442288c514820f038a05d424e81fb030f2f142da864282eb263450e809d146e098c514817904ba288c0398065144a002451a82611442083c02a823d0f1205d451886430b6a16cc5e2856b174e0e9414b86fc813b002451a809d093e28b42508a21093a061c0538870830f002451a809d093a127c51684a1144201865ab80610ce505d606c81fc813b02743284115848a15b204ec09d145a0024434409d801228d404e80a9076e0ef45188a2f02ea28940c38b5900d628ac1cb8c55092e04541af891e830f02740048a3502ea28940c387e300c228820c3c865077a28bc1db8a310152002451a8b5900d604541cb8c55092e214a0bac09d077a28bc03a898d143a0f0c519817b076e28c422e8783073e02a412281750d86155c0c0c06b18a905d6054800906ce28d204ec009146a000c02c884d013a05d4512820f0422288450f803f038e00c418e8329104d05d604e8009146a000c1d080d717e21f8c510409d801228d400183a1013a28840ba8a2501ae2fc20bac09d144207444c68a1d0eae28a40bc82f51b1a28c41d38a310d8e1b0c170409d801228d400187e9131a287404e8a3302f605d45148187144a1e240c08642830f0274519898d143a05ec1d98009146a000c3f480590742035c5f98a230d6e1e0c1ed8a3082eb0ecc0048a350006263450e83a10dbe289412a8762813b002451a80030fd2263450e8175013a05e42ed8a2882eb002451a80030fd2263450e8175144a1e240c0864314521c140f8418180aa002451a800300b221342da85b3178a2b7c0fd8a57145e06fc50f8325007e00c20bac009146a000c3f480590742035c5f98763144609543598a290b4a18940ba8297030e28620bac6b30b4217e406b884d074206040da85d702e906d617986b30b4216b40e282d517ae088413a4181909a0e8416f817594360bb42038417145e0eb438f8368801f263450e884d0c8628a45d08a26801b09041d1835d09460f4c30185ed178a300a004c009146e00345168567003a019a006c009146e305c51281cf1b1a28c43c1898d143a05d450c817700a60e8c0068d8f0b622f245158a1f06b2003c2b685ed10f6197c2b88a20801f01cc35a8a23041628842588c62801b263450e8175143236345188783182e28940e783a302ee00342f8800e801b305c51281cf02ea28646c68a310746263450e81770f06002c2f8881c8013305c51280091b1a13bc51840099b1a28c41d384eb182e28940e78783131a28740ba8a1902ee289c0c08a21036a01cc03a8071144628bc50d8349093a00240068a2907f20a5413d41b58dfe36345188783074e05d450c8053182e28940e7898d143a05dc2b9862908ba155c1bd81b50b5228ba0dacd8d146216c462a418189661d945fa830c82eb19444c68a1d109a0e840c0817b02ea28cc50d8403145a08240da8a2e83031b141fe83a50302289460d8a2b0bde1e0c5168359062e17a41a541af8782095c3b14181909a0e840c08a2d144e01a4091806701521004151801d0c9906060d781808bdf263450e845d0d8906be1d181cf131a28743c18359062e0fec519845d144e015c4c68a1d109a0e845d08a2906960bd42f785ed0b3615b40d780710e2d197e1d183590cbd13be51684ef0e1a28d243dc3a300d216c403380a71456006c1ac8317040612741a6470d8a46289a252c98d143a0e8c1e38a330be211741e9416b945a28843868a1f02d628dc252896482d705ac4b247178e2e286a43ac471093121ce09183f71a5121ae18e8566830f21341d0812308060a54519853b030e175c203886a90e30744101486b85da286a425c0df109521a651a8c1709de289213dc27b195e2f3a3abc25f0eae0802426cbe912c9206e06c83f914620e9451947918742083c512876312c912e625c85168ed312dc28b461f89ae145a2f9c17b0ed116a62d48b5080cb0f141d082570ec6005c03245a78482031c0bb81c103f6169c1fc8a33074a206c35b87908b53101c22345718946148c51a44a594420704516897d0b522f142d385f3076209342528055131a287436083531456002c020884d1466363451887830c3e15c2426c98d143a05ec2b680bf16ad212e12b8bcc903b15ec1a547e9874208f4122876314491f8e106820f143e2d6451247df849600323c1c0c90f051e4603a879114451f161ac8c0887430e844b2479189b228ba3c4c0c70f0728744c689648ef3)) (q (ReplayFast.packedGroup 6 0x20520b1c3e10a6a14cc22882830ae615b208dc2c90a6a14cc08d845103fa2a0208dc2cd059216942aa811b05a60b543fa8235020a04340db877d057a2a4208dc55d05920b343be855d0aaa0b2416685a507c2101c29a830b035206ac0d681a302360b0c096841d0882058c3b6411b84420b2416685a5050215543b685cd0bbe174c33585cf0b922dc4498829b16d632cc14782f702360934105858686170a0420385b502c611040bd8c2b025a35d42e785d316e21724335828f053632cc09283b3061516d63f881a50f35157616482cd0b4a0a042aa852d07c2101c29a82f90bbe178c2de85cd0c5e0a3c161812d083a1104230855d020a20ac0b187f08abb25240b188b68aab0b2416685a5050214b42aa87ef11461e6408288a5034e15742208c6b08c11576164822f043222820a8cb7b02a11556166810d059216941758535096e06dc15e855505ba157455587ad0b6704143b84555836e242464e85548b4b169444688cf0fee04143cf86770b8623440d38b788b5b2a442d4c52315291696175810d036e167c2d2889d0f561df433b85a796f2170a2d2c59f0b4a1e5c3d28ca30edd16962d28a9305ae226a2d2c1ab034a1fea2cfc8e7020a1ff20b1c2d3050a058c63d4589888233122c3cbb70af907f62a3819303f915765558af5024a2ae2125c4db0a2d09261258249161914062c3891286371f4c3d881a90ef508be16482cd0aba14b42c485330a6a12dc117852509a21be42288501120e0c6c4a34501859a0b24086837b07aa14042cf810503020e0c558459f850220c4414877b05aa06fc688422f86f6148c1174501920e23f42808808863714b440f8cf708e206a4232856d0c660c6c4a7458987c2239c3fe88db08e20414198851704fa333a2bdc1d90c8115ce26a841a8ae3052469d456d87c2114454085470a2e064c0f9422f88e21254373822e8abb1394166882d11ea252c280892a8aab1df4548450186620602277c2d51a221ddc0d48346896f0fec60e8c2a894b1aac35644a1825a30da210c45718a509be1378420892f03cc0a1436f86de242a0aac43502a900861d4802086330df418c43b587461f121c7c3b5071d017602e8d7c832301bc5cd4145832205121a1c42918d10c2e185811a808f011c18f83910685121e0c98c4a84bf097c103427b8a9609ea22fc51d13950ce66508a890672098460f41178356045a201c2cd012633e411d4401832605020a8c105086a05421e7c3bb07b50f16105859e875b2424082880a87432b0c28b439f89c613741b4c25d09fd0d9e02583448377036c0dd410f80962da4087435188621a6a1a7c3fb197909ee13d8546869b2e1c14c41d185a207421a5c45104330f84619413397ee3534099821886570e8c1e743298c9214bc31c85c5051a1212191c4670a021a2c26f431b8bca34ea0b1c1630cca19ac2de85cd0bca2f4c69d87531a990c3e33585be85c310b465242df9a36248c1998932858310bc22f42a39916352a14bc4b11b0d09ee2a58311061e2fac2a2426f827a050c0ca841a84d7012c65c8344844b01fc11286b8847b176408280ff0f81082621a8c8483fb198c2a341b985a60b7447f40ab814202ac0dc413f81ce04fa0fdcd0d17a507c6017821f04ba1f920e7c1df039e0a4a0e8c2150581073e33e8486838b10d40808c2e837f040c07f881e836b040c07f8816835f0654176418799e6137a006c05d0019060621a810502eb2a7c1f841338b1204ca0b5c513056104561318c5a816b031c08a409d8a622e42032c0c91825018e21c839c80b3011c6a0401189fe0f04271400f86da3082006c1c70645002e22e844a80132594032849d001600240c08a248013002c032849d001e28b404e8a37001228d400180590742003451883bb00c602f4515826104ba0d6c18b8a211446083c1a786b2801b002c032849d001e28b404e8a37001228d4001805907420e8c1ae816b04c202f41e084a5145e180c18d86ee8017019424e800f145a027451b8009146a000c02c884d014e035c06c8a2514620e8c1ae800d1442002c1088a1f144e00fc60f81c7054200c43b48323062a0cac515834d145e17b4387400b80ca002451a80d7144a0364518800f145a0d741d1849d001628642f780108017002451a80d7144a0364518800f145a0d741d18065093a002c008c6cd07a5002e032809d146e003451084b701b228c406b8a25017e12740078a2d001228d44c68a1d08ba28cc005823f0486288c5148259150e0aa46a4400b82ee0d741d1805700222eb42b5800b069900460bb835d074616cc13781ab0af60d42006c00f145a002451a80d914620d741d180d7144a02fc05480a700ca1274001898d143a1e441208011001901960078a2d001228d4001898d143a019451084a302ea029c05480bf01ae03643c88a251462003412083a306ba00462f780b5002105d60078a2d001228d40328a210946027451b8003131a287402c83a102d605d4512416b9442003c04e8a37001228d400180590742083c0c380bd077605ac5184187801228d4107800f145a128c04e8a37131a287412e8263144628a40c386b28303003c516809d146e002451a8003131a287402c83a102eb212c12b81af146202f4517878307460d741e3831b14660d3422e85ed0c0606041e64065813a28dc4c68a1d04c2361c6318cf318be) (q (ReplayFast.packedGroup 6 0x5462540bd802a02f2018c01500610f8e23c83e284e7139c43e405b834a03fc02d4025804a0d2c13944b785a2112a170c2cb0876044a139c44512462484139892905c21eda24bc4510e55120e165843d0225009649188db124a00943db4469812608e2231c2c90625118627c8cda84e71394495425184a209ca1a1c0150686310c0184327802a0c9a225c4511979046e081811b051d111629588da886f156c23242d981b6321a14ccc71196d0a164da8a0108ba27fa0fac28503ea0b6414c442b8b1626ea209c2cd012608ea207c5130a2a13046818d1e881b1374271825d18c10fb646d83cb11c10fa62798c4c87cf1a040ec8c80877b08140e3c475038e1252123c43d0739085e1238217029e052451e43b38446296a1d6c02704750bc61748caf05e10e06037807514950dbe20983bf1a7d0d361f18c5886870fa41f380308617305405d81a085f3284c3388498858f139416342f788f6087426f40618eca12cc0178061014e080a141c0a501720f6a131c1bf020a1dea109c16902e610ec6a141d184ea2ca20d0c0df07b5058e2d58212825f144c25f40c3899211a4241408585ca13f202fc34d05f1009e16482cd0186058c02f8027010a04bc3e181a902a204bc08281a9036e0434548810503521e043d387a1099a16a2097c0ff01f6239c67786130b0a31da07dc0ff01f50216166881f059a058c02f80270ef606ac6778103198d009e01382cd104a009c4a2805f02c6009c16680c3059204140d48533104606dc0868a91010a148c54a812f050603040e888ec825f1f2c2668786810b04140d488d90f6a35b41a385bd04de249a02fc027059a208c0b1822112a223c4414812f00be332c04287bc80bf04bc1ef810502a235b40d085bb0b8618545e085950c2210442068d5102aa0fbc1d58381006e017c22581bd0abd058e164891302c6009c164890c82c70b2448382c9059a009c0b18263025e2022131c2630d02184c2c282f682c7200c29981630b020bde17b86130b8a325c5e987f718ee1e7a17bccef0b661a02151cc710d01058e1ef85cd0c1a185c340840d0686098c220816319c20b0a14dc1a707d9074626685ac82532ddc207411b8b7a09ba07dcb7b0211030e061811b03a20b2407d8129020a241a094c913011a2f4c2e185951392069c3d640fb83a2046c061812f01f604a45bd8c7e82532f4c2e18595139206943e940fb823603fc08287c28187046c0e882cd0592235c2cf88f111ce06a42158c310d02184c30685e50b0a165c2e2862b0f522e2c17d812902ae03ec33b8d6b0486030c22241fb85a6172c6ba41d1804e0b240e8890c8183069c07f80c083a3046c01382cd059206dc0e88951034a03fc299843103f60a0c0ef85a705250a0e4238bd3068e16f4137885c83f70a0c09581fb11d5074616482cd004e046c0db87c70f0e06a40e887c91b1604345e48127130107463d1828103be2f442ac85bb05aa2f040e887ce8237009c166811b10490a0e6c5810d179206d44c0411b859a20a416685330592202440f811b0c56183467783eb0d021dcc19783350afe1cda08dc11b0c1a33bc3bd411b884e0a0c221811b04de1dea08dc11b0ffd0a0e08b877a84fb0c740d6c42106ad050e22688dc8283050c07a802d092e050465380b9032a2af40c981ad06ad09be31585df035609bc5c541d18a6613cc2a281d11b4509be675846084c71fdc07f879e847b0f041bc41a384c60bba088c02d003a04420a8c12f020a0542099c0ad1a4a04ca0b1c90f12120eb40464133975e1a3a093c1b5020a1eea08dcc9d011903062d38bd2811b2a7c340408597a606946bb405f81820212013c2cd02c60b24166805f011a046c099802711d20b3429a8cd500be149c32c862f0a5e165c16488cf11ca167c09340278236235c29a811b026633541f081a3020a3354013850d185d068e08285930a4e141c47188f3051e06a463f85c30a0a055c096862f070a118c20e41338ffe1fec3fc852705c21dba093cd6b0b1231fa08dc407050214ac0998027086e049c08d41338a5604cc4088801103220343aa877482670a0429588130612194c2978b7f03462f042f280fd047a040c64e85190ee20b5429f8bd51a7605ec09941a38502009c184852f16fe07642f28103193a362c3b887371a76077c23f41278a5e17940938821100220643ba82d51715049e07f86950f5a1ef40d48d3a82370a045bf81a30236208440c81270ee9046e21887bd023625220e2c0ff086a07142868b7e811b0dac1f082cd1866362422981f3027a145c00c8471180a1bd41ee808d07b5068e4828435085a20120c0c94f085a257208dc1a5068d017e0c0811b00be113c1f081a2845f36341ce4181823608bc1668181127507f6269852483470b3429a836f06e609bc00c834507ba311437a411b8a6a0b3425b822f07c20b2408681b7023600b400e847306de09bc373852300ce068a08dc0150a6a046c1f08d6703fa11c46a541fd83ca11c416482cd036e043400a8535096e046c11783e11ace0a8c24a84990a4616c40d1ca850f71017e08d83e10a6a359c1668c2b08363074202805f064a068c37c8b751b16079469241a3859a14d40b1822f0592068a0d6c4b90571068e1f0841b1856307420283bd0df20dcc23b83a1030209f449e88df12021cdc277893683030b7c49988e10302) (ReplayFast.packedGroup 6 0x10b4081826f023716f4306870c804b1524392828112520094456829b0f6e09ec08d88fc804b009438784d1125a131c42889290a921edc28e81f7004a1c8c39085f70b8216ec31f86150b8e117c0fa82d105b615142a384eb0882114422c84a9094e249428484270816176c6bd83a9017e2ee2387c923004a2db438788fd057622b43db85f70b861844277c929085a13bc54b470f92520a042a487b70237248c216811a8bef18c4491429b8f6e203c49484310a92248c14d89251ada16f424b826f11f909ee15d827a890318342de85f7086a1202386c28f0a1a334a2f2c88304d2216a2b8c5e50b8a174c2b841e383ca078c018440f84c2365c3b484b10542103a1e2c24104161b720fcc1c104160f1412081f882e705cc0b780e70fa907b642f81ab106a07b40ed88768ce719cc033455b900e156c0d389108baf01a403380a50032048a2e5c5cb034e175c489470590ae21fa2cbc9fd140210244d44589936e0d6c4dc43238a1617cc1914351886214bc2cb83510b12335a0c3c0a7014a0ba2008cc630022061a37ec10d15210e5e06c80cd072d0cae1ac832a871b0e3429b46f98df21bf43c746ff831a063c65e46fd84d21e5237cc2690f611bd605d8bec8d6705cc3598170837706ec05b8b888c67006431946ef865a0de22bec03b0afa01a2371ca8b0c951b7e12a8c6e8d9b097c6c38c6e8d8f015c4fd46c58a6614c404e817103121eca361c3bb09fd1ade2688524826734f46798c6e823f047c3128133040511d623a81e309311ad621c8cbe8d631ac461e46b3831206ea358cb830d0103c607885168ce319c402846ad8a922d22355c3731a5d03de14480f689df0cbc608427b859609ea058c471016100562498495009a005219ec33b067a13ba353cb7302ad154e273855286c701445fd832f06c61b8a34dc913085a241a32cc1e103be196234ac1e11a31138627083d48aeb15d415b468b83c21a2a347c3f718011a2e0ef877e8c4b0a246b144a18242063c6b0840486e30dc44a043dd887212821cac6f5072a18941ee45538a4e07842a9467d843a01f2048c43d0122323a338c093059a10f4383866b8cd605ba1cec21d08d1003e0dc800e84f3024c166843d05b211a4209870702de086c10e8c1501ce09e434c87bf073901f621d8d2b00f9154e2a9873516bd0e5605d836d0ae60db41dd83948197032c4ff466b81ce2e02333c02f19210b3e01382ce87df0cdc1f74481820a0a4c2408c7c8be708545c24587819217ca2adc2f30b0d0d0e166855a80fb01f41a14127828e049a332c27f050220fa20fc1db11110d86198836080fb01e403e841e8c530b2c5b142f98c522142171c0bb172907fe07582f8802307fc008427b85c609ea331c861085e21522bec0d7047513c6278857c8cbf221c21688808cb320ec2168838845f16c411745db8d0e194a172c2e705c908be29a803b045d0ae62ed82b88ca713ec27c80bc8c9b1934431465189ca24ca326c4e510a9185e41e84e910a915563ca84e90f71067605e855505ce067226ec4e309ba13ec62b43278c2e1eda0f8c32703e200c231ec8f1085a239a214ccf512a210a44a3450189ca14ba1cfc5010c790dae1b58373073d129619d8030815b11ec0564235894a0cd411a45b78b6e0b7416b88cc8b6f224416a88a089c333041cd40ad864e02b403d84e083e307c42db463d91e6245416988c2815b0c9c26b80ad0c7919265e4859e846b08d459682d505ae224a321c5870f5d190627c8d1c869b14540cd834c8c7b11e42708b6109fd16de1b884e2815f01dc03e80a1015e16da31cc5990b7d130635284c08c6700b41a2462990c20f2c42a462581160f6a310c43d067d185e3e983cb0f71004600884de84bb097410f44e189be138403e8326876f0cfc38a4277876e068206fc0df04ed167e2cf8a028c0f134435d45f19a2e04aa2b8cd510ae22f4a2f7c1db108117a628483ee8bc300ec60d823a894335ac2508c7e8bb70fec2a345d983be24c22ebc1a50b95173e38382d988260b6423444fd80d200ec32a8d1484c7014427e8bfa837f098c0df87c28aab11642aa45cb901206ac41445c988423142005c3a5001516fe06485be870301c41c043c584820f1219cc4d106710896132822480cb05ec032400b82f6002a2dfc17b14a90c2629583088b73330c0c845b787b60e5a2dac53304650bc61dc83bb05e116ce2d9881f0862251a2d9c42d086a20a22d6c27f0b4906660cc81970a8d16ae35386b08b53240c16988e28b4b10d40828cce8b3f34cc4ff40f181e20aca022c045009205ca2c9c48f00290c06430842d10b10bf617e83008b1711c462e418798c6061a2c3c807034a06a43e841a38326068a2c2cbc90b62126a2bacd611b2d15ce2ba84e08adb0fec15c42e585ca02f22aec0270471156e00c808f04250ac615b82b107fa2e3a27bcbd10bc22f5227acbfb00a20134310444d812610f40b7427384e624aa0dcc4f509ee02f20a1c143113e050c0dc88ca8287050c169844d115d0c36186864c803f007c428455588ae02f21bec55506fe0df4535455596620e145374469859a11a21a6c1970809005600a834c826700540994487802a121a13dc01504f514fe00a85b680b3005402c4519802a199a08ac0150229141e00a868e8a0b005469c4023802a008a27ec0151a8113be00a8d248993))))) (q (q (q (ReplayFast.packedGroup 6 0x10c52e814d154a03a45c640438016101c02b8acb006e051c0678aef02922a94074804280af00dc0a3800b014a07ca01bc21b060e2c640108b1b074a002c052845d02f6015c5888037156e111c31185790e3a2a9432a89d0813f0e14690864680af008458d830716320d8c52e80570b7e0bd40ee405780422c6c0bd83071632117403783a5063602fc2cc859d037a182422483cd0a760dfc58f8b1709b2092404f856b00ae2c5201bc0ef0556048a010c9d1027e035c58980cd14ba00dc1838b19070a0ed42f585f90ac2008209fc3f91629035e2d889d08043033452e80d515de1c6455280bf014a020c01081470296101c020c13f1595002e1838b19017e078c58a836314ba002c5898385047d002e4e8836314ba0c1c58c80410646274406b8b0f06c629741838b1903c62c541d1831b017e002c57c85690dd5002e4e8800b00820fcc28b848f180908fe19586030bda0ed2010c0bf014a1c6404180210601078e1fc800b860e2c6458d800b08ba086a050c3f50619002e58d80a1162a0d8c52e821b00de015c1838b190636161c005830716320e9418d89d101ae2c3c11f8b0d06a2180c2f681e280172c7c1b88b0f01b62bbc02b831b060e2c641be86450c0617fc1ce81bd09da002a1cec31b0bda1d621becaef00de0c1c58c831b0b0d0dc60378057060e2c6418d82450b0e086e57780d181aa2742050cb1b06e2028458b89d101ae2c3c122823f04362c7a050c30716320e9406886010bf2158405081dd961e035c4e840a1860e2c641218245047e2c4458f8b0d06c629741bf86eb15f207241be8b13009a274406a80a103ba2bba1bec99b0c8e101c204814708022b2a050c0a901420c740188357096a03aa068c31b060e2c6405f83cd06fe297406883d3161d0dc604f836b94ba0d8e06689d086a30c6c18383d31631027e1838b1916360e9418d80bf00de0ff455b8053030a15ac04f85ff080e0f341bd837f06d50c065528301162d0c6e1838b19015202841b1831b163a0d7c4e88b1301ae033406a8041063a0fe45878a5d15de0d5c1fe83f5163611740bd8ab700a60dc41228b1f096a14141a84371860e2c641d2806f017e155c04f837b06fe101c1b5cb51162d0d461218b1109e62e6218dc363060e2c641a8886b095e2c4c4e8834901ae033458b837d161e297418d855f0bce0c621a8c363163e0dac58d837116260ff455b8053030a27441838b19074e02fc06b80cd161e2974122806f17760d421b8c36b16360c1c58c83a7017e274406b80cd01aa2c3c52e8aef070a0c6c22e83d086d70fe41b1c3071632274458a83590b622c4a1a8c04106360c8e1bd837f187e2c5a18dc6eb17922be2183c0d913a10c060a3814b1596039c3a1421b89b22c320f1cd7b09b22c5a0eec719154906060e38cec81630d8c2148301030218f418d84c701620c1c10d852d0d36078c57d82d503ba177c2ee86350b9a2cfc1918484816317f41b98307043602c45ff84eb042a1a6c1348afb05aa177c29e85cd0a062e1218dc63d06020d4410d82690bfa0884355831b09ee06021b1c5fd069610a21a8c3070d350c6e10d82210cb2217c2168704860f16cc21282cb0225086e32f85fd04361ad4214421b8cbe16cc2fe86ad04350b66674847485870b3411d8233011e19f210dc5b3059a109434d863d043610b4096895c84370b34096894e83c7252c216895883631f8407f878481e7172c18d405d8ab6190a007c2cd001e1c1c22680e700b9003e007847101d6017602e847119161a1c0f1839d0061017619d8370801f0174166843d012605c43438471001e03d406ec0f30a2d0176049843d005e00b400e833b04c60374270400f801e078c16c400f887a2d9c04982cd08e214dc343805d092a003c67c8307036606c436d821b017a0db437286c3186901762388c8b0d0e0b3402e8707089a039c161846910ea087425242c38d0e12441b881e280bb10f418381b30362104c36d84910436250429f8050801f1a1c2388093087a0b3424a8cf9060e06cc0d886db0372003c02e84be825b0b54049812d0bbe16f42e68bd319620b0a096cd3b17aa067c132844d082604b42bd42df886203fc33c81a70d4d0a46148863b0b86122416dc6110bd107ee09681fa83731b4c0dc42d189220cfa14dc4b104c2317a139c715003d055e6148154804b0b2c2a58b44803f007c3db8025125e24a40ab844512460b4440781a702021ac4492843905361ad4139835085370b4440789230f6e24a414d81571256111447e8b8b0902177a168c92312521edc16888fd035610b400f8025125e0a6c0ab84450cb610dc13983c906c62fec1b9892485a3120c00fc929124210bc0ab892b09ca111429785c511b6055c00f892a85370094497829b115a0b7446d429b91b6055c4958025125e0b5449488fd0dc2131c14087b71246040c639842d0aa6333c492887d0d6a0b7a0abc7b702ae236a137c1b71521055e140826f004a111449482d111fa15344918525020610b42688ccf18e62f4c5bf89250b86171431485950536203c43e81a70d6a055c1c3892085a30094497828105aa0b44688426f804a24bc13782bb11fa1edc46d82d50502248c49481031a210b46081892284df1edc45685f70b8618441378922853711142168c730a5e2494274847106d62482137c52309dd009601288da83eb) (ReplayFast.packedGroup 6 0xf0c23b81390ec104ee356845b077e0ee434c413994ee080c52f411785b61c0a03ec07d0e2100f6166803d0a922d8a01ec43b008e0b34038806f00e61c4401e8a411aae01f4522403d8e22011c03a806f00e604e401e8a65185a29d403ec1170ecd00f63f5843b008e2d1c09d806f00fa087401e86c502b100f621d856506ee01b409d8031168e01bc01e81598a4225d203ec2cd047208dc62786b2808f0b3403e854916c6024c0238089816201c4039815901121cb416386f6811301c403a8529011210420acc07100e61ca416386f2811318742e9861b18da3364378404780e201d402386fb0e8a31b42e8861b08221ce2023c07d0a92011c0448093059a01c403a816102b208c443a85e1188226aa0acc47100da2ffc11e84df065a339c27d819d051504a6381874b0e7e104430e85d318d902b6038807500e61c243a088f1128e32b461d407d80fa011c049874f0e221cbc3b3801f079602b408bc2d50e0102b621d80ad00e201cc5688add046208b412d8d59058502b61c785ae808f0b7c2a48047015a1d3c38887010ece01c40398c3b0ba218bc2b2873d0882045c34840ad85be152403ec74f00e201d403987110ece1c043a381291875011e02382df0a921fac047809302b234ac03e8375015a072c1d0415985be024c2a487eb01bb05145a886bd080a1bbc05c8418808f0b7c170838f008e0374016847906ee0c94176815909b206e401d84d3052106e628f84bc82b32f942da40dd80da0b7c2a487eb011e024c06e85b502b201f437a837882b30224049829905ee04e41ba81b916a503760ac815f011e0b3410e84db00622d0406e42e18a3e2d7216fc15f168d05560aa82df0e7a01d403884110c3a174c30c860f19de31b433d42df8d121ccc08186f705b730e463641558a9a1c0439e807100de31b431485d10d5216540aa42c1896233ca061ccf10c5a030a155c95b03ee2302151cbdf04750a6623d821d047b137c11e84e2852f0b9c59542918cda007a147c59f003d0a3619e8592827b350c31b813c84cf349c159425990be01040d387dc849308344c2423384b2094c119423f86121ea20b9c10d00762ef40b94229821a313c5a48ab48437029c5f0420f884a32fa0fdc43303be139419b829083e7095c36f41e38dfe2efa0eec13500c5073e0e781dd15da084457841dd841a082c57941cf95ce2b941078aea838f171414641c583be0a4c0e782db0b8506c60ef806282a3040c0d8414d9926018a080c5891375018e080810d00c503ee080884f01f61e32080c849006f0534331806301f214ac1408037109e2f4c5bf85bb0c9a185c5e0810110ce17cc0514101806e2184427854910b207d43c64037820200dc4224101829a215403180f910c21b245e985c30a9a09ec31788670c52216c00f8443058100de3c6854d02a2040403180f9052a00dc2dd8b3f10c2219c6b4862910b505463c682dd0202219a0a6c84900c603e44308bd30b7a177c0a6854d0a92213c4338d3b03561e320a6c06301f221245e985c30c221e3442c80b1011a2a5c42d832f16920e5207dc0fb0fcd01fe151867680c72164430878d0206018c0d581a7109e1f9c2a6862910b6023442440638f1a21640818861029a01fc2a481f5109e07140a8885b0896125c17f884512c2018a0a8c7e702a221220e2c85910c215240fa884f02031b2413d81dc80ff05343c688590206218443385270d62216c0e388450202213c2a6862900c709fc3c688610fce2d940e282df0b4a192c03f8387065e018c42a41c790c221643c6810310ce1ac442d814d038e06dc15d898d1311071e17081e2829b1e3442c8103152214840e38867029a0aec0f1c84f068e21220a6c86110b21e3408186b110b62a4442282bd0c521f9c5bc814c838f216408188611522148c29081c703ea1f9c42786e103bb211442c8d0105c2216a0e3c54910b2040c43081f51522213c15d88450b4e19e20c0c297030106f61908344831b0634250417b88660fba07fc0b901fd058e0c98c4881ff02ec17840ad88ee02b207dc0ff10c221243f381a5068e03ec02d8867096e216a0a7c0ff0862335a080c85905ae146c2938861016206ac33484410886216c1f0814f02c61f9c08083650daa360c21b85df0bc60e0c2c8862f07ba21520b1c43b185607ec424414f9aba184a0a6c5c31ae1052e266858513bd05263298d78827f0a2c1f140e98df21e32072c16317a1036e4f5852313e5035e0818299152d03560e3813281a3351424a40cf88e6126204fc86d1066078442140418d160102043c331003d020e0fb800080af250c502404b979215f2021c57f1b160ce40268bc680831e4c0ed878a806f19941474035880e2d2a010c0e51701000600089d080171604095400180d20dac0108b1b01a22bbc1838b1908ba0e9418d80bf00de00dc1e686010bfe18142b0859b001616fc0418001006a019457c89d116b22c3c13380868017010c55280d115de002c05281470296010201bc30716320e1401b8b1280870c1c58c802116360344577845d074a0c6c05f8033029e027c58980371a42020a01bc00b060e2c64054837b06fe105458b400b8042002c28a83071632101c01b80571596107429a8439008629740a5814d15de2a9406a80db161e033c024804b19262be411d8b1304520e1441b40cf8016101c01b80571596)) (q (ReplayFast.packedGroup 6 0x3044197801f00e223e4140894d0fb202c467f4071899a03ea02dc01f07aa2f1c3244025804a016c1bd801f02760f2c1ea807108fa0ccc691833f1a5901c602d801f128a0cc403880b10f9a04e4441407180b60dec09b895305b2010c102806300b60dec09b8043003e22fc4aa80830a4601c209dc0b10f9a016c09b801f117a251c13f81030662333a09cc137020633fc641827f0bdd016e02d8483126904de02d8025059615345a2893512a204dc2e188ef128a2f4c08187cc826f17d401286e1098e007c1b0894480e70b340254025921a01cc4a880630f9a06ac01281df1abe23ba098c27f05ae1562039c953003e016c0398883001e24d4012853912a20bcc051821511de0b545fb85d10c5e33c43e640738262255c11082f300e6018c0ed84f711dd04c629c8024825b1394293865d038e1402093c335003d016e4778127121a209401282d500b61f32093c7cd024e0aec08681b5104a05044c4803b131a1a12093c95101621f34412812718ee16042de806f0cee22d206cc0d916b504a606c83ce82371a5420f411783ee020c2918aa6822b09ac38340f5859a04b2073c4d316d9037619389fe80db1ae403683b314d101f605881e100f90336058894711e2040c0ba4013979216c424c4007800e004a05ac0070169019600380648187001c2a740c1800e15aa056c0070aa1026e003826c81330fb4478409795aa2c8415f8b22812b0cdc0ef84e503f6142c2868489195605ea044cbb5046501f6273832880eb064c0ca8cbc804b255c3e6854912a2009403a890c804b25443e6807d117e09fc058894511de255c00f80c119fe20941988025126901f63e6874912ae01f413d88ef104a03044a8407d921a255c2a487cd12a201d60fa894480e71794486407183ee0a541de814a80df040c08d406d8d7208941138afc80930d6400f404780760b2460b8bc9047500f60588308806f09a40314007806e1d9c00388f10a92001c0aa86ed0de607d433d4007800e00f416d86a1020619ba01ec04700e201bc01e8946808f011c0a9858f178231b2023c00702aa01c4384869d18da17442ca814f0cfd00de0aa80370e2100f60ab8c6c806f01c4039874f006e054c2c78bc118761c0201bc6a9000f055400340318206251a003c031000e01c402380370d9e00f45f34047800e1b44376807100e6011a01bc031006e1c02023cc2703b61aba01bc2d5006d00f636b86d1035619d201bc07100e60b142e685df15f600da018c031000e1b64381807100e634dc365403180da01c4039803119ce00f40238cbd19b635bc26c8ad30092061c08a8ac1032201c4039838f15a211743a7404985ce01b405e807100e6064406689a6808f00f40038031008e01cc03881910076269a023cce700e201bc5a184db09b231bc0cd8d9309920dbc0458a3f149e0ffc2628c79149100f60188007007a136466d8c6f0262364a01ec031008e339c2a48539013602640378073007a105c0ca8131028a06bc62486ef0a2e28e4073843d0a6e1354004815b14ce294c278871c807b01bc0398cbd19b635bc0c982e90832298414f84d50a2d00c62a48007006200f4024800700e201d40398acf04b615cc03a807100e62b3c003804916de075c0ea8b43159a13cc56c876100e201d4352852315c2128c5714049800e00c42a4807100ea01cc6378049159e2b6c5a1825d09ae2b340e4816104a22b245638ad704160bd43574049800e00c4023c549007b05740af8536806301d4037807314ca0e040188cbd18de04c426b840c806301bc03a807314ca0e045b78193005604f2003c07500de01cc023803d011200c45328381000e32f466d8d4302c603d430f40078092011c018838100de01d40398a65000e29d469a8486800f01d4018806f008e01f453e803d0702051451d808914f6001c04d8097013214ec389870305a613c408e407d80fa012401e804700620e040a2808900ea01bc53d81a314ea025420283e505da354c67d8a5914f211740568750812b01d40378381028a28ec0398a6506d2025404d807500de127425d87df14bd01f6166804700ea01bc01886ad00e6299421e8d5700fa29d2024c03d008e00c41c0808901720bb42308049001e18cc4a0404980de01d40398a6501760e0405c82ed01ea312465d8a750c3e01d40378a7b14fa30d4610853b0eb61d843a887130e621c9c06186928063022401e8031017602e467383c105de01241b680dc8063022401e80470062045c1668191025204e436d8be5026d04e606e8190826f0bb401680e717121c1c1bc412984ae08da08bc047032202241668cdb022e2f6411b411780de011c039808919b601f45314031811200f426c8cdb006230b40248c490832092a024c08919b600f4023807100ea01bc5268a4f148a14ec09440318112136466d8047059a01c40378139087a355c0188a4d149e05c4522853b01f2045a018c2cd0fca0bdc023806d031204dc3af8031009209e209cc089007a34fc5a884150dde03740448cdb008e01c403785b9148e01c4037834d157a291411a81428113011c038806f011202940ca818f02d2195c4b44089807a011c038806f00e604ec04483bf1b02116c016832d027e06bc5208a4309b20a7c637408987020bb462481310056145c09c845b0a920224238874d0e161ce40fa868c827301bc03a80bb078e) (q (ReplayFast.packedGroup 6 0x1cc3f687f303b61dec05880d680e7018c02382bb0b4a082413f81db10dd01560038047037e0aec40f87c3117219e42e1858300e500f600381bf007a0a4c2e1858300aa207c3e180738256069c4a34055800e06fc01e82930b86184434080870b06001c0df805512721ee409581a71029015600380ce807b0cbc01e80470a46076424d403d80c6046c01e81e9000e043402a81bf035e260c6c68aa080ab011c0f48007021a148c4b18aa30e6e01f4341403d83d200f403985b100a901ce003810d037e2a7202ac007021a06fc4c1403d800e011c15d809f026e16b43ee40078906044c01e87d3000e057c3eb4007807a02c403180070b76170c30880550f2a15540ed823e80ab011c15d879d0f86148c2a68b4702f6010c106852907be1f6419781d70a1d001e02382bb007a1e743e1811300c6153466e8795168e05ec02187d9000e182c0ea40078a3a018c0fb83df0a5209fc2e380550a1e05c414e80fd020e11ac2368183000d00f602382bb007a184c2e280731172040c5e9889a80e700f430985c500e618c44a3407380c600f430985c519ba044c1658047057601cc3188881008602240d9407380c600f430985c519ba09fc089814b020607ec444807307aa021c0ab833f1419052e031803d0c2617142ec894a807b044c0e2803d0296252c4a3815f80c6011c29183d502be06d40ab833f1675071602382bb029622e201ec1130596018c02382bb0a9a00f45a3817b008602240e28cef036507164a380310d0106ce4a681f7008e148c1ea81570b0a276a01ec113036600f40a588808367239c0a5c103039100f603181db022613a401e411392661ee408181130d020842089c047057622c43dc893302063232067c083008e148c089822f019d037e02380a98a462d72021c0470576010a02ac0470a4632dc664850e808f037c02a810d008e26242d88d8d00d2019c5568ab1015200740248357155d011e0a58607008e25620cbc049155d011e0238055037e0434031860703be049c54c88851559011e02a81bf021a181c023414b80c61aec263860700aa037c0868197008f252c023814a832f02c40c787d7105a069c005418f824e07120a5c055021a181c0f48ccd1531011e023898881ff03fc68540e5891607fa06fc055037d02860c7805e813300c466740959162025446240558142120c02a81b300d20262050c0a100aa067c24187b90f8602c4193808708ca18ac306820c814323c43e9854d0142052a04cc09900aa02c40cf89ff0016251c06eccf712650286018808d128d026624183d480cb06541f28c9880ab120c1ea806305961534189805516b227fc165854d0626120c02a81d904ca149426380e50131015624182cb0a9a0c4405083d501be149402a833f16d2122c08789ff064e073c0cb868f02450156050854d0a4a0b2c18980df09060f541888255028e0bcc13983f901ba32e468485670ef2000402a83d5140227fc502824d136a019431c40dd87aa09cc1fe81cf01b9037e165854d0626028413883110cae0d0c5ab40a18a9a0b2c188831304aa2e5c24180a10596153418980df067e09cc1fc89c3050a217a050c54d05960c441898483173e02845b4810f0425028635d8499059615341898bef0906037c28980a104e508462a6814a841b15341f883eb029606fa0e7c54d150a305c2314181931e09244c14131828e043437440cf837e044c182810d1302033c47887a9034e1ff2067c3030dc2043465f8113060a018c09882fd181e261c0c0898b039e31d44c789470422071c0da808d1306256c4ac84cb019d073e370879d05ba1f6a0c0c98b0fe60b744184131930205fc0c081e904b2260a037c063039e096410b806f036a20b2037cb0716160124584405f99be0f5202dc1b701e61bf2001c2270162000c0e3894d123600360d5800a8007131c0da8003120e245c08182248007131c0da80b1044e2db400181ab0016252c4a7846f0b0a15fc6c5805f01a226d445c805b0376317419e800d0b19002e081806f0015017e28d827f05ae04c4106805e844f131c4a381b5038e040c4ac895b044b11bc2c2857f131203ac5c0421d803e2cda10cc9fb0b1a0c2c00f41e18106008a0ebc4670925075604383ea812f09d407480970f51072e64d81408313127c2518a0500020984361401f9406007c4ff4187809227ea067c17516e9005623886870029009633080ce804705d401281870312008a0e4c433010e0fc2092cabb024a2bda0e3c1b900c505160ba8144831f13e40c78542803f0d7400f41b9899a007a0dac4cf003d06be1af801e833b0d6c00f419b880e10fa0cac40705d9009620e80248327108c012419186e600920c7c455004906262278024830f114c012417b887600920bac3e1004903d621e80f4827b064c09e40bd80f602f20b8c51d16f9001e029800681e30a2407841538882054a0b1c34b0049057e199801e8203040400f415b83d209ac2d88a850082270a0acc4510049055e1e5801e82ab0edc00f40cf8676033a0a9c443029d054644582691235047e13488aa805b00ac00c802d023d053e10c8024829718a40124145883600920a1c2950b6e16a2048c093004e0a8c11d80911816098a0a0c4ad0a2d04fe0a88626817b02f42648d1282770a845c7413984822fe209bcccd0e0903ee3438ac4810710e40124071898e) (ReplayFast.packedGroup 6 0x1414a86dd0b4215845d48a6d14d601243ae8055025229ca004c005052a2aa400481f91531007e00f851f002607f200fc03b000a149462e87d50302010a00ec3f907fa016400f8b4f000a0a5403e8357003a0c5403389f9132e28044c4803900a60614070811d0aee030c0e081c30002318c4f240599386007c3394021800a0fec0908021028a01940b4402b800a063408b401f800a02ec0e28574800f0a140184005800e02541fe83fb07ee03b4015801f0a3e020c1398021011218cc085833f024602dc052818b0332069400281e1193e324c2cb814b00b205a2041c0950056001c1fb8283043605c409180051816053200fc00707fa025404180a50506007a041c0070a4a14cc29880ed173a04dc021402b800e0284141812300562e7410d80ed07fa025410080830a4a07242988533024a04fa041c00701420a0c09180ef012a349c1fb8b7502e2086c015820107aa147c2468c93027e2d2404140a1800e0ff404a828f04e6147c268848b1afe349c0778123016e02e40cc84ff02c5020e04a84d3156a020a04bc597032502562eb80068107362c0038d7f029901ae13981af0095007e00f8055030e01aa028c549035900fe06c812919b500be1ea8154804b0f54041854903220282003c063005e001c021809700a200fc35b80250fa5014602a85b10076305c0348bc900ce1954053801b048e08041938031192900fe04b8007008600fc06781a9008e04540284047819e0b3411081a900aa0c9c0128003150a265c4da810f00a605dc064827313f212cc2578001140a0e9c12680c10abe0f5c04a8974807f025c02a802f008600fc04883271182256413f8046812f00bc003804307aa05c410d8d8d035e10f406b8403007f07a442f89c2805f001c021802f00c6003421e803f02e2086c6c681af01ae100c04b40d789a2362c60f858c807f003406b86b709a2003c049803f019e163206bc05f0116025a006c0b107aa01540ab8327001a24ca04bc0cf03d2010408d81ab15d226344e140939b16003c6448bca811705ec5fd8051063e0d9a02fc4f503d100fe01d811f030100be06f811301d610b4003804300c6009435b80fd024e077c06b40258a6214cc28f84fd0005001e01f800707aa01540e980010d9a097c4fb814302cd001e0128063008610f401f8101000e2cf41298207176a081436d80a7017627dc01783db06ae057c0a981b900da087428f81610a6e05940ae8a85012d001e21e80071692024c007851f0bf607243338398800f000408080cf13ee29fc0af815303ee001c06d4025808610f401f8b6d01ce1b3435680cf004a018c6498ab50922017c6b2827280bf10f414180ff0c960f6c02f808b032206541ec41d383a6018c49f81f71161074e0ab82ab00c5074643a84d3160a018a01fc5b100ce00fc0e8887509a5074601d80430caa060429241638202058a020c1e9008203a457e41cf87aa0c9c02a413f821a03cc09f814b1521058e4fb805702bd00466c3801119e5021e0438157128d01ae597806b13f5050e0ab814302c622ca0b9c0cf0299044665e829f0a2d039608880e506cd04260898127010e042208fc5310a6605ca003c007023d07260038218812f001c04b4151800e05420a1c007028501c60038070838f001c0f6405d800e01720e2c00705c5068e00381a28377001c63241b7800e078a074c00701d106ce0038d4e835f001c37141a9800e06ea0d3c0070add06960038be48303001c362417b800e173a0b8c007061505b600382ce8167001c0594167800e0e7a0b1c0070b6d02ae00380aa82bf001c2d54153800e1a7a0a5c00708fd031600380c4826f001c0b640a3800e028a098c007197504960038ce2822f001c5df4113800e241a084c0071201041e00382ee8203001c17540fd800e245a079c007036d03ae00387b081bf001c45540cf800e09d204fc007057902660038878812b059c29b408d800e03ca044c491110900f601e877480ff00f440f405b8be21192008c1d3002101564ff805b00762f2460b83ad00a901f665c835680e72e04135848b01d5016e4ff803b14e2263457b86550b622f240348c1715622ccc58180a71652049438d85d707fa0fec2b18295166a2ce41fb85ed178a0c5c1d78353078a12746cb800080ab001c07481d08007001c0018a028097327c0804047928e049c4a380b1013100f6058803d1296001c483810d0f8606fc0d28047036e26042918584808f001c137403d807a251a013c0270a6d00f601e8007120e06a44a7806303be06dc08681bf12be1afc14986510b861654473810902c500f60038907035200f43288153008e140c02582d511cd012e0d88558808f001c48388e705aa15c41874043800e010a01ec527007a018a021c1bf00b500f60ef81bf0d7d001e02a803d0592001c2a681bf009614dc02180df07ce020a021c0470096148c01e858500e6001c0df82c9021a018c15d8043011206040ec8209010e22c449f81c7022d012e039804b00fa09fc2d28087024e24ea03ec007008e06fc03182bb0129012e0398007008e06fc01e82c900c60aec65f804b010601fc46281b5026101ce0038047007a018c15d877b0fe601cc41681df024e083c06b407380c6011c00381bf007a0b2408685230a9a14dc2c2898f037220bc0218083011a1ff201ec00700c6011c15d803d00aa)))) (q (q (ReplayFast.packedGroup 6 0x2f2400e80670032305c32a898d0076006c29182a5004706540b4816d047601ba010c0010a920fe42e486a5053e32f200fc00102b205d408840158002007c00e8bc90036148c2a4829518220fa407d84710b1609f406a887300e200546aa8d31195233a426e814f00ca052401a80bf134200042918a1701b6277c50a89ad074604e200ac00107d2148c06a847100e230442c58b81003621cc00e804d0a9209f432080fb003e2f2414a81e7002a14641468221004e1af45ff815917ba02f40ca819b017e051c03185d502fe26b401980810ac615e432789a0803f000400e8523019e06ec11581e51aaa304423884e3051a1b9a00ec0a90001006e2a48296802f03cc08681bf011a2602009c0010a920a9409a80cf03522d1c046842a802306a40f981a702d1001e00082a5081e31ba002c09f0001000e00085230521000600085b1000600042a480110d6e09f4002800716da04cc5c983f309160a1c13382e702ea01946748c630922165c1c8855d019e01b400b4007800600040088b6d0916001c1ea805500e6004c193807d1311001e002800300022db4003801109160cf469382b4802f221c3ca888103ea0262008c0030a92001407380850002042c19f80431692087c6d0400980ea0652003c001002e00a41a2800700ee01ec03c800100062db43518491037610f448e80e500da02ac3428696800f00a400b83410003001c07c8001001201ac139819f0022000c00683db01a60a0c1ea854907e605d403281690b2e05b41c64011800a000c00380f90002002413983d5001a06841ed80d3015e004400d82a916da2e4c0a08d3c8037000c5b68005197a31bc1fd83f305360acc5c9804f05120eb40f8401180060014008834f056d004600180050c4a00040048273001a0f6c069806b033e001c07c8011027a05a40df4011800600341ed80d305060f542a4838d02da05a40ca8024801300040018549000a17241fa83f90022317465e8325027a025a000c00700062db42a4800501c600fc02a8001084201841fe8011056e0c94172839700fa0c9a000c00316da2f2460b803b001200040348067014e006c160820319b631bc25683f31b390026001803f00aa00740248008803b010c57f8b25028e082c01c4009800a0a545938b0103f229b2003c003001200fc02a80070caa065c556400780062db45e48c1700761954030800680132624001854919720044139800907aa08a443a401180062db402884af07f2336a004cd09021a000c2a4802f00d62d240f580091385003622b83bb19b500260e38020800f002400040038086001c008801d0006001400682ad08ee099c002400d800a05ac1fe84c480070074003800d0022001415b801f035e06a402a8003064e024c0488020800700440068007003a007c0d780550352001415b8295000612cc1398073131227ac4fb80cb048628144cb83a701c2060c056401f800a0acc1448d61056e007c5428b810046000e00180628047147c26884b31b2a09cc02589c307aa2d240e3401f803e147c26880211692073a010c0cf0081007e03180050566356c2928d1f0a6214cc06283550a0e0344022801f02e2011c04580ce803f0104047823a803b007400f8011000a001c1dd83db07aa0a0c0d7847701a610f429b80f1013a05bc5c0819503220e6a00fc00d003e004200ec00d0022007400fc533059a149435b80cf03d212c40a6401d8022003400e851f09a212bc13986210a6d00760038011003a0ac4002401d8022003425d828e800f0074002800d0022001c292828f0a6214cc00f802107fa0ad4144812f0366068c6834021855212e200fc007001a0fd4147400780aa0034008800509a2007c0d98007004212cc1578273150a06f40ad8327059a32d2010c00507ee2a6a003c01f03660044268800d0396008454283fb000e2622010c055064e017c02c401f80221344006826b04e60fd4268826b04e612ac259851f00aa00146ca8c0102e62d2417c80471925007610d8283020d00360088043007600742d88d8d0caa0154123832700fa2ab40438109001a24e200ecbc91b1500460088bc90086001400e8989052a007c1fe83f90692265c50089fd00a603840c2811d075615e40108277035e086c36189eb136a02d45024021800a004400e80b3003e0fd40e6802113f20a544c483fd132e03841fc8a01030a04742bb85f9069227f418c805480430c740268c07051a334200fc011004209cc147801f092218ca010c005003a262414a802b07aa26d41bd843d004627e41c58393004225d408c8996804700ac4da821b003a0f5438385a313d6031c3618a05048a27ec1d880230022317c000805702621b040a889f702f23092011c01d0022001407b801f00560f540b4843d01a60e3c5ad85970436008a00fc273051e0b44248804d0216098c0f7401d800a00440168c4e8023007400f89fb00221494501828f0a6214cc0ce802b07aa06244fc89b500ba0e4c335809c8023007c4e1801d13f61b1c28f8011021a3424039827300d60f5410d82831692087c2d186c3020e27944f58a0513ee093c11180c7076205e417a809a8023134c021801f1312004402c807d02f605ca03ec03107aa015408180dc80b3018c64981710352033c02a8671064d004663180111af1007e00f8c170a2216c403480a71b2e074201cc2410076) (ReplayFast.packedGroup 4 0x30445ae832f03b23412002c005035602c4005812b00b601fc2c08583079233dc2de85e3000e24cc149800f03b2022a002c063128e02c40028959001b06d40c7400598220cbc066400380060012000c523000100260898d5f129d001e0898881006e0bea001c0010042002400182a5000e0fcc65e400980020fec1538cbc800700840098405001a00042918003002a18cc0ac8009110a09ac2d8801103b9004e0008003002a221419f85b10a460fdc39d800d087a004c031400d800616c400b40038002008400d85230a920a540018d8d001a06dc1ea817107b6034c00a804b003a3174439801f0012009428a83f3197a0a9426080190452008a012c0010006007400f8c5d0012006c43980210a4636340db804b002a00341ed80d302e20a5428b8007050e04ec00c8a07004707a40b4822102fa052a00ec0210a22144c003801d0ada32f200ec0010042001c0018015001a0f6c069817107aa06dc29185491b1a0a5415384050a82130c00c822903d20884356817d00c500660008523000636340b881dc80070004010801b0a461524001803b131a195460b80671792006400e80250a22144c00382b9054e10140118158804b00040108003179200740338019182e19544c6803b0036148c00f8025197a0fcc0038022804b000400f80210006)) (q (ReplayFast.packedGroup 2 0x3ac00380e9001313dc3d44007800a000c00387db01d603d43d44007800a00f40038435020a1f5c002803d001a018a003c77b000b00140818113006206ac00380030016252c473800903b22d72005c0630226077c6af88e6800f00140818003129d001600281130162018c003800d01f9001e00281130162) (q (ReplayFast.packedGroup 1 0xc3ed800b16ba07643d48d5f0712023410a80a2801700140754007800600143ed87c30fae06c400387b9141e10cc0964007800a1f5c00187db0362) (ReplayFast.packedGroup 0 0x10016000c00287db000e1e5403180e903b60022003c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18311 : (runProg 6 (evenMask 217) (s18311,get4 s18311 0) p18311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h93 h100 h107 h108 h117 h118 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4981 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z6845 u4 4) u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u107 Z2230 107),Z3690⟩,⟨⟨Z268,(R (R (R Z5274 u56 56) u106 106) u120 120),Z268,Z268⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7039,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2579,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z453,Z5602,Z453,Z453⟩,⟨Z1639,(R Z7524 u28 28),Z1639,Z1639⟩,(R u57 Z2939 57),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z6733 u4 4),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1931,Z3433,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5020 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z6888,Z1076,Z1076⟩,(R Z2346 u125 125),Z3752⟩,⟨⟨(R u71 Z318 71),Z5432,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,Z7090,Z1369,Z1369⟩,Z2620,(R Z4083 u106 106)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1694 65),(R Z7633 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u124 (R u108 Z3116 108) 124),(R (R (R Z4501 u56 56) u100 100) u120 120)⟩,⟨⟨Z761,(R Z6762 u4 4),Z761,Z761⟩,(R u7 Z1981 7),Z3500,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5094 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z6920,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2401,Z3823⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),Z7295,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2663 u123 123),(R Z4172 u84 84)⟩,⟨⟨(R Z649 u93 93),(R (R Z5751 u56 56) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,(R (R Z1760 u100 100) u106 106),Z3257,(R Z4623 u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z6795 u4 4),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),Z3568,(R (R Z4863 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z6972 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2477 u44 44) u64 64),Z3880⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1579,Z7377,Z1579,Z1579⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4330 u106 106)⟩,⟨⟨Z692,(R Z6131 u28 28),Z692,Z692⟩,(R (R Z1844 u4 4) u44 44),Z3373,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),(R Z6817 u4 4),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u121 (R u107 Z2121 107) 121),Z3616,(R (R Z4911 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4988 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z6856 u4 4),Z969,Z969⟩,Z2310,Z3696⟩,⟨⟨Z287,(R (R Z5300 u56 56) u120 120),Z287,Z287⟩,⟨(R u121 Z1277 121),(R Z7058 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2585 u58 58),(R Z4019 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5616 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1649,Z7550,Z1649,Z1649⟩,(R u57 Z2945 57),(R Z4443 u112 112)⟩,⟨⟨(R u71 Z733 71),(R (R Z6738 u4 4) u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1946,Z3446,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z6892,Z1088,Z1088⟩,(R u62 Z2354 62),Z3757⟩,⟨⟨(R u71 Z322 71),Z5438,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z7118 u28 28),Z1378,Z1378⟩,Z2638,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z7692 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4515 u106 106)⟩,⟨⟨Z774,(R (R Z6769 u4 4) u28 28),Z774,Z774⟩,(R u7 Z1990 7),Z3506,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z6925,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2425,Z3833⟩,⟨⟨(R u7 Z343 7),Z5502,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z7314,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2669,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z653,(R (R Z5773 u106 106) u112 112),Z653,Z653⟩,(R (R Z1764 u100 100) u106 106),(R u126 (R u124 Z3291 124) 126),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z6801 u4 4),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2030,Z3575,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5208 u93 93),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1193,(R Z6982 u28 28),Z1193,Z1193⟩,(R u57 Z2509 57),Z3885⟩,⟨⟨(R u65 Z421 65),(R (R Z5550 u93 93) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u93 93),(R Z7401 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u62 Z2792 62),Z4346⟩,⟨⟨Z699,(R Z6715 u4 4),Z699,Z699⟩,(R Z1897 u53 53),Z3380,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6821 u4 4),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2128 121),Z3642,(R Z4927 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5002 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,(R Z6862 u4 4),Z983,Z983⟩,Z2320,Z3713⟩,⟨⟨Z291,(R Z5420 u93 93),Z291,Z291⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7072 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2602,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5633 u112 112),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1655,(R Z7588 u28 28),Z1655,Z1655⟩,(R u121 Z2961 121),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z6748 u4 4),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1957,Z3452,(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5055 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z6896,Z1108,Z1108⟩,(R u62 Z2364 62),Z3763⟩,⟨⟨(R u71 Z327 71),(R (R Z5461 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1389 u123 123),(R Z7132 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2646,(R Z4140 u84 84)⟩,⟨⟨Z620,(R (R Z5710 u106 106) u112 112),Z620,Z620⟩,⟨Z1723,(R Z7742 u28 28),Z1723,Z1723⟩,(R u126 Z3202 126),Z4551⟩,⟨⟨Z787,(R Z6780 u4 4),Z787,Z787⟩,(R u7 Z1996 7),Z3524,(R (R (R Z4835 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z88,Z88⟩,⟨(R u71 Z1158 71),Z6932,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2439 107),Z3868⟩,⟨⟨(R u71 Z363 71),(R (R Z5514 u93 93) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z7338,Z1553,Z1553⟩,(R u124 Z2694 124),Z4203⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5820 u56 56) u112 112) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1790 u43 43),Z3322,(R Z4671 u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R Z6808 u4 4) u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2054 u56 56),Z3595,(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5221,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R Z6996 u28 28),Z1222,Z1222⟩,(R u121 (R u117 Z2538 117) 121),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u93 93),Z7421,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2849 u53 53) u56 56),(R Z4379 u93 93)⟩,⟨⟨Z703,(R Z6719 u4 4),Z703,Z703⟩,(R u117 Z1903 117),Z3388,(R Z4738 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6834 u4 4),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2162 u44 44) u58 58),Z3649,(R Z4959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5014 u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),Z6884,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2339,Z3737⟩,⟨⟨(R u7 Z309 7),(R Z5426 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1363 u28 28),(R Z7085 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2611 u118 118) u122 122),Z4064⟩,⟨⟨Z514,Z5642,Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z7592 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3029 57),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z6756 u4 4),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1974 u118 118),Z3469,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5063 u84 84) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u118 118),Z6905,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 Z2382 126),Z3780⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5470 u56 56) u106 106) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1393 u123 123),(R Z7248 u28 28),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2655,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨Z629,(R (R (R Z5735 u56 56) u112 112) u120 120),Z629,Z629⟩,⟨Z1732,(R Z7760 u28 28),Z1732,Z1732⟩,Z3211,(R Z4567 u106 106)⟩,⟨⟨(R Z808 u112 112),(R Z6786 u4 4),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u71 Z2012 71),Z3551,(R (R (R Z4856 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z6940,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2446 107),Z3876⟩,⟨⟨(R u71 Z367 71),(R (R Z5524 u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1564,(R Z7356 u28 28),Z1564,Z1564⟩,(R u117 Z2761 117),Z4251⟩,⟨⟨Z680,(R (R (R Z5840 u56 56) u112 112) u120 120),Z680,Z680⟩,Z1819,Z3333,(R (R Z4684 u56 56) u120 120)⟩,⟨⟨Z864,(R Z6812 u4 4),Z864,Z864⟩,(R (R Z2080 u112 112) u120 120),Z3611,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5244 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7022,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 (R u117 Z2550 117) 121),(R Z3992 u76 76)⟩,⟨⟨Z440,(R (R (R Z5578 u56 56) u93 93) u120 120),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7491 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u117 Z2865 117),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u7 Z713 7),(R Z6726 u4 4),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1919,Z3425,(R Z4746 u76 76)⟩,⟨⟨Z938,(R (R Z6840 u4 4) u28 28),Z938,Z938⟩,(R u108 (R u107 Z2220 107) 108),Z3663,(R (R Z4969 u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4983,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z6846 u4 4) u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u107 Z2233 107),Z3691⟩,⟨⟨Z269,(R (R Z5289 u56 56) u120 120),Z269,Z269⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7054,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R Z2581 u58 58),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u26 Z456 26),Z5607,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1643,(R Z7526 u28 28),Z1643,Z1643⟩,(R u57 Z2941 57),(R Z4419 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6734 u4 4),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1936,Z3437,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5029 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z6889,Z1077,Z1077⟩,(R Z2347 u125 125),Z3753⟩,⟨⟨(R u71 Z319 71),(R Z5433 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1370,Z7093,Z1370,Z1370⟩,Z2623,(R Z4084 u106 106)⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),(R Z7688 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u124 (R u108 Z3117 108) 124),(R (R (R Z4503 u56 56) u100 100) u120 120)⟩,⟨⟨Z768,(R Z6765 u4 4),Z768,Z768⟩,(R u7 Z1984 7),Z3501,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5096 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z6922 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2404,Z3824⟩,⟨⟨(R u7 Z337 7),(R Z5493 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),(R Z7297 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2664 u123 123),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z650 u93 93),(R (R Z5761 u106 106) u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z1761 u100 100),(R (R Z3258 u123 123) u125 125),(R Z4624 u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z6796 u4 4) u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2021 71),Z3569,(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1175 71),Z6973,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2478 u64 64),Z3881⟩,⟨⟨(R u1 Z398 1),(R Z5541 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1586,Z7386,Z1586,Z1586⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4332 u106 106)⟩,⟨⟨Z693,Z6395,Z693,Z693⟩,Z1871,Z3375,(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z897,(R Z6818 u4 4),Z897,Z897⟩,(R u121 (R u107 Z2123 107) 121),Z3618,(R (R Z4914 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4990,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z6857 u4 4),Z971,Z971⟩,Z2316,Z3707⟩,⟨⟨Z288,(R (R Z5304 u56 56) u120 120),Z288,Z288⟩,⟨(R (R Z1282 u90 90) u93 93),Z7059,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2589,(R Z4020 u76 76)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5625 u112 112),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1650,Z7559,Z1650,Z1650⟩,(R u57 Z2946 57),Z4447⟩,⟨⟨(R u71 Z736 71),(R Z6739 u4 4),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1951,Z3447,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5041 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z6893,Z1103,Z1103⟩,(R u62 Z2358 62),Z3759⟩,⟨⟨(R u71 Z324 71),(R (R Z5440 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R Z7128 u28 28),Z1379,Z1379⟩,Z2642,(R Z4124 u84 84)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z7695 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4516 u106 106)⟩,⟨⟨Z777,(R Z6773 u4 4),Z777,Z777⟩,(R u7 Z1992 7),Z3512,(R (R Z4825 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5120 u84 84) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z6926,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2426 u43 43),Z3854⟩,⟨⟨(R u7 Z344 7),(R (R Z5509 u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),(R Z7322 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2670,(R Z4187 u84 84)⟩,⟨⟨Z654,(R (R (R Z5776 u56 56) u106 106) u120 120),Z654,Z654⟩,(R Z1787 u43 43),(R u126 Z3294 126),Z4647⟩,⟨⟨(R u65 Z845 65),(R Z6804 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2041,Z3589,(R Z4878 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5209,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1205 u56 56),(R Z6993 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u57 Z2521 57),Z3886⟩,⟨⟨(R u65 Z422 65),(R Z5560 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1601 u93 93),Z7409,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2825,(R (R Z4358 u56 56) u120 120)⟩,⟨⟨Z700,(R Z6716 u4 4),Z700,Z700⟩,Z1899,Z3382,(R Z4734 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z6829 u4 4) u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2157 u44 44) u58 58),Z3644,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5005 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z6864 u4 4),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,Z2332,Z3715⟩,⟨⟨Z293,(R (R Z5421 u93 93) u106 106),Z293,Z293⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7073,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2607 u118 118) u122 122),(R Z4047 u76 76)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5635 u56 56) u112 112) u120 120),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1658,(R Z7589 u28 28),Z1658,Z1658⟩,(R u121 Z2962 121),Z4467⟩,⟨⟨(R u71 Z745 71),(R Z6751 u4 4),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1963,Z3454,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5058 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u118 118),Z6898,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u62 Z2365 62),Z3764⟩,⟨⟨(R u71 Z328 71),Z5463,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1390 u123 123),Z7179,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2649,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z621,(R (R (R Z5714 u56 56) u106 106) u120 120),Z621,Z621⟩,⟨Z1724,(R Z7743 u28 28),Z1724,Z1724⟩,(R u126 Z3203 126),(R Z4559 u106 106)⟩,⟨⟨Z798,(R Z6782 u4 4),Z798,Z798⟩,(R u7 Z1997 7),Z3545,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z6934,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2440 107),Z3873⟩,⟨⟨(R u71 Z364 71),(R Z5515 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,Z7340,Z1554,Z1554⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4216 u106 106)⟩,⟨⟨(R Z676 u30 30),(R (R Z5825 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1791 u43 43),Z3323,(R Z4672 u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z6809 u4 4),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2055 u56 56),Z3596,(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5222 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R Z7000 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2541 121),(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u65 Z430 65),(R (R Z5571 u93 93) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z7442,Z1606,Z1606⟩,(R u117 Z2862 117),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨Z704,(R Z6720 u4 4),Z704,Z704⟩,(R u117 Z1905 117),Z3390,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z919,(R Z6837 u4 4),Z919,Z919⟩,(R u108 (R u107 Z2216 107) 108),Z3651,(R (R Z4963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5015 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z6885,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2342 u125 125),Z3739⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1364 u28 28),Z7086,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2612 u118 118) u122 122),(R Z4068 u93 93)⟩,⟨⟨(R Z515 u43 43),(R (R Z5644 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),(R Z7594 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3031 57),(R Z4490 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z6757 u4 4),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1975 u118 118),Z3472,(R (R Z4806 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5066 u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u118 118),Z6911,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2384 126),Z3782⟩,⟨⟨(R u71 Z332 71),(R Z5472 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u124 Z1427 124),(R Z7252 u28 28),(R u124 Z1427 124),(R u124 Z1427 124)⟩,Z2658,(R Z4160 u84 84)⟩,⟨⟨Z632,(R (R Z5740 u56 56) u120 120),Z632,Z632⟩,⟨Z1744,Z7810,Z1744,Z1744⟩,Z3231,(R Z4570 u106 106)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z6791 u4 4),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u71 Z2013 71),Z3563,(R (R Z4860 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6949 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2451 u112 112),Z3877⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1565,Z7364,Z1565,Z1565⟩,(R u117 Z2764 117),(R Z4316 u93 93)⟩,⟨⟨Z681,(R (R (R Z5844 u56 56) u112 112) u120 120),Z681,Z681⟩,Z1821,Z3337,Z4691⟩,⟨⟨(R u26 Z875 26),(R Z6813 u4 4),(R u26 Z875 26),(R u26 Z875 26)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3613,(R (R (R Z4902 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5246,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7024,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R u26 Z446 26),(R Z5580 u93 93),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7502 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u117 Z2866 117),(R Z4399 u93 93)⟩,⟨⟨(R u7 Z714 7),(R Z6729 u4 4),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1924,Z3427,(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨Z940,(R (R Z6841 u4 4) u28 28),Z940,Z940⟩,(R u108 (R u107 Z2222 107) 108),Z3670,(R (R Z4972 u93 93) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4984 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z6847 u4 4) u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R u107 Z2241 107) u123 123),Z3692⟩,⟨⟨Z270,(R Z5292 u112 112),Z270,Z270⟩,⟨(R u57 Z1248 57),Z7055,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2582 u58 58),(R Z4008 u76 76)⟩,⟨⟨(R u26 Z459 26),(R (R Z5610 u106 106) u112 112),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1644,(R Z7529 u28 28),Z1644,Z1644⟩,(R u57 Z2943 57),(R Z4420 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z6735 u4 4),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1937,Z3439,(R (R (R Z4758 u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5033 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z6890,Z1079,Z1079⟩,Z2348,Z3754⟩,⟨⟨(R u71 Z320 71),(R Z5436 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R Z7097 u28 28),Z1372,Z1372⟩,Z2632,Z4092⟩,⟨⟨Z547,(R (R (R Z5684 u56 56) u100 100) u120 120),Z547,Z547⟩,⟨(R u65 Z1698 65),(R Z7689 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 (R (R Z3119 u122 122) u123 123) 124),(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨Z770,(R Z6766 u4 4),Z770,Z770⟩,(R u7 Z1986 7),Z3503,(R (R (R Z4819 u76 76) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z6923,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2415,Z3825⟩,⟨⟨(R u7 Z338 7),(R (R Z5496 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),Z7298,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2665 u123 123),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5765 u56 56) u106 106) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,(R (R Z1762 u100 100) u106 106),(R (R Z3259 u123 123) u125 125),Z4627⟩,⟨⟨(R u1 Z823 1),(R Z6797 u4 4),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2022 71),Z3570,(R (R Z4867 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1182,Z6976,Z1182,Z1182⟩,(R (R Z2480 u44 44) u64 64),Z3882⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1597,Z7398,Z1597,Z1597⟩,(R u62 Z2789 62),Z4340⟩,⟨⟨Z695,(R Z6713 u4 4),Z695,Z695⟩,Z1893,Z3376,Z4708⟩,⟨⟨Z909,(R (R Z6819 u4 4) u28 28),Z909,Z909⟩,(R u121 (R u107 Z2125 107) 121),Z3619,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4992 u100 100) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,(R Z6858 u4 4),Z974,Z974⟩,Z2318,Z3708⟩,⟨⟨Z289,(R Z5418 u93 93),Z289,Z289⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7068,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2590,(R Z4027 u76 76)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5629 u56 56) u120 120),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1652,(R Z7568 u28 28),Z1652,Z1652⟩,(R u57 Z2947 57),Z4448⟩,⟨⟨(R u71 Z739 71),(R Z6741 u4 4),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1952,Z3449,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5044 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z6894,Z1105,Z1105⟩,(R u62 Z2360 62),Z3760⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R Z7129 u28 28),Z1381,Z1381⟩,Z2643,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z599,(R (R (R Z5699 u56 56) u100 100) u120 120),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7733 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z3191 62),Z4523⟩,⟨⟨Z778,(R Z6777 u4 4),Z778,Z778⟩,(R u7 Z1993 7),Z3519,(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5121 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z6929,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2427 u43 43),Z3861⟩,⟨⟨(R u71 Z361 71),(R Z5510 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z7326,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2676,(R Z4188 u84 84)⟩,⟨⟨Z657,(R (R (R Z5780 u56 56) u106 106) u120 120),Z657,Z657⟩,Z1788,(R u126 (R u124 Z3303 124) 126),(R Z4651 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z6806 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2052,Z3591,(R (R (R Z4880 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z194,Z5216,Z194,Z194⟩,⟨(R Z1206 u56 56),(R Z6994 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u57 Z2522 57),(R Z3927 u100 100)⟩,⟨⟨(R u65 Z424 65),(R Z5561 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1602 u93 93),Z7412,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2843,(R Z4371 u93 93)⟩,⟨⟨Z701,(R Z6717 u4 4),Z701,Z701⟩,(R u117 Z1900 117),Z3385,(R Z4736 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6830 u4 4),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2159 u44 44) u58 58),Z3645,(R (R Z4934 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5009 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z6867 u4 4),Z1023,Z1023⟩,Z2334,Z3733⟩,⟨⟨(R u7 Z302 7),(R (R Z5424 u93 93) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z7080,Z1341,Z1341⟩,(R (R Z2608 u118 118) u122 122),(R Z4048 u76 76)⟩,⟨⟨Z493,(R Z5637 u112 112),Z493,Z493⟩,⟨Z1659,(R Z7590 u28 28),Z1659,Z1659⟩,(R u121 Z2963 121),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z6753 u4 4),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1971 u118 118),Z3456,(R (R (R Z4781 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5060 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),Z6899,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u62 Z2367 62),Z3776⟩,⟨⟨(R u71 Z329 71),(R Z5465 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1391 u123 123),Z7185,(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2651,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨Z625,(R (R Z5729 u56 56) u120 120),Z625,Z625⟩,⟨Z1726,(R Z7749 u28 28),Z1726,Z1726⟩,(R u126 Z3209 126),(R Z4560 u106 106)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z6783 u4 4) u28 28),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u71 Z2007 71),Z3547,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6936 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2441,Z3874⟩,⟨⟨(R u71 Z365 71),(R Z5516 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1557,(R Z7343 u28 28),Z1557,Z1557⟩,(R u117 Z2757 117),Z4224⟩,⟨⟨(R Z677 u30 30),(R (R Z5829 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u107 Z1805 107),Z3326,Z4674⟩,⟨⟨(R u65 Z854 65),(R Z6810 u4 4),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3608,(R (R Z4888 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5234 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7003,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 Z2542 121),(R Z3983 u76 76)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,(R Z7444 u28 28),Z1614,Z1614⟩,(R u117 Z2863 117),(R (R Z4384 u93 93) u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z6721 u4 4) u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u117 Z1911 117),Z3422,(R (R Z4741 u76 76) u106 106)⟩,⟨⟨Z922,(R Z6838 u4 4),Z922,Z922⟩,(R u108 (R u107 Z2217 107) 108),Z3658,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5016 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z6886,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2344 u125 125),Z3741⟩,⟨⟨(R u7 Z315 7),(R Z5430 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),Z7087,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2613,Z4071⟩,⟨⟨(R Z519 u43 43),Z5646,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),(R Z7595 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3033 57),(R Z4494 u100 100)⟩,⟨⟨Z754,(R Z6758 u4 4),Z754,Z754⟩,(R Z1976 u118 118),Z3475,(R (R (R Z4810 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z6918,Z1129,Z1129⟩,(R u126 Z2394 126),Z3783⟩,⟨⟨(R u71 Z333 71),(R Z5481 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7262,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2660 u123 123),(R Z4166 u84 84)⟩,⟨⟨(R Z646 u93 93),Z5742,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1757,(R Z3233 u64 64),(R (R (R Z4579 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6793 u4 4),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u71 Z2016 71),Z3564,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5171 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6961 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2463,Z3878⟩,⟨⟨(R u71 Z369 71),(R (R Z5531 u93 93) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1566,Z7365,Z1566,Z1566⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4322 u100 100)⟩,⟨⟨Z686,(R (R (R Z5851 u56 56) u112 112) u120 120),Z686,Z686⟩,Z1824,Z3341,Z4692⟩,⟨⟨Z877,(R Z6815 u4 4),Z877,Z877⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3614,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z7026,Z1235,Z1235⟩,Z2560,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u26 Z450 26),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1633,(R Z7512 u28 28),Z1633,Z1633⟩,Z2869,(R Z4400 u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z6731 u4 4),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1925,Z3428,(R Z4750 u76 76)⟩,⟨⟨Z943,(R (R Z6842 u4 4) u28 28),Z943,Z943⟩,(R u108 (R u107 Z2224 107) 108),Z3675,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4986,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z6855 u4 4),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2295,Z3694⟩,⟨⟨Z271,(R (R (R Z5295 u56 56) u112 112) u120 120),Z271,Z271⟩,⟨(R u121 Z1276 121),Z7056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2584 u58 58),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1646,Z7544,Z1646,Z1646⟩,(R u57 Z2944 57),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z6737 u4 4),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1943,Z3445,(R (R Z4760 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5037 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z6891 u28 28),Z1082,Z1082⟩,(R u62 Z2351 62),Z3756⟩,⟨⟨(R u71 Z321 71),Z5437,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,Z7105,Z1373,Z1373⟩,Z2635,(R Z4096 u112 112)⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z5686 u100 100),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨(R u65 Z1700 65),(R Z7690 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4511 u100 100)⟩,⟨⟨Z771,(R Z6767 u4 4),Z771,Z771⟩,(R u7 Z1987 7),Z3505,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5107 u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z6924,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2423 u43 43),Z3830⟩,⟨⟨(R u7 Z342 7),Z5498,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),Z7301,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2666,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z652,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z652,Z652⟩,(R Z1763 u106 106),(R (R Z3260 u123 123) u125 125),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z6799 u4 4),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2023 71),Z3572,(R (R Z4876 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1184,Z6981,Z1184,Z1184⟩,Z2507,Z3883⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1598,Z7400,Z1598,Z1598⟩,(R u62 Z2790 62),(R Z4344 u112 112)⟩,⟨⟨Z696,(R Z6714 u4 4),Z696,Z696⟩,(R Z1894 u53 53),Z3378,(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6820 u4 4),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3620,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,(R Z6861 u4 4),Z977,Z977⟩,Z2319,Z3710⟩,⟨⟨Z290,(R (R Z5419 u93 93) u100 100),Z290,Z290⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7070,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2596,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5631,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1654,(R Z7578 u28 28),Z1654,Z1654⟩,(R (R u57 Z2948 57) u58 58),Z4452⟩,⟨⟨(R u71 Z740 71),(R Z6746 u4 4),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1954,Z3451,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5048 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,Z6895,Z1107,Z1107⟩,(R u62 Z2362 62),Z3762⟩,⟨⟨(R u71 Z326 71),(R Z5453 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z7130 u28 28),Z1384,Z1384⟩,Z2645,(R Z4139 u84 84)⟩,⟨⟨Z609,(R (R (R Z5706 u56 56) u100 100) u120 120),Z609,Z609⟩,⟨Z1712,(R Z7741 u28 28),Z1712,Z1712⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z782,(R Z6779 u4 4),Z782,Z782⟩,(R u7 Z1995 7),Z3522,(R Z4833 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5124 u56 56) u84 84) u120 120),Z87,Z87⟩,⟨(R u7 Z1149 7),Z6931,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2438 107),Z3866⟩,⟨⟨(R u71 Z362 71),(R (R Z5511 u93 93) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z7337,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2682,(R Z4199 u93 93)⟩,⟨⟨Z663,(R (R (R Z5787 u56 56) u106 106) u120 120),Z663,Z663⟩,(R Z1789 u43 43),Z3319,(R (R (R Z4663 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z6807 u4 4),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2053 u56 56),Z3593,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5219 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u56 56),(R Z6995 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u121 Z2535 121),(R Z3975 u76 76)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1603 u93 93),(R Z7413 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z702,(R Z6718 u4 4),Z702,Z702⟩,Z1902,Z3386,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z915 u90 90),(R Z6832 u4 4),(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2161 u58 58),Z3647,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5013 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z6876 u4 4),Z1044,Z1044⟩,Z2336,Z3735⟩,⟨⟨(R u7 Z308 7),(R Z5425 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1358,Z7082,Z1358,Z1358⟩,(R Z2610 u122 122),Z4056⟩,⟨⟨Z496,(R (R Z5640 u56 56) u120 120),Z496,Z496⟩,⟨(R u1 Z1663 1),(R Z7591 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u71 Z748 71),(R (R Z6754 u4 4) u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1973 u118 118),Z3458,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5062 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u118 118),Z6900,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u62 Z2368 62),Z3778⟩,⟨⟨(R u71 Z330 71),(R (R Z5466 u106 106) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1392 u123 123),(R Z7217 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2652,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z626,(R Z5732 u112 112),Z626,Z626⟩,⟨Z1729,(R Z7752 u28 28),Z1729,Z1729⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z6785 u4 4),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u71 Z2010 71),Z3550,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5151 u84 84) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z6937,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2444 107),Z3875⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1560,Z7347,Z1560,Z1560⟩,(R u117 Z2758 117),(R Z4227 u112 112)⟩,⟨⟨(R Z678 u30 30),(R (R Z5836 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1814 u100 100),Z3328,Z4676⟩,⟨⟨(R u65 Z856 65),(R Z6811 u4 4),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2079 u100 100) u120 120),Z3609,(R (R (R Z4891 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5241,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7016,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 (R u117 Z2544 117) 121),(R Z3984 u76 76)⟩,⟨⟨Z436,(R Z5576 u93 93),Z436,Z436⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7448 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2864 117),(R Z4391 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z6722 u4 4),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u117 Z1914 117),Z3424,(R Z4745 u76 76)⟩,⟨⟨Z926,(R (R Z6839 u4 4) u28 28),Z926,Z926⟩,(R u108 (R u107 Z2219 107) 108),Z3661,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),Z6887,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R Z2345 u125 125),Z3750⟩,⟨⟨(R u7 Z317 7),(R Z5431 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1368,Z7089,Z1368,Z1368⟩,Z2619,Z4072⟩,⟨⟨(R u107 Z535 107),(R Z5657 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),(R Z7596 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 (R u108 Z3114 108) 124),(R Z4496 u100 100)⟩,⟨⟨Z758,(R Z6761 u4 4),Z758,Z758⟩,Z1977,Z3498,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5088 u84 84) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z6919,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2396 u106 106) u112 112),Z3789⟩,⟨⟨Z334,(R (R Z5485 u56 56) u120 120),Z334,Z334⟩,⟨Z1461,Z7293,Z1461,Z1461⟩,(R Z2661 u123 123),(R Z4170 u84 84)⟩,⟨⟨Z647,(R (R Z5744 u56 56) u120 120),Z647,Z647⟩,(R (R Z1759 u100 100) u106 106),(R Z3234 u64 64),(R Z4587 u106 106)⟩,⟨⟨Z811,(R Z6794 u4 4),Z811,Z811⟩,(R u71 Z2018 71),Z3566,(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5172 u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z6965,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2475 u44 44) u64 64),Z3879⟩,⟨⟨(R u71 Z370 71),(R Z5536 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1574,Z7367,Z1574,Z1574⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4324 u100 100)⟩,⟨⟨Z687,Z6111,Z687,Z687⟩,Z1830,Z3372,(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u26 Z879 26),(R Z6816 u4 4),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u57 Z2089 57),Z3615,(R Z4908 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5271 u106 106),Z247,Z247⟩,⟨(R u57 (R u26 Z1239 26) 57),Z7037,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2576,(R Z3999 u76 76)⟩,⟨⟨(R u26 Z452 26),(R Z5597 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1638,(R Z7523 u28 28),Z1638,Z1638⟩,(R Z2876 u120 120),(R Z4404 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z6732 u4 4),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1928,Z3430,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z954,(R (R Z6843 u4 4) u28 28),Z954,Z954⟩,(R u107 Z2226 107),Z3689,(R Z4978 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18311 ok18311)
