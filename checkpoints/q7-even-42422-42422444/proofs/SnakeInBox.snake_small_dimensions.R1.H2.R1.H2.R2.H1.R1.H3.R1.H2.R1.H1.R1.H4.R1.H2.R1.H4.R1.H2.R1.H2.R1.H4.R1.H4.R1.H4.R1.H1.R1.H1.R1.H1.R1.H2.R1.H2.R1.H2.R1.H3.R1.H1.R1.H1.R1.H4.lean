import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22127 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002666804314136) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 112156629106752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1098999269653250196) (lf 107756837699606) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227975)) (node (node (lf 1138699) (lf 85768350154780) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1117021358502264922) (lf 4228243499) (lf 4228243499)) (node (lf 1117020816129425608) (lf 882806693175001126) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539325)) (node (node (lf 10403094675) (lf 9150404810258172526636) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 16443179078) (lf 34638576050203) (lf 34638576050203)) (lf 2007253) (lf 136347495333899)) (node (node (lf 8117288054694580748428) (lf 136347495645236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7822338331541218279556) (lf 909804095509020684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3277079) (lf 1117021359777448042))) (node (node (node (lf 1204359) (lf 1117018059967332376) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 7822338331533634011208) (lf 58827831877675) (lf 58827831877675)) (node (lf 23623114784) (lf 792718201510559770) (lf 23623114784) (lf 23623114784)) (lf 3440987)) (node (node (lf 95118293082253) (lf 102258474123304) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 1103489669972656136) (lf 35737416605737) (lf 35737416605737)) (node (lf 131407411962027) (lf 882802288686039088) (lf 131407411962027) (lf 131407411962027)) (lf 128649974185995)) (node (node (lf 85771907383428) (lf 918828888426643500) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 828743704423596040) (lf 12684992669) (lf 12684992669)) (lf 2105533) (lf 109955995140107)) (node (node (lf 53330676293649) (lf 900819987072614454) (lf 53330676293649) (lf 53330676293649)) (node (lf 128106595131529) (lf 7453250294686092181516) (lf 128106595131529) (lf 128106595131529)) (lf 3309861) (lf 102258474024984))) (node (node (node (lf 2483134469) (lf 9150359765465805717532) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 1035937872303882312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1876069) (lf 855785095008075808) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 647199) (lf 112155286831144) (lf 647199) (lf 647199)) (node (lf 3691405331) (lf 16443179030) (lf 3691405331) (lf 3691405331)) (lf 7449960527) (lf 109960223064104)) (node (node (lf 1261025489527668744) (lf 1026920777309929524) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4765294659) (lf 828752500516749320) (lf 4765294659) (lf 4765294659)) (lf 3227907) (lf 112159246516300)) (node (node (lf 11476967587) (lf 9150620988537844842550) (lf 11476967587) (lf 11476967587)) (node (lf 5167947789) (lf 828747003763834900) (lf 5167947789) (lf 5167947789)) (lf 3391789) (lf 1026915279751708696))) (node (node (node (lf 73735) (lf 954848888547180572) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 9150639015030982262860) (lf 130303739125925) (lf 130303739125925)) (node (lf 65428391780423) (lf 792723699068698660) (lf 65428391780423) (lf 65428391780423)) (lf 3252619)) (node (node (lf 139273) (lf 125351037239336) (lf 139273) (lf 139273)) (node (lf 11437512784544503578646) (lf 134701315047462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 974899) (lf 1116987273641295883)) (node (node (lf 1279038238836817932) (lf 109957203165236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1071984263790706696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3326217) (lf 136347495645195)) (node (node (lf 88255274378863047984037892) (lf 9150539925943575281722) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510207049) (lf 882806691967041556) (lf 6510207049) (lf 6510207049)) (lf 3506491) (lf 102261024309272)))) (node (node (node (node (lf 155659) (lf 116554273030168) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 116554675683392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16711852233) (lf 720660607472500762) (lf 16711852233) (lf 16711852233)) (lf 3195211)) (node (node (lf 614411) (lf 1026906483659112476) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 9150621013826612281444) (lf 11879702699) (lf 11879702699)) (node (lf 136355080093896) (lf 1071957877524906022) (lf 136355080093896) (lf 136355080093896)) (lf 9060483083)) (node (node (lf 1220629) (lf 918828887084367916) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 16443572294) (lf 105016045559979) (lf 105016045559979)) (lf 2039929) (lf 954863182198259723)) (node (node (lf 8117414157133615890572) (lf 136347495694388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172896167501956) (lf 7453178237092054122508) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3490073) (lf 837755296490422296))) (node (node (node (lf 1335435) (lf 85766202261532) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 9150503904843137646664) (lf 102816082665643) (lf 102816082665643)) (node (lf 6778806339) (lf 909828290133966874) (lf 6778806339) (lf 6778806339)) (lf 3318163)) (node (node (lf 112710479093893) (lf 116553870114856) (lf 112710479093893) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 1103512759717183496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1071986469458690218) (lf 107764488126532) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85765396856843)) (node (node (lf 954848892909928580) (lf 94564443177004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 101164196741128) (lf 35738356244527) (lf 35738356244527)) (lf 1941725) (lf 9060483136)) (node (node (lf 10805805200) (lf 7822338321638029361206) (lf 10805805200) (lf 10805805200)) (node (lf 58829979623499) (lf 1044931879968833548) (lf 58829979623499) (lf 58829979623499)) (lf 3260711) (lf 116553870016536))) (node (node (node (lf 9463472261) (lf 85768349843484) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 9150611991234194735176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1603345245796859940) (lf 127555698163744) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3441003)) (node (node (lf 1187975) (lf 136347495432232) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 134702523744288) (lf 12550824099) (lf 12550824099)) (lf 13503516619794991923246) (lf 9060483112)) (node (node (lf 102814874558611) (lf 102261024309300) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644359235) (lf 1044926382142177288) (lf 6644359235) (lf 6644359235)) (lf 3350935) (lf 1117004867103031372)) (node (node (lf 12013854883) (lf 102260621705274) (lf 12013854883) (lf 12013854883)) (node (lf 1062970472097464516) (lf 828750302298767380) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3522861) (lf 112155286732824))) (node (node (node (lf 1122439) (lf 1035913683047809052) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 1026937269984690260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128108608643239) (lf 101166076182564) (lf 128108608643239) (lf 128108608643239)) (lf 3449251)) (node (node (lf 9731940489) (lf 1117019159478976552) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 134705745051690) (lf 105015642841255) (lf 105015642841255)) (lf 13651122103079349665842) (lf 109960223064116)) (node (node (lf 103914654638235) (lf 1053952271081603124) (lf 103914654638235) (lf 103914654638235)) (node (lf 117111747289283) (lf 6051198665889813790732) (lf 117111747289283) (lf 117111747289283)) (lf 3293453) (lf 126452897726560)) (node (node (lf 125355869642914) (lf 1026922976333529146) (lf 125355869642914) (lf 125355869642914)) (node (lf 794701) (lf 84667093172246) (lf 794701) (lf 794701)) (lf 3350935) (lf 6040322072)))) (node (node (node (node (lf 548883) (lf 6443188248) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 125351037190208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 190221619183642) (lf 828753601236353050) (lf 190221619183642) (lf 190221619183642)) (lf 3342673)) (node (node (lf 1663115) (lf 9150620974244193681436) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 666607519493423112) (lf 11745452199) (lf 11745452199)) (node (lf 1630363545429098570) (lf 828759099868315690) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 109960491499544)) (node (node (lf 46732801155093) (lf 1026915279751872556) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 134706148212846) (lf 102816351084699) (lf 102816351084699)) (lf 25233924212) (lf 900822189115768890)) (node (node (lf 4228112411) (lf 9150422830154240180278) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 720652910891106316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3440925) (lf 954848888546885656))) (node (node (node (lf 1597603) (lf 85768349745180) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 8634031099575349706824) (lf 129205167038635) (lf 129205167038635)) (node (lf 15369789635) (lf 1044946174559731738) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 7526974222789667537028) (lf 100061598367784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879694480) (lf 1103478675124649996) (lf 11879694480) (lf 11879694480)) (node (lf 15906726117) (lf 127556906319946) (lf 15906726117) (lf 15906726117)) (lf 1116978478555529244)) (node (node (lf 10256524826167014998022) (lf 1053936877919010860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325103) (lf 828747002958528520) (lf 12819325103) (lf 12819325103)) (lf 2105583) (lf 136348502523968)) (node (node (lf 1319056) (lf 9150539923744552026166) (lf 1319056) (lf 1319056)) (node (lf 112163810721930) (lf 127555697999884) (lf 112163810721930) (lf 112163810721930)) (lf 3424553) (lf 126450682626072))) (node (node (node (lf 10000375941) (lf 9150404801462079504412) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 954875277631717452) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128108474179749) (lf 127554086813728) (lf 128108474179749) (lf 128108474179749)) (lf 3309935)) (node (node (lf 95667176423558) (lf 1117002666804314152) (lf 95667176423558) (lf 95667176423558)) (node (lf 1387172460461703188) (lf 134702523777060) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 131407344877742) (lf 94562295316491)) (node (node (lf 102264984453258) (lf 116553870213172) (lf 102264984453258) (lf 102264984453258)) (node (lf 15235375299) (lf 1044931879700398088) (lf 15235375299) (lf 15235375299)) (lf 3514795) (lf 1053958868151468043)) (node (node (lf 1351717) (lf 7822320309438543102010) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 6493992585651732906004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3424565) (lf 125351036878872))) (node (node (node (lf 79790579942186610048679940) (lf 900805693824106524) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709974640019669132) (lf 9150621005030519259220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071984270166999206) (lf 127554355249188) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3187075)) (node (node (lf 11879456905) (lf 954857684640104492) (lf 11879456905) (lf 11879456905)) (node (lf 104465954168998) (lf 1103489672657010736) (lf 104465954168998) (lf 104465954168998)) (lf 16376414386) (lf 6040223755)) (node (node (lf 103914386186381) (lf 112156629106740) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377215173) (lf 828743704692031500) (lf 125908377215173) (lf 125908377215173)) (lf 3260687) (lf 136348502524000)) (node (node (lf 125355869642884) (lf 918844280247222336) (lf 125355869642884) (lf 125355869642884)) (node (lf 1744981) (lf 127554086502422) (lf 1744981) (lf 1744981)) (lf 3473729) (lf 136347495432216)))) (node (node (node (node (lf 1138821) (lf 125351037239320) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 128649974775872) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832804045) (lf 6494019610548032061466) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 81000833945388945089052676) (lf 94564442800168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1103473177297993736) (lf 16040452263) (lf 16040452263)) (node (lf 131407546245323) (lf 882806693846089776) (lf 131407546245323) (lf 131407546245323)) (lf 9060483096)) (node (node (lf 83417800140907063963435012) (lf 7822320301741961707564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846779546229620890) (lf 666607513118081032) (lf 846779546229620890) (lf 846779546229620890)) (lf 3113076) (lf 1026922976333217803)) (node (node (lf 35736342732825) (lf 1026920777310011446) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899528713) (lf 1044925282898968588) (lf 4899528713) (lf 4899528713)) (lf 3244321) (lf 1035913683047514136))) (node (node (node (lf 1409359877) (lf 774704901304713244) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1035937872303833160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15504007331) (lf 747685503771656224) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 253963) (lf 102260621656104) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 1103478675661520916) (lf 3959857203) (lf 3959857203)) (lf 15906676909) (lf 3489988619)) (node (node (lf 18143619768341) (lf 9150638997438796218412) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 828750301493461000) (lf 175926223028272) (lf 175926223028272)) (lf 17181819070) (lf 954873077803057163)) (node (node (lf 3422855203) (lf 1026920777310273590) (lf 3422855203) (lf 3422855203)) (node (lf 1679437) (lf 101165002047508) (lf 1679437) (lf 1679437)) (lf 3195179) (lf 94562295316504))) (node (node (node (lf 13221666949) (lf 837755298638151708) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1035940071327137868) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003056068993060733092) (lf 6494019616045590200356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457393)) (node (node (lf 3288473613) (lf 116554675683368) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 1103478676869480486) (lf 30239992635415) (lf 30239992635415)) (lf 958547) (lf 94564040146955)) (node (node (lf 15944730714125) (lf 128649974513716) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 127555697967112) (lf 46734412161093) (lf 46734412161093)) (lf 3211529) (lf 125351037190155)) (node (node (lf 55528894308389) (lf 918836585008037946) (lf 55528894308389) (lf 55528894308389)) (node (lf 909391) (lf 1044926382947483668) (lf 909391) (lf 909391)) (lf 3359031) (lf 1116992771199516696))) (node (node (node (lf 900799099506311300) (lf 954848888949997596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 128649974775898) (lf 3288719399) (lf 3288719399)) (node (lf 136904835916005) (lf 792724798580326438) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 1543675923) (lf 1053936877918650412) (lf 1543675923) (lf 1543675923)) (node (lf 16644513974) (lf 134705745100848) (lf 16644513974) (lf 16644513974)) (lf 958549) (lf 125351036878859)) (node (node (lf 103914654638221) (lf 1026937269984591924) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747289221) (lf 7453151215494289850380) (lf 117111747289221) (lf 117111747289221)) (lf 3227925) (lf 1053967664244621323)) (node (node (lf 56628540203047) (lf 1026930672914726976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531287650685190164) (lf 91264163037206) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195205) (lf 109957605818392))))) (node (node (node (node (node (lf 155653) (lf 112156226453528) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1035940071326974016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745097) (lf 15569829910) (lf 1745097) (lf 1745097)) (lf 3260743)) (node (node (lf 106507) (lf 1026906483659063324) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1117018059967332448) (lf 4228243495) (lf 4228243495)) (node (lf 136355080093924) (lf 101166210400294) (lf 136355080093924) (lf 136355080093924)) (lf 3383707)) (node (node (lf 12013707411) (lf 837764095133827116) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 16443572408) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8121147495) (lf 136348770959412)) (node (node (lf 8117414157133615939732) (lf 125351037239348) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412634141899923931268) (lf 6272586616372495335436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3293463) (lf 85764591550488))) (node (node (node (lf 1335431) (lf 1117019159478976536) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8412634141893413404744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1859683) (lf 7453277323980437848090) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 112710479126669) (lf 4295393320) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703017) (lf 134699301781512) (lf 3288703017) (lf 3288703017)) (node (lf 131407411765419) (lf 127555160555568) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523928)) (node (node (lf 954848892909928580) (lf 9150503889449974857772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916332482716) (lf 666607516339306504) (lf 103916332482716) (lf 103916332482716)) (lf 2007277) (lf 112155286831115)) (node (node (lf 87045020344130017658339344) (lf 900819987475267638) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638012041) (lf 1044928581433901068) (lf 15638012041) (lf 15638012041)) (lf 3162407) (lf 4295295000))) (node (node (node (lf 4630618117) (lf 85766202359836) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1053952271081799752) (lf 1417261) (lf 1417261)) (node (lf 1603345245797105732) (lf 882806692772347936) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457383)) (node (node (lf 647215) (lf 116553870213160) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 720660610626617370) (lf 12550856883) (lf 12550856883)) (lf 7449960495) (lf 109955994943499)) (node (node (lf 1269787) (lf 1116992771199516724) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1044925282630533128) (lf 5033730115) (lf 5033730115)) (lf 3252619) (lf 1026932871938015243)) (node (node (lf 12013838499) (lf 9150639002936354357302) (lf 12013838499) (lf 12013838499)) (node (lf 1495237412451287052) (lf 7453178241490100633620) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3440941) (lf 1116987273641295896))) (node (node (node (lf 188423) (lf 85767947288604) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 116554675732564) (lf 130303739125901) (lf 130303739125901)) (node (lf 61029808136231) (lf 7453277329477995986980) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 3288604689) (lf 128649974775848) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1103492970520854566) (lf 105015777091763) (lf 105015777091763)) (lf 811091) (lf 1116987274916986924)) (node (node (lf 1279039888305586188) (lf 109957605818420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681115943860034904068) (lf 666609712141336588) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 3178765) (lf 136348770959450)) (node (node (lf 125905692565667) (lf 102261024571450) (lf 125905692565667) (lf 125905692565667)) (node (lf 647241) (lf 101165002440724) (lf 647241) (lf 647241)) (lf 3522875) (lf 1116994970222805016)))) (node (node (node (node (lf 286731) (lf 116554675683352) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 1026937269984591936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16644735176) (lf 1044923084815204378) (lf 16644735176) (lf 16644735176)) (lf 3244363)) (node (node (lf 1155211) (lf 1035913683048071196) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 9150639028225121796196) (lf 11879702695) (lf 11879702695)) (node (lf 136355080077512) (lf 882796791127900198) (lf 136355080077512) (lf 136355080077512)) (lf 85763786211339)) (node (node (lf 29139004465171) (lf 954857684640202796) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 134706147213382) (lf 105015911276715) (lf 105015911276715)) (lf 206716307161204) (lf 100064618610742)) (node (node (lf 2214846487) (lf 1117018059967332404) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 1044919785340747788) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3195163) (lf 85766202163224))) (node (node (node (lf 1597579) (lf 900805692213231644) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 954873078205808712) (lf 129204361732267) (lf 129204361732267)) (node (lf 7181492323) (lf 127555698114586) (lf 7181492323) (lf 7181492323)) (lf 3408225)) (node (node (lf 112711552835717) (lf 6040223784) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 1103463281961631756) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071986469458493610) (lf 909834889216999492) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 954848888546885643)) (node (node (lf 116558702747780) (lf 1026915279752085548) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356244511) (lf 74771488489480) (lf 35738356244511) (lf 35738356244511)) (lf 1941693) (lf 125351036977163)) (node (node (lf 10805805200) (lf 918834385984782390) (lf 10805805200) (lf 10805805200)) (node (lf 99739700883462732043010058) (lf 882806691430170636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3309863) (lf 6040125464))) (node (node (node (lf 10000343173) (lf 1026906483658752028) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9150620998433449492552) (lf 26941055082509) (lf 26941055082509)) (node (lf 128108474425541) (lf 1071957877122252832) (lf 128108474425541) (lf 128108474425541)) (lf 3457387)) (node (node (lf 1433745) (lf 918844280247222312) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 87968782532640) (lf 12550824083) (lf 12550824083)) (lf 16040943847) (lf 125351036780555)) (node (node (lf 85772310036618) (lf 1116994970222805044) (lf 85772310036618) (lf 85772310036618)) (node (lf 5570650179) (lf 765686708141637640) (lf 5570650179) (lf 5570650179)) (lf 3416479) (lf 116554273030155)) (node (node (lf 15235080355) (lf 102261024358458) (lf 15235080355) (lf 15235080355)) (node (lf 990904631520952460) (lf 720657308937617428) (lf 990904631520952460) (lf 990904631520952460)) (lf 3309873) (lf 116553870114840))) (node (node (node (lf 1368199) (lf 1116978477548437532) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1035944469373648980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131407277777063) (lf 127555698196516) (lf 131407277777063) (lf 131407277777063)) (lf 3473785)) (node (node (lf 10805715085) (lf 1117021358502264872) (lf 10805715085) (lf 10805715085)) (node (lf 855785096552530086) (lf 101166881873968) (lf 855785096552530086) (lf 855785096552530086)) (lf 2007267) (lf 109955995041803)) (node (node (lf 121506840682651) (lf 1117002666804314164) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311491) (lf 6124985642184786214924) (lf 125907840311491) (lf 125907840311491)) (lf 3162383) (lf 126450683084811)) (node (node (lf 1026915284114751620) (lf 1116994970223116346) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 794697) (lf 909811792090447894) (lf 794697) (lf 794697)) (lf 3375425) (lf 6442975256)))) (node (node (node (node (lf 548899) (lf 125351037190168) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 136347495645248) (lf 26940786663461) (lf 26940786663461)) (node (lf 190221619118106) (lf 747682205236772890) (lf 190221619118106) (lf 190221619118106)) (lf 3391829)) (node (node (lf 1155085) (lf 9150638988642703196188) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1103463281693196296) (lf 12819226795) (lf 12819226795)) (node (lf 1630363545429098538) (lf 7453277332776530870314) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 112155286503435)) (node (node (lf 29139004465157) (lf 1053936877918748716) (lf 29139004465157) (lf 29139004465157)) (node (lf 855787295844221098) (lf 5460866824533992112136) (lf 855787295844221098) (lf 855787295844221098)) (lf 17249018041) (lf 954865381221548043)) (node (node (lf 4228112407) (lf 900819985864589366) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 7453205258689818394636) (lf 1646665) (lf 1646665)) (lf 3473693) (lf 85767946993688))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658653724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 9150539933640156676168) (lf 102816082649251) (lf 102816082649251)) (node (lf 15369789603) (lf 738678304516898848) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 7527046280383705464964) (lf 100062001020968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879678096) (lf 134699570216972) (lf 11879678096) (lf 11879678096)) (node (lf 15906726093) (lf 130857454469230) (lf 15906726093) (lf 15906726093)) (lf 1116978477548142603)) (node (node (lf 10256632912558071889926) (lf 1116987273641721900) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819292335) (lf 693629114103578632) (lf 12819292335) (lf 12819292335)) (lf 17248936127) (lf 136347495432203)) (node (node (lf 1335331) (lf 100062001315894) (lf 1335331) (lf 1335331)) (node (lf 128656552321162) (lf 1071957875780075532) (lf 128656552321162) (lf 128656552321162)) (lf 3457321) (lf 128649974317080))) (node (node (node (lf 11074117765) (lf 837755296893321244) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 9150539935839179931724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130307497435301) (lf 828753601907441700) (lf 130307497435301) (lf 130307497435301)) (lf 3375473)) (node (node (lf 1187857) (lf 112156629106728) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 134701180829732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 909361) (lf 900814488306286603)) (node (node (lf 1286173) (lf 6040322100) (lf 1286173) (lf 1286173)) (node (lf 124258371535043) (lf 855785093397463048) (lf 124258371535043) (lf 124258371535043)) (lf 3547567) (lf 1117009263874179079)) (node (node (lf 29140078338083) (lf 900822186498523194) (lf 29140078338083) (lf 29140078338083)) (node (lf 1062970472097415308) (lf 828752501322055700) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3473717) (lf 136347495333912))) (node (node (node (lf 79791760533807327459983364) (lf 8412616103305648078876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 9150639019429028773972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127558852821158) (lf 1071984265669754916) (lf 127558852821158) (lf 127558852821158)) (lf 3219847)) (node (node (lf 11879587985) (lf 94564040212524) (lf 11879587985) (lf 11879587985)) (node (lf 104465887019174) (lf 134701986136112) (lf 104465887019174) (lf 104465887019174)) (lf 2007157) (lf 9060483124)) (node (node (lf 121506572230797) (lf 1117004865827602484) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 7010429357724455305228) (lf 117111478853765) (lf 117111478853765)) (lf 3293455) (lf 136347495694347)) (node (node (lf 1368103) (lf 954873077803057216) (lf 1368103) (lf 1368103)) (node (lf 1531287650685304900) (lf 101166075904022) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3506497) (lf 918844280247222296)))) (node (node (node (node (lf 1204357) (lf 126450683084824) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508196) (lf 136347495694400) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14832803997) (lf 7231889373497756303386) (lf 14832803997) (lf 14832803997)) (lf 3539285)) (node (node (lf 81000834017446539126980612) (lf 1026915279751708712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1103475376321282056) (lf 16040583343) (lf 16040583343)) (node (lf 131407546245291) (lf 101166881488944) (lf 131407546245291) (lf 131407546245291)) (lf 9328918552)) (node (node (lf 83418980732527781374738436) (lf 900814489514475564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855786745484361882) (lf 5903624711100845686792) (lf 855786745484361882) (lf 855786745484361882)) (lf 2105589) (lf 1035930175722176523)) (node (node (lf 53328528777241) (lf 1116992771199598646) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512329) (lf 828753600296828940) (lf 4899512329) (lf 4899512329)) (lf 3277089) (lf 1116978477548142616))) (node (node (node (lf 2483101701) (lf 774704902110019612) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1053952271081750600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772442819) (lf 1044926383752790048) (lf 15772442819) (lf 15772442819)) (lf 3539301)) (node (node (lf 385035) (lf 102261024309288) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 134702523645972) (lf 3557187603) (lf 3557187603)) (lf 15906480301) (lf 100059182333963)) (node (node (lf 13745439023113) (lf 918834384642424884) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028256) (lf 7231844327605877866504) (lf 175926223028256) (lf 175926223028256)) (lf 2105593) (lf 109960223260744)) (node (node (lf 2886000675) (lf 1053942375477149750) (lf 2886000675) (lf 2886000675)) (node (lf 5167996997) (lf 127553281114132) (lf 5167996997) (lf 5167996997)) (lf 3244331) (lf 900814488306286616))) (node (node (node (lf 13221798021) (lf 837755299040804892) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1053954470105055308) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003074083391570215076) (lf 828755800930730020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 139277) (lf 1117009263874179112) (lf 139277) (lf 139277)) (node (lf 34638307581975) (lf 101166210785318) (lf 34638307581975) (lf 34638307581975)) (lf 958515) (lf 94564442800139)) (node (node (lf 18143888187405) (lf 136347495432244) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 1071957875511640072) (lf 55530505183301) (lf 55530505183301)) (lf 3227913) (lf 126450683035659)) (node (node (lf 29140078338053) (lf 9150503897146556252218) (lf 29140078338053) (lf 29140078338053)) (node (lf 5302214727) (lf 6494019607249497178132) (lf 5302214727) (lf 5302214727)) (lf 3522871) (lf 900822184887795736))) (node (node (node (lf 900799099506311300) (lf 954848889352650780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 136347495694426) (lf 4228259887) (lf 4228259887)) (node (lf 128108608659657) (lf 1044931881713664038) (lf 128108608659657) (lf 128108608659657)) (lf 3441021)) (node (node (lf 3422724115) (lf 1116987273641361452) (lf 3422724115) (lf 3422724115)) (node (lf 16644513974) (lf 1103512762401538096) (lf 16644513974) (lf 16644513974)) (lf 958517) (lf 126450682724363)) (node (node (lf 121506840682637) (lf 1117009263874179124) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 1044916486805815308) (lf 125907840311429) (lf 125907840311429)) (lf 3162391) (lf 1053968763756265483)) (node (node (lf 88858040197222780681601030) (lf 1035937872303685696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832804037) (lf 96761721258006) (lf 14832804037) (lf 14832804037)) (lf 3227973) (lf 1026930672914726936))))) (node (node (node (node (node (lf 286725) (lf 112156629106712) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 1117004865827602496) (lf 100617059360931) (lf 100617059360931)) (node (lf 2040021) (lf 6272613645666841002010) (lf 2040021) (lf 2040021)) (lf 3293511)) (node (node (lf 221195) (lf 1053928081825939484) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1117019159478976608) (lf 7449468967) (lf 7449468967)) (node (lf 128108541542600) (lf 909828290939273254) (lf 128108541542600) (lf 128108541542600)) (lf 9060024331)) (node (node (lf 12013756563) (lf 9150422824656682041388) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 134703328313412) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8121147447) (lf 100064618348598)) (node (node (lf 8117414157133615939724) (lf 126450683084852) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670170696942895236) (lf 828747003226963980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3326231) (lf 774704900767711256))) (node (node (node (lf 1597575) (lf 1117021358502264856) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8486421118188385828936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6913040483) (lf 1044931880908357658) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 112711552868493) (lf 109955995041832) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 1103492968507588616) (lf 4362477613) (lf 4362477613)) (node (lf 129207851638955) (lf 1071953475719970864) (lf 129207851638955) (lf 129207851638955)) (lf 136348770959384)) (node (node (lf 116558702747794) (lf 954857685445673004) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 1044916486537379848) (lf 1564735) (lf 1564735)) (lf 2007261) (lf 116553870213131)) (node (node (lf 87046200935750735069642768) (lf 8486403093894271664182) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127556839309448) (lf 828759097855049740) (lf 127556839309448) (lf 127556839309448)) (lf 3211559) (lf 109955994943512))) (node (node (node (lf 2483200005) (lf 900805692213329948) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1117002666804510792) (lf 26941055131685) (lf 26941055131685)) (node (lf 1603345245797105700) (lf 101165807747104) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3359083)) (node (node (lf 81605370723245044590002182) (lf 6040322088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 909811794976522266) (lf 12282388643) (lf 12282388643)) (lf 7449927759) (lf 112155286634507)) (node (node (lf 50031738724379) (lf 102258876825652) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 828753600028393480) (lf 5033746499) (lf 5033746499)) (lf 3293443) (lf 1035940071326973963)) (node (node (lf 15235063971) (lf 900822184887844922) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 1044919785877618708) (lf 112713566560397) (lf 112713566560397)) (lf 3457325) (lf 4295393304))) (node (node (node (lf 319495) (lf 85768349941788) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1026937269984641108) (lf 130304007577765) (lf 130304007577765)) (node (lf 13208400242012121219110) (lf 1044931881579446308) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 270353) (lf 136347495694376) (lf 270353) (lf 270353)) (node (lf 101717107957927) (lf 134705745018918) (lf 101717107957927) (lf 101717107957927)) (lf 811059) (lf 9060220980)) (node (node (lf 88521223397525) (lf 1026930672914726964) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 5682263784414951669772) (lf 117111478853827) (lf 117111478853827)) (lf 3195149) (lf 125353386082400)) (node (node (lf 125905692565637) (lf 1026922976333479994) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510190665) (lf 127555698065428) (lf 6510190665) (lf 6510190665)) (lf 3162431) (lf 109955995140120)))) (node (node (node (node (lf 548875) (lf 1026937269984591896) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 1117009263874179136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033349713947) (lf 828752501724708890) (lf 50033349713947) (lf 50033349713947)) (lf 3375437)) (node (node (lf 1269899) (lf 1116978477548699676) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 9150639029324633423974) (lf 12819243183) (lf 12819243183)) (node (lf 1925227) (lf 127554489466918) (lf 1925227) (lf 1925227)) (lf 100064618266648)) (node (node (lf 29139004497941) (lf 94564040310828) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 134705745313866) (lf 105015911276699) (lf 105015911276699)) (lf 206716307161204) (lf 1116992771199516679)) (node (node (lf 4228128799) (lf 1117019159478976564) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 6272613637970259607564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3375389) (lf 900805692213133336))) (node (node (node (lf 1335443) (lf 954848888546983964) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 8412670170690432434248) (lf 102815948431523) (lf 102815948431523)) (node (lf 15504023779) (lf 882790194058133530) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 112711552966797) (lf 6442876968) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 1103473177566429196) (lf 11879694508) (lf 11879694508)) (node (lf 1062978719843958954) (lf 127556503666756) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85767946993675)) (node (node (lf 30238650343447) (lf 1116987273641672748) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732412989545260630046) (lf 127552475807752) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1810621) (lf 126452897726528)) (node (node (lf 1319068) (lf 9150503894947532996662) (lf 1319068) (lf 1319068)) (node (lf 99740291179273090748661770) (lf 101164465569804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326247) (lf 6442778648))) (node (node (node (lf 11074084997) (lf 1116978477548339228) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 9150639012831959007304) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 125909316706469) (lf 855771894828744736) (lf 125909316706469) (lf 125909316706469)) (lf 3506539)) (node (node (lf 1433739) (lf 954873077803057192) (lf 1433739) (lf 1433739)) (node (lf 837769598262853778) (lf 1103473179177041956) (lf 837769598262853778) (lf 837769598262853778)) (lf 16040943791) (lf 94561490010123)) (node (node (lf 102265051635850) (lf 109955995140148) (lf 102265051635850) (lf 102265051635850)) (node (lf 13624713411) (lf 828759097586614280) (lf 13624713411) (lf 13624713411)) (lf 3449251) (lf 116554675683339)) (node (node (lf 12013887651) (lf 1116994970222854202) (lf 12013887651) (lf 12013887651)) (node (lf 1062962225558880396) (lf 1044923084412551188) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3375413) (lf 6040223768))) (node (node (node (lf 1122313) (lf 7822320292945868685340) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 1117009263874277460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131407143526567) (lf 1071957877390688292) (lf 131407143526567) (lf 131407143526567)) (lf 3506553)) (node (node (lf 11879456909) (lf 900814488306352172) (lf 11879456909) (lf 11879456909)) (node (lf 104465954169010) (lf 134702523875376) (lf 104465954169010) (lf 104465954169010)) (lf 2007219) (lf 112155286732811)) (node (node (lf 86322065875085) (lf 954875276826345524) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 6272559594774731063308) (lf 125908377182403) (lf 125908377182403)) (lf 3211535) (lf 128651921014880)) (node (node (lf 125355399856260) (lf 9150620990736868098106) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644405983100600336) (lf 101165807435798) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3408193) (lf 125351036977176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974726680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 125351037239360) (lf 22542605918217) (lf 22542605918217)) (node (lf 1558295504352788506) (lf 7453232287984164061210) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 42334217805837) (lf 900814488306286632) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 74774642606088) (lf 16040452267) (lf 16040452267)) (node (lf 1630363545428901930) (lf 1044931881982099498) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116553869885451)) (node (node (lf 46732801187861) (lf 1116987273641459756) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221082) (lf 630578719320277000) (lf 855787295844221082) (lf 855787295844221082)) (lf 16712016057) (lf 102260621656075)) (node (node (lf 1318945) (lf 918834384642506806) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1044923083875680268) (lf 4899528773) (lf 4899528773)) (lf 3490077) (lf 85768349646872))) (node (node (node (lf 1089541) (lf 1035913683047612444) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 109957605965896) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772475619) (lf 1044925284241145888) (lf 15772475619) (lf 15772475619)) (lf 3424613)) (node (node (lf 139275) (lf 1116992771199516712) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 134705744805900) (lf 1466419) (lf 1466419)) (node (lf 15906726061) (lf 127556502732868) (lf 15906726061) (lf 15906726061)) (lf 1116978478823964700)) (node (node (lf 10256632915856673923078) (lf 9150611975841031946284) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015844192430) (lf 7453178234893030866952) (lf 105015844192430) (lf 105015844192430)) (lf 2105535) (lf 136348770959424)) (node (node (lf 2617548835) (lf 1026920777310224438) (lf 2617548835) (lf 2617548835)) (node (lf 1053954476615417994) (lf 7453340366678639755276) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3522857) (lf 136347495235608))) (node (node (node (lf 13221601413) (lf 7379535384781250838556) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 112156629221452) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9003074085041039229124) (lf 747687702794911780) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408241)) (node (node (lf 1140957193) (lf 1117004865827602472) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 134705745002532) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 24696963120) (lf 918828887084204043)) (node (node (lf 18143888236565) (lf 6442975284) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 882806691161735176) (lf 1613893) (lf 1613893)) (lf 3383707) (lf 1117009263874179083)) (node (node (lf 29140078370853) (lf 8412616119798322495546) (lf 29140078370853) (lf 29140078370853)) (node (lf 647243) (lf 1044925283435839508) (lf 647243) (lf 647243)) (lf 3506485) (lf 900819985864507416))) (node (node (node (lf 79791760605864921497911300) (lf 9150485866255372320796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 125351037239386) (lf 1433647) (lf 1433647)) (node (lf 130857454854310) (lf 828755801064947750) (lf 130857454854310) (lf 130857454854310)) (lf 3375485)) (node (node (lf 792721505079361672) (lf 94564442865708) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515702) (lf 1103492971191943216) (lf 1515702) (lf 1515702)) (lf 991349) (lf 6442876939)) (node (node (lf 88521223348365) (lf 116554273030196) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 7231790286609372577804) (lf 125907571875973) (lf 125907571875973)) (lf 3326223) (lf 136348770959456)) (node (node (lf 56628003282983) (lf 109957203165248) (lf 56628003282983) (lf 56628003282983)) (node (lf 1531287650685304852) (lf 90164651393046) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522881) (lf 954873077803057176)))) (node (node (node (node (lf 1335429) (lf 128649974775832) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 1117019159478976576) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14832738461) (lf 765696603746287642) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 81000834017453136196747268) (lf 1035922479140667432) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 1103478674856214536) (lf 1450033) (lf 1450033)) (node (lf 130307900137643) (lf 127555698294832) (lf 130307900137643) (lf 130307900137643)) (lf 125351036649483)) (node (node (lf 117108525670547) (lf 8412616112101741101100) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 6124985639985762959368) (lf 12685107373) (lf 12685107373)) (lf 2105581) (lf 1116994971498381370)) (node (node (lf 53330676293661) (lf 7527172402059630149686) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012101) (lf 1044926382410612748) (lf 15638012101) (lf 15638012101)) (lf 3195173) (lf 94560953106456))) (node (node (node (lf 4630585349) (lf 7822194192156302082076) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1117002666804461640) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772442787) (lf 765699902281170976) (lf 15772442787) (lf 15772442787)) (lf 3359079)) (node (node (lf 647179) (lf 1116994970222805032) (lf 647179) (lf 647179)) (node (lf 3959873587) (lf 134705744871444) (lf 3959873587) (lf 3959873587)) (lf 1957999) (lf 9060220968)) (node (node (lf 18143619768329) (lf 100061598367796) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 720650711867850760) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 3187075) (lf 1117002667811340360)) (node (node (lf 3422871587) (lf 1116992771199860790) (lf 3422871587) (lf 3422871587)) (node (lf 5167996941) (lf 5903651739295679725588) (lf 5167996941) (lf 5167996941)) (lf 3309867) (lf 954857684640038936))) (node (node (node (lf 7231862348606289805445) (lf 9150422815860589019164) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 1117004865827766348) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003074085041038983332) (lf 1044928583044513828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539313)) (node (node (lf 2214731785) (lf 6443188264) (lf 2214731785) (lf 2214731785)) (node (lf 65424633159703) (lf 134702523793446) (lf 65424633159703) (lf 65424633159703)) (lf 974947) (lf 1026915279751708683)) (node (node (lf 1279039888305635348) (lf 918844280247222324) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 1044942874816839688) (lf 55531042054213) (lf 55531042054213)) (lf 3260681) (lf 128649974726667)) (node (node (lf 55528894341157) (lf 954865381624414266) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 828759098391920660) (lf 7449731147) (lf 7449731147)) (lf 3359035) (lf 954865381221548056))) (node (node (node (lf 109960357789828) (lf 8412670146501176623132) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449485359) (lf 1117018059967332442) (lf 7449485359) (lf 7449485359)) (node (lf 136904835915977) (lf 8781442903887011250214) (lf 136904835915977) (lf 136904835915977)) (lf 3473789)) (node (node (lf 5570207763) (lf 7379517379178834346028) (lf 5570207763) (lf 5570207763)) (node (lf 2031801) (lf 134702926594110) (lf 2031801) (lf 2031801)) (lf 2040053) (lf 128649974415371)) (node (node (lf 103914386137229) (lf 6443188276) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 8781316788803793485836) (lf 125908377182341) (lf 125908377182341)) (lf 3211543) (lf 1117019159478976523)) (node (node (lf 88859811084653856798556166) (lf 1053952271081603136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832803989) (lf 12348604438) (lf 14832803989) (lf 14832803989)) (lf 3162439) (lf 1035937872303685656))))) (node (node (node (node (node (lf 548869) (lf 1117004865827602456) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 116554273030208) (lf 127005875298467) (lf 127005875298467)) (node (lf 2040009) (lf 828750302701420570) (lf 2040009) (lf 2040009)) (lf 3342663)) (node (node (lf 352267) (lf 1116978477548650524) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1117021358502264928) (lf 7449600047) (lf 7449600047)) (node (lf 1117020816129425608) (lf 127555698212902) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 109960223064075)) (node (node (lf 97866870849683) (lf 900814488306450476) (lf 97866870849683) (lf 97866870849683)) (node (lf 1414162721943142426) (lf 1103512763743715396) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7986798647) (lf 900819990092513334)) (node (node (lf 8117414155484147122316) (lf 128649974775860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172895966150788) (lf 693631313126834188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3408153) (lf 85765396856856))) (node (node (node (lf 1204363) (lf 85765396955164) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8633995070778330677320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7181475939) (lf 101165405093914) (lf 7181475939) (lf 7181475939)) (lf 3539291)) (node (node (lf 95118293049477) (lf 112155286732840) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477609) (lf 134705744773128) (lf 4362477609) (lf 4362477609)) (node (lf 1071986469458690250) (lf 1071984266475061296) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 774704907143184412)) (node (node (lf 116558232961156) (lf 9150539918246993887276) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 8781316786604770230280) (lf 35738356244535) (lf 35738356244535)) (lf 2007229) (lf 6040322059)) (node (node (lf 87046201075363972785569808) (lf 8633977046484216512566) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1663051) (lf 7453277316283856453644) (lf 1663051) (lf 1663051)) (lf 3227943) (lf 112155286634520))) (node (node (node (lf 4630814725) (lf 85767947190300) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8634103157169387765832) (lf 26941055131661) (lf 26941055131661)) (node (lf 13134604253569890156580) (lf 909828290536620064) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391851)) (node (node (lf 1187979) (lf 6442975272) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 101165808132128) (lf 12282388627) (lf 12282388627)) (lf 7449927727) (lf 116553870016523)) (node (node (lf 85231410240267290920763402) (lf 900822184887795764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 747672309632122888) (lf 5570617411) (lf 5570617411)) (lf 3318163) (lf 1053954470104891403)) (node (node (lf 11476983971) (lf 954865381221597242) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 6493974571253223391252) (lf 121509793800333) (lf 121509793800333)) (lf 3506477) (lf 109955995041816))) (node (node (node (lf 581639) (lf 1026906483658850332) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1117009263874228308) (lf 130304007577741) (lf 130304007577741)) (node (lf 131407277777123) (lf 882806693040783396) (lf 131407277777123) (lf 131407277777123)) (lf 3424633)) (node (node (lf 401425) (lf 1117018059967332392) (lf 401425) (lf 401425)) (node (lf 105015777091751) (lf 1103478677137915946) (lf 105015777091751) (lf 105015777091751)) (lf 679987) (lf 4295393291)) (node (node (lf 88521223397517) (lf 1035937872303685684) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 5903624713299868942348) (lf 125907571876035) (lf 125907571876035)) (lf 3244301) (lf 125351037239307)) (node (node (lf 94569074278532) (lf 1116994970223067194) (lf 94569074278532) (lf 94569074278532)) (node (lf 630857) (lf 1071984264596013076) (lf 630857) (lf 630857)) (lf 3244351) (lf 116553870213144)))) (node (node (node (node (lf 286739) (lf 1117009263874179096) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 6443188288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 190221619183690) (lf 7453223280784909303834) (lf 190221619183690) (lf 190221619183690)) (lf 3490125)) (node (node (lf 1400971) (lf 9150611967044938924060) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1103458883646619656) (lf 16040468655) (lf 16040468655)) (node (lf 61030076604459) (lf 1071984265803972646) (lf 61030076604459) (lf 61030076604459)) (lf 109960223064088)) (node (node (lf 46731190542357) (lf 94564442964012) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1103512764146368586) (lf 105015911211163) (lf 105015911211163)) (lf 206716307161204) (lf 102263641604154)) (node (node (lf 2080595991) (lf 1117021358502264884) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 828750301761896460) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3391773) (lf 918820090991050776))) (node (node (node (lf 1597587) (lf 85767947091996) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 8486457146985404858440) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772459235) (lf 909811792090808346) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 6346382602072256233604) (lf 136347495333928) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 765688910319009804) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071985919098699946) (lf 15570763846) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035913683047514123)) (node (node (lf 84022336846697872777953286) (lf 1026915279752134700) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325111) (lf 6272586614173472079880) (lf 12819325111) (lf 12819325111)) (lf 1153055660864929980) (lf 126450682822667)) (node (node (lf 10805805200) (lf 954863183003811894) (lf 10805805200) (lf 10805805200)) (node (lf 129206375243971) (lf 909828289194442764) (lf 129206375243971) (lf 129206375243971)) (lf 3408169) (lf 125351036780568))) (node (node (node (lf 13221568645) (lf 7379517370382741323804) (lf 13221568645) (lf 13221568645)) (node (lf 11068262641749675245580) (lf 954875277229064268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130307766132933) (lf 882793492593016864) (lf 130307766132933) (lf 130307766132933)) (lf 3285391)) (node (node (lf 1433735) (lf 109957605818408) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703204) (lf 1103478676735262756) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 16040911023) (lf 837764092583575563)) (node (node (lf 837755303000948874) (lf 112155286831156) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235326147) (lf 792708305905909768) (lf 15235326147) (lf 15235326147)) (lf 3482023) (lf 1026937269984591883)) (node (node (lf 15235113123) (lf 7527172404258653405242) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472097464460) (lf 6272631656766815633428) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3391797) (lf 6442876952))) (node (node (node (lf 40134926082057) (lf 900805693421453340) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 9150611997831264501844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130857454854370) (lf 1044942876695887908) (lf 130857454854370) (lf 130857454854370)) (lf 3539321)) (node (node (lf 10805715081) (lf 918828887084269612) (lf 10805715081) (lf 10805715081)) (node (lf 101167352135846) (lf 1103486374122078256) (lf 101167352135846) (lf 101167352135846)) (lf 1859763) (lf 116553870114827)) (node (node (lf 121506572230805) (lf 112156226453556) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840344261) (lf 6493920523659648335884) (lf 125907840344261) (lf 125907840344261)) (lf 3244303) (lf 128649974775819)) (node (node (lf 1026915284114751620) (lf 9150639005135377612858) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 87965628104726) (lf 6107603027) (lf 6107603027)) (lf 3440961) (lf 126450682822680)))) (node (node (node (node (lf 1106053) (lf 136347495645208) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 126450683084864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1558295504352788506) (lf 1044926383350136858) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473749)) (node (node (lf 80999653353768227677749252) (lf 954857684640038952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1103472077786349576) (lf 12819226791) (lf 12819226791)) (node (lf 1630361895557480490) (lf 127555698245674) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 6039994379)) (node (node (lf 46732801122309) (lf 7527172396562072010796) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844155546) (lf 1044912088490803208) (lf 855787295844155546) (lf 855787295844155546)) (lf 1153058410180968632) (lf 102263641866298)) (node (node (lf 53330676293663) (lf 100061598449718) (lf 53330676293663) (lf 53330676293663)) (node (lf 40136939708425) (lf 828752500785184780) (lf 40136939708425) (lf 40136939708425)) (lf 3522845) (lf 1026906483658555416))) (node (node (node (lf 872488965) (lf 1116978477548240924) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 1026930672914874440) (lf 129205167022243) (lf 129205167022243)) (node (lf 15504007363) (lf 828753601639006240) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 253969) (lf 900822184887795752) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 1103512759985618956) (lf 3691421747) (lf 3691421747)) (lf 15906676941) (lf 94560953106443)) (node (node (lf 10256632915856606773254) (lf 9150620983040286703660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356162593) (lf 1044919785072312328) (lf 35738356162593) (lf 35738356162593)) (lf 1958079) (lf 954873081225707592)) (node (node (lf 2885984291) (lf 1116992771199811638) (lf 2885984291) (lf 2885984291)) (node (lf 128656485138570) (lf 693635708220522516) (lf 128656485138570) (lf 128656485138570)) (lf 3162411) (lf 94561490010136))) (node (node (node (lf 11074183301) (lf 7822257242551085383708) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1117004865827717196) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003074085041039229092) (lf 1044926384021225508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3441009)) (node (node (lf 2214731789) (lf 116554273030184) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1103512761596231716) (lf 1499191) (lf 1499191)) (lf 958563) (lf 954857684640038923)) (node (node (lf 18143888236557) (lf 125351036977204) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 101164197134344) (lf 55530505150531) (lf 55530505150531)) (lf 3178761) (lf 6443188235)) (node (node (lf 55528357437477) (lf 9150485882748046737466) (lf 55528357437477) (lf 55528357437477)) (node (lf 647239) (lf 828753600833699860) (lf 647239) (lf 647239)) (lf 3522869) (lf 100062001020952))) (node (node (node (lf 79174032212100) (lf 9150503880653881835548) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 126450683084890) (lf 3288719403) (lf 3288719403)) (node (lf 130857387704486) (lf 828759099599880230) (lf 130857387704486) (lf 130857387704486)) (lf 3391869)) (node (node (lf 1204243) (lf 1026915279751774252) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 127555160940592) (lf 16644513974) (lf 16644513974)) (lf 958565) (lf 9328918580)) (node (node (lf 103914654638229) (lf 116554675683380) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377247941) (lf 666609715362562060) (lf 125908377247941) (lf 125908377247941)) (lf 3195157) (lf 1035953265466703883)) (node (node (lf 56628540153895) (lf 109957605818432) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308434414017740820) (lf 101166210138134) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3547567) (lf 109957203165208)))) (node (node (node (node (lf 1597573) (lf 136347495694360) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1117021358502264896) (lf 1400875) (lf 1400875)) (node (lf 121510263619740) (lf 7453250302382673575962) (lf 121510263619740) (lf 121510263619740)) (lf 3391835)) (node (node (lf 95117487743109) (lf 1116987273641295912) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477615) (lf 134702523547656) (lf 4362477615) (lf 4362477615)) (node (lf 131407411962059) (lf 1071957878195994672) (lf 131407411962059) (lf 131407411962059)) (lf 126452897726488)) (node (node (lf 117108525670533) (lf 9150485875051465343020) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 6493920521460625080328) (lf 12685107357) (lf 12685107357)) (lf 2105565) (lf 109960223064128)) (node (node (lf 53330676293657) (lf 7822320307239519846454) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495625) (lf 828755799320117260) (lf 13490495625) (lf 13490495625)) (lf 3227941) (lf 3489988632))) (node (node (node (lf 1409392645) (lf 774704904257503260) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1026930672914923592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634112179769926238370) (lf 792721500045443104) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408231)) (node (node (lf 385055) (lf 109955995140136) (lf 385055) (lf 385055)) (node (lf 3691405347) (lf 134701985955862) (lf 3691405347) (lf 3691405347)) (lf 7449960551) (lf 4295294987)) (node (node (lf 18143619751945) (lf 100062001020980) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 1044923083607244808) (lf 175926222913568) (lf 175926222913568)) (lf 3195139) (lf 1117002668079775816)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 6272586620770541846548) (lf 42336231399437) (lf 42336231399437)) (lf 3375405) (lf 94564442800152))) (node (node (node (lf 1105927) (lf 900805692213428252) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 9150621000632472748108) (lf 95119232770189) (lf 95119232770189)) (node (lf 1892455) (lf 828759099465662500) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 3288473609) (lf 136347495645224) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1103489671985922086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 974931) (lf 1053936877918584843)) (node (node (lf 1279039888305635340) (lf 954873077803057204) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042086981) (lf 127552476200968) (lf 55531042086981) (lf 55531042086981)) (lf 3293449) (lf 136347495645191)) (node (node (lf 88253503491431971867082756) (lf 954865382027067450) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731143) (lf 1044931880505704468) (lf 7449731143) (lf 7449731143)) (lf 3391803) (lf 102260621656088))) (node (node (node (lf 109960827576454) (lf 9150539909450900865052) (lf 109960827576454) (lf 109960827576454)) (node (lf 3154468903) (lf 1117019159478976602) (lf 3154468903) (lf 3154468903)) (node (lf 136904835899593) (lf 855785095410728998) (lf 136904835899593) (lf 136904835899593)) (lf 3506557)) (node (node (lf 1812127763) (lf 819749696624312364) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 12348989510) (lf 1531963) (lf 1531963)) (lf 2007269) (lf 136347495333895)) (node (node (lf 6936696433977169445004) (lf 126450683035700) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670172896167502018) (lf 765688905285681164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3227927) (lf 1117019160754192486)) (node (node (lf 88859811120682653817520134) (lf 1117002666804314176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295802005) (lf 15570763798) (lf 14295802005) (lf 14295802005)) (lf 3211591) (lf 1053952271081603096))))))
set_option maxRecDepth 524288 in
private def p22127 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c04c42d389f60b4a168c4fb05a10b5627d82d487f313e41fc43f789f20fda1fac4f907e90b3e27d82ce87e713e41f9444989ee1122221c4f70885111627b84448c6b19a432045b18cd216c2317c6690c69170633c85c08b1f19e42c745418cc215022cfc6610b3d15e633085788bef19c469845f58bee17d22f1c5f70bc5175e2fb85d68b9317dc2e445b58bee16d22cbc5f70b2d18b6317862c8c4b18bc31246198c5e1862307c62f0c1d165631785948c8b196c32546438cb6190a31bc65b0c6d13a634184e88c7b1a0c32246118d0618f22f4c5e90c2118a631486508b4318a42d0459b8c9e166a29fc6730a7d17e633985f88b3b19cc2ce45198d02146233dc67f0a31197e33e85188a8b19ec28c44e98cbe13a200ac545002915062a080148a7f14fc00a4d2b80ca34aa69ec0ff00c634f26afc06b1abd355e27d8d569a0f023c6834d03811e340a682c08f1a0933fe27e8cfe99ef015c67b425d811e09721d8c091076102ce04580b288af13fc22b420980d608221dac091076908460358210841b01ac106420b80d6082a107c06b041d090604782408473023c11c423b811e08ea11fc08f047d333e0478cce80ff01a403f40b1811602c2057c08b015d115627f845488bb13fc22e445989fe116222dc4ff08b51006280840080f701a403d451789fa145a0a5c08d0295053e046814e99cb013c6724cbd80d632f26c2c43b006535262e985c58cb617120c0c0df1a9105fe0c0852d02fd360e02480e919cd179e18e83168b4f169c33085e69b03013403b4d7f810603641258041012d35f61388d7b81da0ac2664c1d9199116e60df81ec844f16e41134ccd811e33322b8c069009a01ea206c40d19a103162b880c48a93152404d4d79810e150a6a3c5fd0aad151e03080890a8e35c2695c27f1a55182633986088c03023c14480d0876702441d9456f88c6351a2b5c0c50ad615bc33886610aae18040398007071535de0c8808501fe0b6c2a14d75806e026a6b8c3d500c20d146b84d7380c235c61cc838c8aeb15d40624d6f87fe102a098c061027a04c26a3c547071d34c62b580c48b57018410a803b00e1160e03085830c5216ac0fd800f000a34c22c1c0610abe160c6a3413580c204f409a4d37802a031469b853e8bf719842fd4d6d838209ba303c5e90c0d15262a480c49ad7014c12f8d698382079a2b6c56d01890aae07682aa9acf156c2b34d2580d63492111c08704453596150833e8a9b15342d845df8cf2177a2dec51505f915a62de86290ad1358e14582b09ac3199c2f74d5f85160822286c50d0cef146433286790ced35762e985b38cb616ca694c0c51a5201ca6adc51505f134961458d248c3f19e430f4471897a11c26acc2a70671199e33486668ae715cc06246138cf2184a2eec4fb05720b422aac3390aaa17726abc2b9059d16e60628d370b7116de33885b699f3013467c4d558cc2169a2adc6610ab5352603282171a91354e03181308a87018c2a14d518d06177203cc04b00f1352601c80708acb19cc2b24cd189d21464668865e9a8719cc2dc45a380ca35222a4c56b0ce2158a2a3c607018a15242ba453d8b4616ac29e85470aae18146a14d4f8ade03126a1cd4300e93536062838d0ade352e33086009a9306ec0fe4d4780e2000c0974d459a8a03122bfc6610afd35162b88cf1025d150e062856f0a8615fc09b45cb8a8e172a6a1c007071915ee338857a9a6b018c69a4d4180e234fe0628d299a52155a696cd2d0b4534f60c7812e9a770a5c1774d398ce2168a2c5c6730b1517f633885fc9a6f19cc2b6414d811a053269ac0ff1a6703142b785430afe04c22c0c5810c9e16a2698c12f00e234be2bd8d2d8ce2155a2bbc6730aed07c604781f0876f02441db46478a8e16aa11ec6790c8d07c6149823c83d307a400e81f09a5706ec0fd4d298ce215aa693c06b052e34960df820880fb01a403e4d2387fe049a690c06b052e06fc105465989aa153e2a786588ceb007c01881e68bb719d428c4151811a05422a9c5530bb5346668c85dc839707240e584f09a3f028c1e94d1d8a06142a68dc14502b9173e33c85ce8bd733a401945558aaa17aa2ecc5eb0d0617622e8c5d1067615362a685ee9a331a0c2e64d1785a233ae28c8ceb0ba1345619d8d138bda152e2a586770a31344615b81f705bd343e2c886158cd2185230ec61d0d0616322c4c10509e115462a885889a1b1a0c30e4d0b8b22342633485d09a0f073c14a823a9a0b0a4c11c4d03852208ea680c419096e0ddc1e44cff8a76145a67ec01b005e0e0267dc3150632023c0e08293047509760e0825d047101de03480f100ed33e603483a300f933de081812099eb0c7418c45e58ce2179203cc06901de01e2679c60319e3193c2c04cef89ee1124676c5190c6a33ae334867a99d3070c0e284f099cf01a403b4ce581de01a41cf807899c7245418e89cc99c301a41d0807a99bf03cc1584cdd8a320ce433b86790bd9336e20e83210a5d336620e852e99af0ea466ac40f19a7146430e8cd18d0619d2667c49b199b0a5411e4ccb87521252664c4f50a1a1114663c6650c6719e43194cc5849a330e28c85c50cb619f2660c3a90829144627a85108a1f13d4282850e997f0af41938302997b071c148821099770a941264cb983ee086a285c4f50a1532de1f383eb14b9) (ReplayFast.packedGroup 6 0x196e0c7865a9d630d442784eaf8192031c1a6805900653ab613f8202826f064c09b4eab81d201ea397c72f0a213aa624f8351076921f632f86450921212e3228622901b212c4068797022221f2406c10d022a2032425c7d11096043c4bc4ea780d6082c01480d09d4b1994319844282bf18740af4ea3809601f2750c35d1d3f109c2214e6189be13847304e9d86b6110a74dc1d905a6174c2ea86370c32111427183f49d3314ac2948185030601440594e85885a3a12701c45708aa016c7014e97885e08ac2544e95897e10ac2484e93864212ec056826e9d230d9c1ba80329d1f13ec72b4e8d89f639aa745cb4519020e5c641448f98ea32142478c889d1318bc32b4e87885a11ca72cc4fb1cb13a1623d845499a3141c2158cd09d070c9429c4b9f84962e7a740c42509ee334270cce19084139fe30c83f29cfb10741e74e7b89ea39e62a58e778cca144273ac4df1ce7142c71b866497832f245e0815716e1154e2a982d09ce312f429c4e6f8c6e174a736c2b705a139ae6758d569cd304441688e5d1cc9399e0888e6587de0fd2731c515179939861fa8e5f85a239762eb861a9b87022c0138019011a370c0bf4e5b803200a40f34e5999d60b3a233c46709e1395e32c865e9cab197c31b84429ca709bc728c0cd018e0ac2727c42d09e1393600c802903d9392e37d84929c83109c22242e18a0a0b822a9c5d71c810b86170850b0aa619ba724c2b91a2d0abe06680c7055d391e2a7865e8efb1df42a24e459bfe0fca721c4f50a193906337850a9c7f0a440e3820a9c7b34bc0974e3b851638ca71cc055016538de27d854a839f08842ed8d51060507360e681cf09e138d627881cf063138ce0df820a9c630c3c0a74e2f81e60342716c3ef0821331e663850a9c57109c2234e299c2e034404683189c4f13d4712c6770a1d388e1528cdc9c4313542a7866a9b9f373c1c544af895e12cc1d84dd587ae0e646ea838e9c3f00dc1de80989c3b015c0934e1b87de335a70cc62d0cf5385e047829301a1385625984a89c2705ec0d74e11820a0542699c0631a65383e12381bb0445383602d80329c1710dc2784335861e0a4c19a42b3861e3412133c26701da02ca156c2b301960ab22f7cd090bdd382620e80ad031104ae2128444824b04ac00d81249c0f13dc33d460d89f2197a1c4c60d07850dfe1bf801f0711381602a83c51c070d341c04e01856e175c1674dff8c3219ea6fec6130c66110c27183f29bf7020c043871a9bf30ddc2004df78bb618f424a4df58cbe191424b4df386ee116a6f8c23119e937be21784a68c1b18f43064ded8c3219b42854de9810a02246f0862187de18843bec61507e91d163a282d08ed7047c200475b886610c401944db8eb6136c29d877d09ea02140448cd308251d16270850a8e5f358419d471b854a094226dc4db0ed5058608a81608df7191432f46af846212a226dc4db0eb5189e2cb851889e7176c15c8d51060d136e26d86af010a022427984150c4a19ec27d86fa89e7136428c85971bce1cba26dcde90e8a02140448413010a021c3138d0d0bc6176c26d84f3060e14bc18f871a9bd708c41894de99bd637a43574deb8e5e02140448de70b1a165c686875b082a136428c4de9883a37a23bdc2b9060d1dde0e0823a8e8b37ac1f48745096612dc3bd87771bc702240438de29bd719146f484b70eee13dc32f4de987d21d126f3c085010637960ce815e9bc7109c24b4de187de10526efc08b01d603426eec01b03cd376e02b81ec9bb315942ff4dd7871a37566a380749ba713fc0f64dd1886a129a6e7cd4700e5373625d83d099c303c40278ce09b97064c16d812e9b93036c02183c10135368e2588da28a27144c2974dc7807601d26c2c43d1b090c0620d852e844f021c1408301044d00562d080149b8b0d3c1c04dc3824e106c0c24dc187de103a6dfc3ff070936f60da85ab1a5a07ea6ddc0f11b730e8c03f4db7851a35ea6dac03707360f040398db39ace02626d8c4b3095936be2ec83389b5b10bc22a4dab8642061a2cfc4190a5d051e1808191028d07160e2842f03d908960db82250b3e07826d4c3410715369e1a783849b4b0a6c0684da3885e12b22b4c03701aa15a26d0c2b9060534666ab8d190605367e1e080989b3b0e7c03e4d9b806207b26ccc2cf1b2f173c2f683389b2b33a40f64d938a2a122a6c8c45f0911363e15e83051aa2176a6c6c5f70aea155c30380751b17001c1c54d898a6a14ba6c3cce903dd35de03a8d759a5a34aa6b9c341071934f625a826a84db063c07f8d5284d309b429582689a6312cc297468388a20e12340cd0d081d19fe17f83348cfb0b5c17a4679896a09ba2b4c0970ad208921a7c34f09e116ee0388d2f1a79167e2cf85ba8ce703bc338c04b19cd19a61f7835907e516a62d48cf1026d198628a84888cb703fc09b4549810615222a3c3db0a8d14f6033853c8ca30a0c6bb4131831604c2327c3d71ae5192e0418d748c83015c0f3407580c201d2038c06100e101ce0308072888f13dc2234147810a051a0fdc06503f5026e041809a813b020c04e4225810e08921c6c0670719025e0418096875b02241d6438b80ce0e2a1c8c06707210e3e033838e83ff01940ff420380ca080a0fec06503f908060328200826f018c09b413380c604ca097c063025d0eae04483aa8133)) (q (ReplayFast.packedGroup 6 0xaa216cc41d03110aa603482d9152a0aa477a83eb0a2a39e43b843e182ce02c21a4c3ef07e50b6616c834902723b9a1a4c0af05520d241e3c40505f90d261cc83930816145476c8ef084bb0c2412e42e183ce116a16ec2d706690aa61a48069015e0e545aa8ef700d62d141f582a90e160bc429b8b5b05de118c27784770ed10aa62b7877100d22ca40358b4505b60b745a9850b0cca14dc3198b5b08c61da46fc8476834f062c0d2c0f91aa506066b08510815f3b6405741798836100208dc2a5067d03ee1cd8cb4818b05e429740af81f602bc7698c3e815f0b6407d8bef01f201ac61c8109018a2f2c010818104f2155c2db857b1b96313408d8153015e2e445c38e31029e30f417f8e0e815f0b6406280fb0236054c5f780f902122f2c0358c390302155c2bd8dcb0abe172c13c821701be032400b80af04860aa419d85f51596146208dcbef01f204245e5806b187206042ab857b1b9631342ac859d0aee159401c811b07e201ac61c821701be0e4c06780c9004a005c011839b068e31443418381070a30cc1dc8441036a02640f08b91048609141e380af187a08e4159831f030503ee16c80c500720e4c03580dd027e0f8c76981a5017e062c0c68bfd17f22fec1cd83eb0302085c6008c030aae15642ae85151a7215dc2ce859b034e0f841f8811b001e03ec0fd82e10d450f860358bf9004a005c341838517ea11040da82a503c1069606282d9027e037401c839300d60e6c1f581a50b32156c2bc807107c22c540c08bf91916198c6464b159942328c5fd86638d0603e41f8811a87c70b640a980c507360f8c010814a87c705540a9813f01ba0324035805f002e2e1c6098be9185a02c40c583c5185e3b4c04483d51842060413c8d3e87c3198c62a821518c103160348b2b05b23b6459e818b01f204e46a9857f0b3203941f581a502a6056c58a80e500d22cac0c580f90272354c678806b168e032402f8017015e090c1f08b4b04b20fac1f18b4f0d1209e406243e181ca01a4595818b01f204e46a9857f0b3215f46a1806b168e0084043827f037634cc11183e105fe06940a781551665364620c840096772cec1ca8b3c9adf2d7c1ca8b5c8137092c04d4c4f885a1152604c66b0a212c9e2fa8338964706d40fd4b1f844232fa58ec5d705a92c662fb8d330aae000c0384a939cde11222d1c27f0b452a4610a8dbc8cc70a7410b8c54868f0e6462742d98ade0b641c98d6f07d6198c1a380691a461d061ca8b548d33076437946638cc615bc1c9840a8cc70d2416c866307d615bc34c806916be0e4c245469980d20e4c5af83fd07ce1d0425b8021002e008c62281e70e6e0482331cc0905b1119e27082d085b30b640348b2306930fac1a342d987320b621a3c69900de1b2216cc56f07d60e4c3b88ef307ae0d241a38d910d120b643b44347819201a40728346869301a458c80c903160d1e0d88b1a85b301a41a4806b163a2c645488a9300be0b641a38b27056a119a1a4c06900d62c7406780c904f20ac458f43479a9e352c1c8801106920d1c2a182dd0cc50b6623182851a9e352c1c8801106920d1c2a182dd05b2198e28584e90cc537e61aa84230896110c3b24d358c06352c6788d4f0012354a691c56f05f9312e216845696933b5c5a44c4589161224216845a98130e4c2b78d6e8d07009400b8682970f2e1c604815917212e1e0ad8155170d31062bd812e97972fbc09d8bca97db0c341664b57883237e239bc4bb015a0f4a1d5c34507551c460c78d348d1f19942e782ce8d0f07646ab45ab819206c476d456f8e6e14542b78687080a0e4c06780c900d601a401280170d1e2d5c6418ca9070a16ac1588ebe8d1f0e4c06780c900d601a4012801707320e545a28b55070a16ac22882b11d8d1a1e28a80690192008400b81b10d323b6c7648399072a348c5aa45d199522d5a2b7c68f0e6e1454064806b0042005c0d88edb021215bc17882ef024e0c9416184090e221c7c76a86e90ba217722b7c407019206c439b851500d601a402f86871daa1c1c6228c3716722fb41eb82db01c204b4620853718960a142b747379dda101c20287369def01a45ac4ef380d22c9239bc0c9036201a40108017024e1cdc7798ef11dea04e459247378042005c09380c903623b5439b8ef70dd1375e00980051bad3bde0888bcc9deb01a45964ef38732300c09e8c509de301a459f468f880e1a3a777c3610bf21562776c4071dce1a3a76dc0691db532a61cc839b19513bae2ab85fd071537666ec80989dd312e42974bd583b22f52773c3eb0d3116ae23f83eb0d8107e62d5855703f217da6ccc2b71b313b962e785ed18f30a9c19f4c5580d601a45a38c55043231e2771c12b1dc339bc1674edf8e161da40fb86c89db72ee476d8b2100d23b7609c8b289db72ee40348b3897733b6c09e813f17713b6e5e4813b17d916a62d482029db303240d84ed784262d42704c3211c113b5639d868f033e1c7a769c0cf01920ac2768ce5d0bb93b3e035832f1d9b0b0c1794ecb80de2ce2764c06917fa2d5c09e8c449d8f2d041098b4c9d8b085c10a8c5e9d8712e422e4ec180d63a1a75fc06916ae085c64d4ebd8aba180c1cc838b000e01ca29ec53d03f93aee18e83149d7306d414281fc9d5701247554d9d809e367275bc3c51d6b0d341d84eb38396082266cc31f19b1) (q (ReplayFast.packedGroup 6 0xad42788eff011a119c39e8dee9a2f13ec68b4f438306061c07581b09e830c7c3414f3f851208ea79ec2950a711a0e161832f0d060bca79dc51d0a713c5627f8f149e7329741f38a448ddb1bb42084d9f89ce367a6f7c41b086610c46f784009e6f07541674f3582863302799ce9708b13cc60a1821f0939238e47182ce9a0f12dc6834f2f89fe12dc66c4d9f9b3e1002796ce9708b53cae67481e68b8731542e14f2985860cbc18a4f27843e3c96161832f062513862708e429e47270c4758f2183aa183a78fc5051ce53c762a585ed067d3c6e0ce8f0d02c53c6633385109e2f12f426a4acb80660b245654f15859210cc2784f1384960b52471c1d511c5366615281dd1b310d461a883b69e2306742104f0f83360572786c4fb0c4d3c2e0ea8cb89e1307740ec88989e0f24b437589b69e0b10e42784f0383ba076444f4f0180de0502341c68306253bfe18c8315052608ea3a2c4f50e8937d618b821f1be9119e27a85451a12100408484671ce53bf627783129df701641c14ef983aa2382270c4e119193bde1aa810908013bd602d805708013bce27d8e009de313f416184f09843308411d431b85860c6a663ccc71d3d3af614e8ebc9cff39fc74f4ea186ba3a8473fce7f0c71347e20e8d1e9ddb33b474f4ee782220fd2610c43318413b6e27c8cd29daf0fbc75f4dfd86be37f2764c1dd1bf5397e72f83f889d30adc28384e89d8f17d46b24ebf89f23912347c68f0a1d3af60ca833e966706740cc87ce8dd70774307c2b7059d0f0e1af84f90cf61514375860f0c5e0f0c1248b32963b2c7428c4ead897a11ba700ce010a3139860ce8d148deb398437a4ea58cf633ac168861909ce0fda74bc1d1059d3a260ec812a9d07024c1394e5d8dda0fda724c1430825383e0a58cf49bf7109c6fccced08891a3e15b868e90fb109c43e4df7833a066440c4def823a00ca6f1c4fb1cf11d0e3a188668ed710641bc876a9baf13d427b898a8e7b02bc39e471f815e1c7a6eacc4508b9372e14482409b7b00bc1db477b82861dea6dac02f003e049a6cfc10905a1358631e86529a7f10b423b44d989f6392226bc2951a7d127624e84d709b2125c6a9c84b082912762ed8df51a1a12726a1ccd31bc134fe1208031076d341e1b78e849a07074422d46f58a1619942e786130de9324e27383f4991b1a3c28847458a9615143328d090e89322e75883b698c706740b14c61884a3952627c479189d3166213841698ab342416a4c39822a30e2626c033059613c261ec11502221e2a61cc19d1cda30ce2f7833e97bb2f745eb821317a530b600f81ec867b344c19e4c218382116a609c36f08b5300602d83d297fb0dec5fcc1e508b52fd627a84f912f52fbe1bd83d2972307646774787822204543ca46e9815e1ba23a6c28905611d0e0cd87ec8e6f0fe472e82d48e4713dc37546fd833a057237dc19f0f0d1bd61fa86ed89ce0b42375c4271be9089e0c882268dbf038475e46dd81c237522a3c0e10a8d166e25a859a8137010404d46db8a0213c236cc0db1b3d1b5606d8db4839307245c841eb80b607aa366c41d0e6d1b1625a8e968c970354325464d896237ba12ec29304b912862508d068c9314ec29c453d88c614f224ec4e30829126604280870ef5125614a80d0849f093c24c849d0929171e2e385c51bf512761f4849c8b8f13ec32f449d892a14a40448083010e1dbc25a84b10db61d9c0ee82530b86171c684860f07860d541af874d0802042416a4499892a126427d8089010e12746f1849709c6192466b87588c9312e466b86d88b7f11e423744dd837e082224ec4fb0df5126627d8089010e37dc04180871986134c128449589f6020c0438495097212dc36a84990937330c1284499854a1c8a24ac49509f6020c043874309761b746618251054a1caa24ac499092a12d425d87471bc6109c324862f082e1b1224cc0870106077412985c909f6146224ac6d509661b7c6f184270c9218bc20b86b688930b0c175441783b21112127c4170df2093c37683e90de9093e12784d309ee022404384b31bee1bf220bc24f09721b3415186b8849f1ae420b8701092a1bf425a84b10966093c36686f90dda170c0eb862f0936112224ac4990c9218bc20b8701092a1b3425c84bb0df21bb4213844309370d6c1af86eb08121bba24ccde30df212e424a86cc849f020c04384b509621b3437c81d7049d105e042808909321bf424d86490c9a199c312850b09be105c378449b8112020c0438de3092e1be426e84b90a161b3433285c104a1125628e8083010e1b9c12884950b8a17c4741833889331ae40448087096a12c415686cd0df207a40eb8c59093a318a24ac0890106021c25e8bef0d9a09442df863d092a1bf424d8499055a324a5f7c4b9096a1be437e8de3047a195426a4be98516083a5e5c02d003607b22b5c56b000200346e74b9185ca08325c3c1bf04192d6e277847296ab10bc2588456895f12bc2544b5381be14f25a5c2950946134229ecdd70a792d1e0dd8eac967b015c0944b3386be38aa07dc39901f52cae216846e965303c41584b159d1213520f5c25708a207040f54acb89e20d3c54ac43900651a0e0e38d028cc703bc6dc45cb896610ec1d784a68b3708c413545798516082a1f1c34107ae37242b38d4b07150aa628184251d4a142a057c0af0732) (ReplayFast.packedGroup 6 0x3a8627b8ec91cea2552095c62f02553a5e0848d169cdf050c0c143c387520f0a71ac1111927151468b8615192538ae10f82c306260c947114a11854e1352505c111163926661d382a509ee14642e482550126197c31b8e2b06aa0f2a334c2a50cd1256615289588b87152c2f6811a888f0d54223425383ba170c129491983b22462485ce351dfd18863108e2c91e7075c3cf47ed880e3d04479890b0fd925660cf8f1c9233183c7378e409217101448583eb1232246c3dd87c911f9242e27d8e748fdb23cc2038f410166242c50887ed13320adc7348a0a92270774486cee11c81242e4ab840512262434485495789f6077447cc5451a1218bc16784e5088923ce20288f291ef194c19c48f3880e02cc4ab895909f239d447c88f311da0fbc75088f69ceb0a947118e4f8a96244619286551e2e1922486c90d120e393c4884e57852a19224acc3eb12bd255e4a6895912a6255c4a88e4f86ba0fbc73f45878b9e161a6fdc42b0a0e12fc232c1f708c9282e2028a0a9bdb067c70c4de3880a257a66bc111135129ae1af8ed6944303bc03f496d89ee3b224a7c4f71bf523be0288126914f0a6475947c9856e39a21a8c45500b6079a059c3511e5e14ec05946538a9e17c21a8c3510ca61f244c3897d12e225dc1f784f919ad1f263e4896c8b7f10b42df47c989f20fa44a788ef114e28843e44a5b897a0c943244a51854e241a510c19f1d8e1462501c2a309a926be1528e56932b3434208497f87d62882460c055030d194e05986531e8214ec79788c112130bd467f48c188fe11e44bf84fb0a9616bc4d783e91212265450188c103aa0a8c65c49af8a9619541f489af07d6245a4d7c2a509aa0fac25f8a2492ff0fa41f58a2692df3a4422a4925856a3a5a471c2a509a9194e05988e30ca524861ba845891c713ec29d8f2f0cf6189428c85d711c63d041a8831f12de0adc16781d1124a24847ab8ed71c9e0d540a18f4f08b124864bf8920924b13ec2ed863d0cf6189428c85d70a9617b44928a511412298c15283a91d2a29ac2168e491bc525be4d789ab1c3626ca329cf41126226ec27d865291c73d0429d8f2f09f611fc23c896f0a9616bc47182330a96195426a83e7097e2902471c9211356296c4698f0b14b1194e15b85190bae238a308c6110ca5296e49082a311a525be4b78a5a9bc70adc307833f05a207440ca810908ae14a40c1496f88fe0f9c52142338466243c153889884670a94119493b82220b52119c2a3118d02ce11980b31276378c4b746438cd6190c2324de387d225f249dc0b3127608cc4cfc97307d2262249dc23301660d445fa8de306a225b41f48e25133e24ea4b6c3e912d9378e1a8831f12ee0fbc33d86251e9a050c79483f39c4a24fa059c23307e6378c05984fb125a15146848ded136e33ec3074ded89f624b432f85c5063e3c94509821f197633ee0ea88de99830a6410449a9856e345a059c9a907de13ec33d86191dae0fd408481111982267c27d867b0c4a0fbc1aa80b30a8a34243ec8cd119ae297c216847b1e6502ce15a82b701663cd44d64cc1935213ec2a28d091272267c79149a986a229b41f48a52934f070479f49a1885a11624cfc31f1e52050c7a940b3863e02ca4bfc1d511a519de216847b08e519a60cf833e87e708cc1f983510cee19a47ac897307ca25aa334c97112c624fc4c4897712fe25f21f9c6770466267c33483f31eb626841f784fb1dae0d6466b8a4c934332dc51443f389f626a44d3854b0cca143c27d89a10cf60d6430c8e7507e5269e4d483ef09f63b5c78f835919ae269a4d4cf1f07d626724bfc3590a0a25fa334c6691e71267e1a88cc1133e28cc1f28a52933f26a478f83e5133d26a678f89a8998313ec5368e25135d25fe6f683488cd313ec33d86191e3e26ac4d18669136519de1198cc106a22fd4161831f1e52050c67d8f53130219dc4bf4f5399a638b267dc96d12be0f944bb40b39e9e33ec77f845b003a14a4059497f9a3a0b844bf4cc18466378c1a88f5309f60c7c79481430cf618946608e2d1eb7295c1f28a3c998329747a38a7b19822a1a059c183030e03ac0594f53863e299c5398a5307523ca4798cf311e49393e1f78cc09ad30074018838085c313fc7274233896e3d4c1b782e11e5e0c7c20e8bef07a6022c1198f5b08b614d46b44f5b863e13bc29a83129eab0dac22d4f539eaa0d547a98f591eb63b5c4c04f5b89f215146848ebf1dae139c46f8f3712593d667a984f91cf13d5e46e8f3712513d4e1a88e7b1ea53d565f784b71eaa115422e843303cd3d565f7831f1e5e12dc2448c4503ce35a40df85331a7d2fbe20e84b701522fba7a9ca6d07d628ca7a8c2a3049935a66b481e705920c4a7a7c4ef08663bfa7a3ca7b07de29b2713c08b01220f3a610cf45062508ce61080cf04663d1a170c031003e10c4170446787d20fac4ae4351880a119c7a083511c4e3d3c1f489729e9f390c28283e91275389e4c48e27127d3c5621584bf09250d466808351096e37cc78a876b03cd3d364be89711982261a7a5c31f1e853d2618a8317011e3d1271cc08d011e0c5a233c46706fa0db41bb831f0836370c78a8f47019238e40d883ff0311370e06381b11b853d1e18f8f450066052477f4f4585920b2c0194def83620612233c41b0802047c08484031e2a101418f84ff1a2e)))) (q (q (ReplayFast.packedGroup 6 0x3904664863b0a0a175c3858d571d9e1c5a02fc2a90996017a344c31d1bd514262b787710de60aa403584731d82108c3b281d91c550aa6154876900be12f4281850b0cd6153c5088728898b07d41188efc83eb12d4357405f80d6017c69f876508ea02bc39d847d0ee23b7c34c870a80bf1ca415380c9019e0ac434487690a1207d42b787710912140c285866b0a9e017a0fac1f5055315bc3b841f58ed2032406782b100d61ca41538c7d097e1db439487690a06142c335854f0b6602bc39d80c9019e0ac415385090d120aa43b2842f0962017c10d839d1a05017e05782a70a1201a402f81f519462d3c5fd8ca51db20e742628c3f194203840c5813d007a34a2651c46309a914260358ca71946118c63d42a98a1201a422082a909060d541d24edf8e520a9c06480cf05621104284806b05ae3d743b68f5f1dbe120c63d4f5f80d610d423b4f5d8a0a109c66486f28d3301ac34c847709de0bcc19285110cde17d46ac87288d33132c3b684270d3238aa7adc3711d091b7e1eb86de834f04e40d34659815a19625fec4bb17f9135e25184d69be712dc6f9459b863a166a04dc0d90135384e0758e129e4712e47914dd789f6375a0fcc06503f1351627b8e189a6b018c6a243cd80c634d21e5c3cd0a520f2a6e7c39b007a01ca098c13d0dbe0e6467881310022000c6e74c3398661772789c54b0a8a17b46848f13067d3d6627b854a8247016467e81229eaf0c946ac4f4f809601ea267c4cf0a713d361538cdc9e9704542ee4f499a363d0668585dc9e7f14e414a83c3062e343e082814a87eb0fbc08783f51a1e346a79ec28f1c5d3ce6027807c9bdf02340458dee9e6b022c04883d08c47023404580c70c453cce27782ec9d8b106c76280329e4710cc0f184569e3f032c0d84edd806605247a444f3844213ca126c22104992ee65dc8b391dba2c8278bc37707a5324610f8da086330234047831898b714840c44b9f99222e7c62d4def818e37ba783c0911e0d3c2e17e82ea8db30a2414784a88087010c36c435189de070c1a84ddd805a3772783c34d00653bde14982409813302447d450d89de14325fac4fb17e93b264ad88c903aa2452763c29704153b1608e81491e951b0605789590d813a8646888e507ca2352739ca9309e125664ac8b411d8a314a712c2b9039d37360ea821a998f07546ab4c09929608844c74a93858a30224acca9312b130261638032952b0a641054a938432084c5a24a8396b2327410b8c8694ff3a4452bc2c709e128960568e7c937313ec279495998ee3b145a64941859a0d3a2b5c0670ad524c602c81269217040c2784659883a3732311c1b102fd009627f842f096a08c425484ad12b20ec41a684551282116c0178025126202441d384bd0642132c48584f1014209bc14e80f31372106c311847f056a074425e865907d6119c1f4899d1196295c51246599d1e196252bccb91aba0b3a32cc96307ce25c2311c9b50c4638740bf46239c92196431149b98a5e062429d8489080638724daca5707d229ea4acc42f096a08c4256809109520c84056841d17fa3a4c1d78271051e078c15880c901e600cc0a48184928308c41908f24926312d42178231095a12a41d88025097a0c8449880a104de0a747108510926310bc25a8231095212b4048890b899a034247fca93059d1fb610f87ec9097297c1d48a7e8fdb0e9c24b455382762a42286c3531e89137e0eb8b1487e7065478e43c386623cf418940b387e602cc1e187ed1506260c78f8f4113710f0e28683c301660fcc2a982c3056a106c27a884b1e3e345c4da81091e9639cc0a184de909713d4425450d9e8202cc1e185010aa60fcc18f890b028613d42a5866511fe143426fc4df133123fe28789b4909738944a0455381660fcc3f683c308060fac52444478922212c20943f38786106c1f989590aa6111c498455387862a541f98959083630247a088ff0a0a0adc6638ef70aa530261e18c0907e52a561f989590fda24cc60483c2943313c421b8a9487e728644ac84f71e820fca716c369080128664ac87ed1311256650c89589c5729a42224c098836111e27b81dd088e15124acc3c308361fb427b895909ee151422381dd122a37b43e144478c5e342416a82cf02121394223840092b323ec4ad89590fa50f0e73d83c30fda02cc53780b30fda262c27c867b0c3229f44ddce671041266633d862508210f0e50c83c28d0713bc23743c3937613dc3f683c311f624b42a286151cce1f0a1e1c7ed137613dc3418e2d0a8a18541e1898f1cce20921e1c4f70cbe17142a28d0907de0c7c1e18c0903ba32ec10f8f251c5610744cc4c0987860a9427b854b0bda0c7c4b9833f083a13dc33d86250a8a18541f781951811266627b867b0c4a26642074e078c4a381a716c6830fda256c27b85450c2a399c3f846838fda0c7c34184f7130233ac7834c0987ea042460481829c5725cc37589ac9813050c7164a698c6e30224ddc9bb143313dc73c49bb89ee1fb44938a731d9225ea340c6810c611fb67a089bb0fda02cc4dc8a19080a29a250cc9bb0fda02cc49784f90a8a34244c18ef90c1d26ee3f68ea1143224c44c3831f03ba13dc32f8ef30b8a26ec7158cba9d431fb421384f71d4223d432f86371d8d2c561538b151c813b8631d86330bea195419c8a5b94b61352763c4171131) (q (ReplayFast.packedGroup 6 0x23c45b9467f827a2d8a111c277048a19fc1114f979f0e32f47cac46b16f53e4e03480f101a13e460c6827b0bed383604382811a9d0d3e1a78e0c9a0709d413b827904fa2db45b58d0316f93e3e2698b6e9f1b03bc5898f89043200ec7c5c0e100e93e261cc8395162633945ba4f8785ce2dc27c2c2d70a7b2db419a8b6481cf039c1428217073214f21c7cd4b071d3e0e29b8bc189a62df2478c53716f905660ac8bc0907b2834435811512b520e654982ec8f7b1ef4478883d022220e2478c10d021e23c23dec7bd0f0a04543db43c9883a0f22552caa1070e2a922dcc4ff0b710e1e02a84ff0a020e1a7c0c05902510e1e1a68386957713f417e8aba8f071e7c3d481150f053dfe17e82ec9efb13f417e8a9e9ef713f417b8b02802334cc1e6801107152e766358c87042a2d6258bcba9173a2c5a7bbc8291eed3de6278830b095920a67bc819f033620a27bcc8c7033220c27bbc7ad0f4606743c14bd997be2c9410b8bd8829f04140a7407b809e01ea7bac0f100fd09462e282509ee7045468b4555854a155279ac4b708320ddc79a4f71857239a25e8c249048e2f4243ec4f710f9336e25d8cda9edf07b41344f6d833a3c727b5c4b71c4d3da616183188637023c046832f0635179e047808d0bcd343e21a8d0e9ecf00c401782cc9ecb12dc22a4e6b885a39aa5fcc02f04620ec46d1459b811e02446d140ed89720df45fc40b184620c742cd827101da02c27b1c3770d993d8618884f09e130d7c74f4ef9954e3ab61cc8b08826703e409941bd836a06f416741ff836a08540ff4e41915a260c0eb88f49b37016c6cd8384925f3c2477c892e9b9b076441b4d9789ca0b3a6a9c1b51a3309e40fe4387878a0e1a665c19303492d260708dce9227223408a8a6c903b1f4c0ee8820903321fc088884c8fd7111c1d48ccb09c6354a223c3a9088d19ae25a8639886a12a2232c50708c918c66ae8dcc861310d426584a880bf017c17a830886931404190830080bf017c40c87ad0cd61f3c3d683090692207426587eb05fa0a9c32483251b2e18e21a4c05f10320c242138e410c6218ec31e85d71aae1f8419783491e4a087c24984bd0c920bf21a4c309063a1efc3f582fd054a3b82184c91300be20645a4881f09fa14ec3d687cf03b20d242978309103a390431d85d710321eb43e781d91aae1f8418e87bf03d20ab43f582a518bd18e61978f6286132d2440f853b09fa244c1a4852f00be20643d687cf03b210d426584a90c92087c19283090fc20ae468c43499692207c27e8349103a10d4265869b0c910d2602f88191692207c67f87ad0f9e076423e87f91c8218e430c8ead10160d741a44ead9692207c67f847d0ff21064402c3e7100939ae61f847698af075c7204b498f9e017c40c8c5709c1244e02f8819169212ec3df84b3103a1f3c4898b49097612cc29585230a3a0ad415c82b70fc21f5c79283c3039a08ea5a4c5230a3a2d2440e843509961a6c29c4b4980be20644028b4910161a04408469b89e211dc0e5869a9a1f132c2374c5783b21eb25a4c80508062d2234dc29705d20822335c1d90f9d11c60ec84e080bf1eb47568c57085a12dc22a8377101613e462581d106f60dac02f869b09fe11c415187bf1e461f3c6268e6b0fc111c6238881f0b7e12f426a8ead18ae10b425b845506ee202c1aa86550c260d22238cead18ae10b425b8c4b03a2144433585b30a9e343c10d84d503e611c2756cf65103e3d8462b842d09ea152c32a8ead09a93d962038b4910093d867b087ea86930d244084f639aae1f827b0c2a70f593bbe25c8456991b03bc0d54c5788f2207c3d6842d0a2219bc2fa86650b9e13fc27882b518ae201468787eb0f9e323477781d11be6202a777cf37067e1efc1688195021238243c34d0f854e1faa62bc47b16930f9c3fc4b4398ae2d245a14c5798ae085c10a8c6498af315c10c8c7a971f00c40148023003a0c7c61047cb8a5214b4137468187de109c1af844307521a02214c231062e343c189435789f213ec3e541599dde05645c740138496004c00385a50aca167404d81e108520d5c72a4f5f896e1172777c15b171d14f61ef853c877f00f41a183bf1dde3d7606a80749dfb0a5412042a98a0e07dc1544555997e0c9c2aa4ee398d632741098c869dbf13e42a54b8f971e05545c2415982b2301a5e2cbcd16f6055c5e24ed982b605646054ec191ce22bc0ee889e9c5707540eb898a973b085c5ce4deb8396082a69fc90b024134a66748dda9a17073411c4d03838e11ac1054cc9839a34121c6c34507b60e32652c03700e5328600d8ca09947021c0428b82994300bc1c14941806200bc4a0488b82722dc2434c04d03da079c25c84548f33222c3cc819f10d11436286831298fb10b423c8456987f071c148820897f7012c0934b5381de06c23b2c4b10ec92d3e14c820e886f10dc2394a1180b63c1a3b8c463195d08d613c8b5282f708d411480b2818b05ec062476d839608323b4c3db068a0e2a3b2c42f0951177e2ef85ec8e77037c03a472983b23b8a38bc32906711c2e1b884b91d091bce21a81f48d93342c0ae46af863e0c522efc5df06091a6608a8e6c860b0ae41824509827604e459f42df80d60af627782ee80bf017c36442a9857a0c9c16f405f85521bcc057873b0ade1dc4284847b0eca076402f876d084e) (ReplayFast.packedGroup 6 0x21c0428f85025d07ae06f80d300221614589400f96c6037c0698011162601845b98193001e2dbc0798b67027a089c5b582db15222dec0f58b68844f003c5b7822716e604de0088b131a4a2da401d80df16c603cc5b3813d0326034c0308c3f16da38342ad864e801f089c0088b13001e086410b846316d206fc5b5400f81be034c0088b1300c22d8c5b98193050a353c6aa857f069e2dac16d84c9001e04da1a7c22700222c4c1a7803b16d206fc06f80cb04110d3e1138b6316e6064c0088b1300c2037c06982850bee155c0658d410cfe2d9c26e84af16d10a161138b7316c6037c06580c900ee021c044800b16da2de41428b69038228445ba8463069e155c69c84c909ba2daa264c2db03f5118e06f80cb00222c4c10b820916d50d3e00880e716250a161138b6316e600445898219050a2dac16d86ba850b3e8c113cb7308c62dac1a7822716ea01dc0438b6d038e02245bc80df019228445b4800905ae2d8c008828516de03d425785570af604da257c4af01bd089e1a7800900020b5c5b1819301be034c0088b13044e2dbc0798b67073604f471e8072844f0d3c0438b6d16f6089c71f434f96c6064c06f80d30196004458980610bee353c2ab8d4b050a0d3c5b78b7501ce08645b48e3316ee117c144434f96c6064c0088b1300c2037c06985f70aae0324063807715560a145b780f516e20b941a78b69095f3e345bb434f837e0d3a142c0df00220a1458941eb825e17dc69a855700061612097c0df16c6034c0088b13010e00245b6812f03d633c45ba855d1b9d118e06f8b6303e62dcc06980770ca20bcc5b2838f8586054214dc40705f904b612b82ac81cf00f41cd8f8a81bf037c5bb40e5825a2d8a06fc0e5071e2dac13c80111626085c06f80e707320f5c5be846316da023c14a80d116c60a6c34284ae88c70e3c5b58011162603940738b7d08c63eb2257c0611b19118e1c78b6b010e0f5c0088b130732039413c821701be01843308d8c871f03941c7829917810e3e5bd80e51d4e089e2358bc081cb2dbc5bb83d700222c4c1cc80e5044e01843a68b6d05620a345b98d63071e38321e6cc3f1a4a09c21c5c3991f150a4610a81b500763e2c0f085a10abd089e1138b7683ff07fc01d8d2c80c7013c673401196f62ddc1488b7d1b762dbc68180e51f3a2d9c5b1818b00c60f5c1d1801111163ce467c8b7516d20e541c58d4f1a960f34144438b810e1b0c5b6821316d611ac71f40119f3a2d9c5b180e51b762dbc68183a307ae062c1c5846300210e2e6dd8b6f1a062d8c1eb8f9d16ce062c07283a3001a0e2c231c3951e722dd2148cdbb1f1d0a261eb83951ae50a160798b67026b2dc416b82e716c604d45b94211885e116a07bc4b504e501de555802f16ee08445b2810500ee0f7c1ed8b7d16f23eac1db407780ee03dc5b3407796ee3e2403b8b7d05223e745898b63050a018c07282891b1a0a6e0c98fac852301dc5be829116d6008401380f716ce3e7479e8b13042e2dba07bc0e516ee2d8c00d8131095e2c4a03bc0e516ee2d8c00d84d316de03dc5b3813100ee2c4a07bcfa505222dac5bb8b63050a039407b8b7d08c616a45b9828d1f1d03de1488b6b16c60a1407b829b052a2dcc5b6819305b635e2148c29104222d940828fa6852313241458b6f01be2d8c14b8b7303260a445b680871f6d1326017801b0042009c0168aab0412082c7cc8e72851300bc043808916da0a245bc44af9f5201f2144c4a3076d0846108828916fa2d8c0428b77050a0084013828f01ca03447c980f316262d9c09e83d70e2108465b1821116d612bc16d8b73051223c2257cb7707ae2dbc06f8fa085133e3c2578b7704222dac2318b63051216045b644af81ca3e3c5b1821116d62ddc1ef818f050a021403185750c0e15cc3148463005e13242468b2916260edc6b88b78842300b4257821101be15e45b74211828612bc108802d1f6a3e82108cb77005a0f7c5be82991f660842257c0e508be2dec234846b095e2ddc5be83df1f432d8c042818f01ee0a142a144af96ee2df41ef8b63031e02140318285005e0b5c7d08b6f01be30fc2ba8607095e0edc5bc8345072119f633e8b709f430a2c0168fa09f6f0a1407b802d0a863ed616b820c9f670b1c0834fab893e13c27d3caab09e23e662348b7a850b0a1413a802d04120a147cc8b7d050e3eaa7ccc28504ea00b47d34f9588da13c2142cb6b050a0a0c7cc4ed38326156c03180e51c1a2db42ab80090bee0a0c5b58f951c7d04d60c9813d000e04d4327c0e50b0b01cc1cc8b76800f064c0038003007604bc5b485851c76181c22f864f16ed358e5b9866183262d8a300c2170e750f3622f8b7b07461982113c2271ac62daa113c45f07ae0394033846316fa0a3c2688537091a2dcc769860101a22db404681bb044e2d921c5c3cd07153eb629b8b7281cb03840728fac9f630e546d44faf839a090206fc0e301be3eb65b38f9d16253eae7c38b729f530e8c5bd4fa79f2a082a7d2ccdf1f1d3e8e61f808716d93e8616b82089a5f09dc6978b6e9f3f0f541a183ac9f3b198c5bd45a98326018c16d85a91a9e150c6aa800f040516a6004800b0b51160613a828b051a2dac5b981bb05b6080c2c0865a9a5b34b403a4d2f9f363e7209acd2f02693e765bb80f316ce03c458980d302613e6e1eb8b769f33))) (q (ReplayFast.packedGroup 6 0x2dbc3e48b71909a214e20383eb10891f2618e83211cf62dbc42988510f361f2443f840307d621d2429c521063a0c8473d8b6f080e0bd4429851696df216c424888d0f2a10147b8887a90a711e442983eb1055214e190857907d621ca3c5c853108621ac15c88430f1639a4430c40510c12db62ee85d50c5a3c425b5c4cb1ba129fe4bb81f90f9d055676c8b9502aa2e2a1eac3d518f119ae0ce8c788c3f11ec625441388f6104a2efc62b0cf9104e293852b1e463a142168a7e84c31484265853904c219aa1eac5ed0b1e187c6f2841301b60f5219dc5df06752da67b68e8d0a3226e414e81d10b2e087c13480931bc92666309862b1e2106060c08c7892df101c42a4129805e007c0944839828a04544cc47cd9e4625ba376c0cd152634ec41c459183d6202408a87cc8a870f742a1454992a61f141fa895087ab0ef41ea854882bb05742c8858d1a123434376472f864a1cba5b3ce7b10fd2d967688e6496c73c3403246c98bba0664364481996c62064087810d12f52d8e407879b022a1f4a593c3271a292c6617e8c06962728041ac89f68f1313e43c48c9295572f342848bf0952313bc2db4a25822a1362505c4f909f622a24cccf4100c9263e08a878a930f398c5e44857833e066442d4789930e215c0888788930f045408687dc92d3217c0cf88708d7713b47d742e985d214e22c1c5830d7510a618e842887570f6c1d5492187ae3ec247fc4191c5923e606a8ca4869f00dc7ae416582ca0d3a47bc4b11b5923c60418ca291170cc479f43e3872a0f8a3bec31f1db91dde1628f0489eb13d427d898087c303ac1f045eb80ae17aa14bc29509461dda107c297041d103e27a85448793103c1d383c88d871b0c73d898e8e23140c72146bb8d7602ca361c407130e0fac4b446bb89763362342c441090519fe1058e3b0866115a33ec19f084116760a289988a17388428542bb821239ba0efc4ff1dd1042e27b842519da3a72032c11502b9004e10981b500ca092c02080830b4a004c2b2859d0a7e35fc0ef82bb0216345a04ac09519860952330c4f709f228b2328c27304d20c7477e464f87fe14f2314c0591b7d17de07981b08b7701641ff8cfd024d0b4e15c82d28b6f0bb417782971bd516a661b8bf7027a2d12142c4250509168627c877c8b0b072c54a4583896633622c0c1d11971084625882108af307642bc4261864a09822bcc4fb11f115d627d8a0a8ae713ec71a413187ae04c22afc10d022221822aec2b911fd156e1b78f5e8a7b01646da838489e7036c01b8dd91ae113760498247173d0f2e1db83ca89930e2c1eb8eea835f031c0d744af84423c52231c23117f20094707434f8202052a181c5870bb908fe2568eb704e108e60188239047e0a542e54301809a01f2175c4b504620c7413842dd89f63372159cc8f18e608545b0428586be110a13ec3791b2109ee216847b124109de0cc810d1865098610f830284bb0c840c1422791ee1352111c10d1a2d07f6017801f024107e60878111109107ae0f58879021a25d20f5c10f0222211a0e3c09101a1001e0038ba9173209145d1418b89f613ca09bc435085e120209ac43b09e104be25c845a81eb12f43b240e599d63c8206fc2a7164d030e25a8231095902fe019836902f101de0648d1f14220f3a038c31f0a020c02030c4f91ea5004625d8a24801f13bc175400b824a2ee2003c007192a092463240078496091c62e40058a3e316a001c67d0022002c06f80f500062d8c06f80051a5e2db2002c00716e6003c5b5800516c60044589800b16ce04f406f80d300ee071c0308b650b7600d401d8b6904ae079a003c0df001e2dac0028b6300222c4c0058b67027a000c06180bf01a60a1c0038b7d00e2155c7698c40801f2dc45b180111626002c5b3813d01be034c0078b690076000c1418b7304fe2db4002807716f6356c16b85bb16ca01861878150801f000c13c8b6f04fe04b45b6400580060044589800516d609e413f821516de2db40968b68800b002c5b3800301860044589800516e609ec5b78135026d001600180c30009002e00180df01e62dbc13d8b7304ee2db413e8b7d04f23e5c5b540039f36000a002cf8716c6037c06980111626349c5b4821916de03cc5b3813116ed000e0018b6b001e2dc417382f480070044589800516d206d406f80d30196003c00181eb0aae34e40fd82d7001616dc0978b6f04462db40fe8b6303160cd40fc818f16c9002e0028b69036a000c0f585571a7207ec00780df01a60044589806101ca002c2fb41eb800a2da40088b130076000c1134005800607ac2ab80050b5a181c0088b1316ee0e646c5838a800b000c0f58557000a2dc40fd82d71ab62dea002c01116260014113c38b16ed07ae007801116262d8c0f5813d16ce000c06f80d300c201dc5558d39001617dc072818f03f634ac5b281b316da38c4159825d02d609846c4400b810e02140058b6d16ca0b740fd41eb825e2dbc7c1800e83172d8c06f80d300222c4c043808501722db45b282dd0b0504be001800f16c6037c0698011162603cc5b3818b0b060b5c0978087010a14f2097cb6301be03cc5b3818b01a6004458980611631000e0078b6301be034c0088b1300c2085c10a8b6f16f62da40798b67027a062c09785f70aae07ac0018d32825f2d8c06f80f316ce062c0088b13027a) (q (ReplayFast.packedGroup 6 0x21a22c8c04d19ce032c71981bf07ea07b22c7c89f054a23222c3cb3d1f02116a2aec05303d9154609e813f176d15262698b50892b0c74118867887ef13ec08a8b1c87eb11ec59543d5811e12520a7c30d029d08d61cc823487a314042cf436f99661dc4643435797a2000a19dcd5d043907ae31386fc82c707642ae415d8bae0d546cf414182860cea089c321063a14b473d814102c60574089885d057207ac43f888d06ae223c20188751a2e04245ab83e510ed0d5e27d85450c5e224474b842508020d5422141eb82ba39ec19083f1103207aa181c3551dad09865aa836f091107ae0ae83211cf6044c18e885d02c607ac2ea85dc83d739ec190815d02260fd444341139cf605741308163063a044c4f581eb021a207a0f5ca7b0bba17542ca8d1b0332207a089ce7b02ba09840b1831d033a044c18181eb1dca237a181c16304c2044c08a89991cc907ae7a589e6822709840ce8e7b02ba058c0a0831d0a4e044c0f588bd0fc60bf4086835705a217542a88f0106050d5e15a82b70b6e2642181c40313ad07ae0ae82611cf6058c0f588df102e09de153827683d709840a2819d0642057418e814d035a2c62089c261033a39ec0ae8163063a090c533875313c2236c0a2833b06560ca4089415d84c2058c190831d080a0d5c0f583f707a21524181411382ba044c1ea4303833a1f740a283028a9304540ce81ad024a2f2408a819d1cc50f460ce810d07a10fde18e832102c610141ab81eb07d60fdc2a48e69057225ba2a4c40710d90fde203878c83d709841ab8321080a058c0f58879035a04943c9819f0222261a0f5c357063a10140b183f713ba101c4048a2b03d6235a1fbc35704c20c840b18115033a10141e8c1ad024a261a1abc321063a1014130816306ae278c46e888114c63d2c2e785ed1022066463c4357880a0d5c1e843f58c3239921e8c85b13be04540d681250fc206644c3435786ae21ec3c38b6486af05141ab83d1021a202a1e8c6c910150d5e0a283ef1e9626542e6426182c639ec190831d0a5a14ac13089cb141e219450d8145080a28242038f4b022a0fbc2e685d51a1a165430c8de102c20fdc1d3809306aa0f44589426186ae0c741908e7b14262724431826102c50d5e73d835707ea152450643f5863a0c8473d835707ea058c20289c7028a1f9c086819b035a04940a68bbc87eb2184435435782c60c8427d8dff1cce263c732416386420c740b1840506ae25444a9884312aa25143e2819b07e90d5e18e832102c610142c8835711562284454879f1eee0fd21abc2a70d620d5c1538199067e17b42c781990c42101c2c3462192fa29fc68d458787d6161c4b043578f9e10141ab8f6c85530c9c6d782a88b230c84424885302c5104e27b8eec82c70c8473d831d129621344c0814513120fac4b5840300c225ea0a0ce7b02820c740b184130642252c4c0814512b626240ce814d035a2b0c70c41639cf60c840a084130486058c6718a13028a164441e86211419164673d814102c6286c2a4c40307d627fa0b1ce7b02820c742a4878913d6058c4c88e6d0b221f8a0b1c1411cf60c743c487370fc6149c3bb841313d606742a484fb0a4214ac2c882d505a2074415a86db086a152c7308f0d0bda0c940b1833f0a72024c14e86508f13152473d814108262db43c58a7a8e6f152473d814108260c7439b89eb13ce27840ce87890bda0cfc15388bc8f13184c73247378bba17342ea8d0d0b2a1cdc0a28b6d14f51cde37e8a7b1e8e10422a4c413021a39ec0a08817063a1f8c0a2881f09f62da20a0c7370a92104c0a087890f92045408687948f931f242028b6514111f265b285dd0baa165468d819b0f2b10143f347898282104c39b81450a921e243c58f410df91e2e2ee85d50b2a346c0cc805e8f13104c2a48115021a101440584050a92104c0868115080e0fac3fa47378a920c8418e8737080a1e244ef4737880e10141f5878913a1152618e85490d63252420383eb128d161e4b1895f0f8e06741fa45498282104c203854912c625340ce87c707ea378a2a4c4130b0e255420287c5033615222c3c321082605042c383eb130611e42028125035a1f3c53f81991799161e20284f707d625dc1f7835d1c890c0e0a681ad180e1454605414188260c740a089c912a6283c130c8c5080e27d43f481eb833604342ee85871e010506203841306420c743c581ad04c204340cc814113c628d446e85dd00de174c0f585b314ea07643584141833204340a0873703b23b9416a41418606050439bc8b90bba16462e785de8607101c2958a3718fa313c20281d106aa1cdc515414180de07ac0a0830313c9098619084130f1606b440887ab033a09844098479080a04942c88bcc84c30c743ef82b903b2355c48685cd04c220523c5c97d080e0fac4b044138642104c3c98321082620bc73d8887080e21bc4318881108e0c7442c82b9033e01bc0d681eb110607646ab890d0b9a2214130cd5104c107ae203852b18fa1014092830103d62c6a209ce7b06420c74295878b0826216c424888d080e21c43ca883100de1f244448c7d189e10140e8835510f607e439b47c983b2355c2e985b30d630a9c10e4413863a0c8473d87c916e22dbc203885d0d6a1ac4209888f1b9a3a325b7c321063a39ec3c58b7109f6152c2ef83eb0f191f2618e83211cf6) (ReplayFast.packedGroup 6 0x1d066548740928b0e6c6214941851e1342497cec705dd138e2d7821c888713e432f863706ba110c2718ebe90cb1d6c432491d876e340248dc08f0116394a48bc08f011609c2453c47b114d243e1938d58921b3aac670827291db12dc6228f5e9197067c63c48c58336243a461c42d0db5230603485ab0e3d22e61388dcb04e5157e61e855f0fcd22265ab8df30f2f047c08e875a8e871b3439680108df72ccc37d41318f2e37dc3a18a1481bb03740984621810a1882433c4fb1e25212627b854480ef028c03b450d9c72143233fc28b0cfd13261cc84c889bb0a7426e44f3877a13ca071c0e31f2107fe10a81fe816312d405844e989f613a23a6ce390e991fb638f87ed0cb11e5e4338797033e222237dc6fb109122de6568395195d22ae055805907a519861988660914f3a1c6608b2a912f225c15288c29143147c41e4895829200ca341c4ed0d05223e19081490e62061c67a80a10d01221615b8f72910714043e2486f9c7e21ba43dc0ad1b5521e641e853905320bca436c36d10d921ce1bb8f648f9312e43e44871889a13c2437c20b051609aa436c42d06fa2192434c4ff085e295a362c20b152a1b1240dc7990332067440d435189de0d4222bc3011e7211721a8c35108ad2196280879286670ccc0684863822609c2430c10d03322f2242cc26b0aba09ba103c20708e5131618e84c490a70c84423c0ad083a0612422c4f71ca9105608983d082bf057c20a483d89a214e21eac4b307a102be057840507a90f8e6578bb107c632b2418c1d503ae2592417c82f077a0eec5d5482f99560f045d7482b82a2061a40ac60f1cda07443eec1090fb91fee11084bf1e2a358447147df92820e0a3eece091d7a01a238fc3210e3d1f366be826a8e1f092c44a43d59cf62924387896a802f005c1ea45eb802e17aa376c0170dd91f2600b87cc838f005c0e347c5802e28623cfc017142102fe00b80be8f27005c739475b802e1d6a3bec01718991d3600b8c208a1b005c286473d802e3cf2398c0170ef91cbe00b8ec48e5b005c7834707802e2a4a379c0171e891bae00b8aca8dd3005c74846e5802e38ba340c0171c2d198600b8e288c7f005c6ef459d802e3692068c01701a100ce00b803283d7050c0f541cf847a18fa057c6f3015e27e44fb81cf10be1f940cd8d44839f02bc4fc87070a7613f40e7858313e20d7c4a68b91117d02be05786610b3a1cf4340819d1c311a064b18579119d16763fd857312c911c60cc833e815f1c1c27e81cf0a76160c238831f0cc2167433d85450a32186468485c90d020d7c3438ed7015e1fda343c46712c51a064ae891703ba1bac65d8f271339167638384fd039e14ec2c18471063e16744ae85730fe516760e786e50d0e1a042b9859c8d03258434086c28d0f08c43468f25134a1ff466b89668b3b1ffc34087f688e313f40e7853b0b0628fc1f48a2287e71514684860f1cda074408480691c120a741f943c98cf63b5c3128355079107d634781f4888b27c41f489f686730ce410f829d1d250a4e51483e9148909061208efd052614e20e7c6f308e21ba4330872d0b3a073c51b89f512c2246c0ee89af0cbe25b425e8a3b096611120e7c3ef039e1a1c483895712991a1e28c85d71cea23b43438894839f27e448e896519aa26bc15c85db074e12f46a88649064a073c3978da08b3b13f429d8cdb0b3a2584512886e8b3b13f429d8cdb0e6219843a683ef0b391d3627e8cdb0e7b21142bc882a8e6327e44b288730ff6066441c472f843e12cc255472d93aa251c2bc88b68e1f15e446844718e0e11c451644458b8a18dc65d8445043e108c25444719466257c23888cc8e0f198438786610e0e19ec30c896b07de3b9c400471f897602b4138470f9cf228f2383c6611cf11c166fe8e768dd31ba451188cb0af22572374c6e90de728b4466857912bd1ba637483e914691ba653589d5146e1fec7b889648dcb0d7c3bb46c189de14dc25446bd8db20aaa351c68f09e11a7e0ce87f88d1f005c6c2468d89961bca329c11b0ca6238a07ac21f01e919be25a852e8c670b9c61f45ab81e61d322b7c2131531143e25a84a8802f348c00b42f1986a2cfc10a8c3a85bf12fc47140cf9a72155c30040b789720d22057c1111cb901ae31985cf1b2e105a034c321015a12ec1394023816e01ca00bc0170ade01ac3518e430a0a140c346869f05e20b7c010c53708ed005e01080170046049c2d540238806008c374856f0e7a02bc76a80cf00d21c1a067c06b0e5e0bc2034c50f0cde17d4347833f03a20a7403440c987fe24c2034c06b00d21b02011c71f0e621b94011872d0f26033c064806b00d21af41588d1d12b219940e885cf1aae1c3c3cf8ecf0e091e7e30786e48047008c3c980cf019201ac03486bd05622a0a011c0cf0192005c011847b0d7a0ac40f6879300d601a44ac4643884a190a398c4070e611e5626584768f270a6c38f478b80b223023c4c53303e91dde27b8c608d0713bc23988a70d05073e52381cf12391d4e25384ad052a342a07dc0fb1add1cde28a8c5e8dfb132c2df46119bf6184426a46c9886606fc22b46b1877a192a16cc2d9083a14ac1e94679925e3902328c1451371189e1228b968b2316441804621810602245c4459f863a0c4a1efc34100ce0f7c6a64591809a339c0658e33073e06fc2c8846b08da))))) (q (q (q (ReplayFast.packedGroup 6 0x26340ea8497112217b42e78bf905a9125e4c68497151113962018a4a892f2a146098497067227b42e580b3180228743bf898d0a9614645e085ed0bae20544e04497943a0ce44f685cb016623a4153898d03a21f7410f8c01151a152c28c85db0bda175c31e833f05aa0b3c0ca810909ca382442584968fbb0ce44f685cb016630044c68c2d0e3e07445558e011381172e5428c130b961d9419c89ed063e3cbc360853317de1d322e6c1d11989172e4c684fb067227b411b8a1d004a24dc21784ff0efe308452f89af097a172c5f7877c86732fec5ed898d057213ec50e8c2d1d1a146468b81d10bea1f720a0c141021217742e685cf1aa217b419c8da08283107405683211c12061c0ca8140985b297c610c3e91509304e1f48a5e97b724dc5ed898c981713e47524c0189f626325edcbdb1d192fee4c682b91122345c5fcc10d10452a26544857911d12fc60ea8f5097b707544744bd190a204544d84bb391aa25cc0ea892292f313bc083468f89ee25e2321c955054a23d2281c5030c8634721abc3570d1d055e0ab8bb0849731b464f824b17652f3e0f48ad511cf239c760473197de1cc249ac2a31989239e4738e2b1e0623ea473c8e71c5624d25e0c31f065e3ca4792814917de1cc411b822d01651cc625b875b1eaa1cc250bc2b50b3d08fe25c842f047e0842309c1ad1791177e50b883c85a304442ef85cf0c260b4205bc53b016d2cfe086819b1e91285e01284288c630a8c0fb86311e410b4616884e71dcd19863308aca849b0a8c126441789ca105a126c1d5049a3524663474183ca078c01940738e8201ca4d2c9a5167d1a0e14c8deb1f2a11ac17286828d0b019c04483db1a9d17ee13c8213164507ee1e081b5872a159c2fd8d4b06820a241b0845f0d09004e0da8213002609e40fd481b831206140808bfa8f331e6440d819b142d253e23c8eee8fdb016c02a88b8882713dc209894f0cbe0d540e886450fd927765b789dd19892eee1b88210976f12dc60941d783ae22d25d4c4fb16392e8e0e88e8c91a339ec4684b9985460a9c3dc426584ca0ab25cbc8b91b6e09aa5cac5f70311263e00d898e97233ac41d847b19b061ec403f4b8b851a19225a7c20f169e19224b4c969033606644fb4b8989023122430c9ff10ea2004430896a96a71c1c177481d96a600123d1c81d0f851e0638187810dc613ec712479d88f2145a376c79d054a1e8a1bac37506ce1bb437445ab84e216ac1394b7d9d8e2a543244b7b89fe10c42dbc7070b6d1bb659e86ed04152de625c81e506fa37525bbc4b90866078c22d4a9389fe112c5494b7589fa14ec66d4b739bba1ba21e4c3ef07912dc61bb88ec96df391c501495f89f213ec4af437b86d60dec3834a9386fa2a4a4bcc4f909f625e25b6c9cd049a287a5b4c31d1e512d960e882b0867b0a7419e4b5194e204544484841924e045442048f383b2253a1abc00306ae092c5ed435f8f4e0d7c3d447b791e61e740ec87b6828b05144c04b3d858e0bba0fec1fd11fd2cee08e86a29667106c08f878b02f10ebe1d7865893bf07744ef43c385861a2418e83c3065e20f2344c2c3065e1a22479c1dd11e52cae1168b8e88930cbc2244b25883a02a46004b1b845e1c7a158c0ad064212cc20e88c10e3e01a47048185045608bc08082b11cfa3abc1e94b199b7a0542589c93107a519860188c2c860b133426242bb8bba0aec18240a5863a08c417580ab014a1b0404586f30cc21d32274c42509d1277625e821f1c290c8e0898322846b085c11a46c18876277203bc41d00ed0c2e18586c0846b0f5c11a40b18162006c00f8acb09de052c6f84acb8762030a561c4bd09892aae18f8f24840b081443747978f2e05e2432c37d06da2192415c41b0036047c41545879216161a549c36d0f2529fe1ba83670e61223e379841b00660ffc44749a188f626823d8c0f104e508fe18e8231047d1e562178794840b38fc10287cc895f1ecc3ce87b1095e1e82523c0fb074a02ba2c7ca470b1d29ae7ca853894c7166c2664a4d9b0636041374a49902e0ea44034a47854e291a266c4cd01a107360e68240839f0ea40e74a478546245251fcf77189128ee0eb89de839f3a540e78dfa84c309841084a3794da0d7c52e4a33897e392a095c12b0a8928b614e8e82938f271c0574a29875212721c1c43b07061002512c3b1095907c666681f10a71288e51187f0895712a4255843b0761288e3f183270fb1201640287f2871700ec1c5468f86ae2f3a11cc68f047200ca41fc19f033220fa4fcc9f91446067c4464a238fe227e4435434796760e6c1a34a19949a28a41d48a3c942b0ffc50a49e59c461fc2284c9e50f3504f609e850916492856094896c92a329cc4a889e0847308e44ee4a11996e0a4a4fcc19b0332286a4f2c81f033a1fc234fc69f0fc9277e27b8df8928b251459c47ef90361fba4eec3af1b6127561d78da2939312cc713868e938f12044ae412387fe048a4d3c95311d526961cc8c5093330f1413784a51b7904f6555813f027a2eea4cac4350db5263e0178384930f0fac1f388d28a13142459647f38fe60fa43fc480587d620124b7cb450732320a4b6c05907090e5e64d8c99072e2d324b2c257134d1d0601c8037000515262a48b608ba31d042e843d1896e0f424aecb59073232ba4a9c8d50752237a4a8c221124d) (q (ReplayFast.packedGroup 6 0x2e72003c08f0116001c25c8862800f022c04782af000e1b8a011c29b0045010e1ba820c8047008c021839f08b211744d084330a3a2a5476385388087360c0118e7b16aa101c33b83390086339c03184591d86100c02582ad1dc61ed447588db113e22bc25f8111049612841ab40438672032c26880428047008c02684ff19ce031c3ad87c91e55008e1cf8022808716a401bc7711965008e2c8829b167a23dc0178677080e360c1e583b51b0639ec19c85a9105e23540fb89ac802f2fdc03d80c10afa15942c58023013a054c01b8017182100de0a98043186e00dc5eb808d02ce1cf45cd8c77007e036404c401781c6005c63a803717ae03e40a387ee8047320c0398c85068a0f6c5fb807b01d20e44060857d0c120eb421583ab0ed20e4c011803717ae03e4033808901c62b6c64484610ae2314c022853f037201b42068c10813b010c075406d80ce01cc6428089006e2f5c07c8345008a14fc0218c3701c606ac01b8bd7008a15dc2b28043186e01b40a9816702322e6c0e9809c818301cc6428c8317ee01ec074876907260d141ed8023006e2f5c07c8067011201b4071813304da332c16b8c1118fe15c4629804501820eb43058541036e0cd463a40c181c602342ce8073018103a601b8bd700e632141a283db00da038c2ff86030c1233c41d6813304da332c16b8c1118fe02342ce80c1866a123a011cbf7190601cc642803717ae01b45a2803912de008c3b4407b80f62fda011c6030c0e33c42b08023034901ee1dc8073190a010c61b83bd07762e6c640805507c2304403d80e119ca2d1203dc18f1906010c61b8073190a01ec2bf868504ea18fa03dc18f006e2f5c03681a48087030403d804312de3aac5cd407b990601cc642803700f62f5a060cc8300e6321401b8bd7072601ee3b480c117ed010e01b8bd702b6010a039c073186e01ec640803717ae320c5fb83d7072a36a4060ccf3034d01ce03d8c8100da03042ab8b4900e62d12060c07b01de3202039c36100e6010c0a98c8c80e7024c5a280d5168a01ec640803717ae01b46418e8b00e6155c2fe857b1b5203040d28bf6808700dc5eb803f00da048c5a28043190a0ef44b780e8808701ec02141239b3a010e6408c8307da010a03dc07b073a321a03dc12300f62d12091cc8317ee01b436f8cf1012200dc5eb80e3199631fc0e3859d051a20b203dc0e300f503c673d8a1081d323e406a8db2806f038c01b80e902ed00de078839301c6048c640839f03522d14070806d02a605d45cd803711f215642b280991c3e0ee475a8c848247048c3398b448247048c092806d02a605d412340f180da038c11d8c811e9e03c214ac69f0f19091e36a8b9a847708ec091898f15ba242c2258c86847724c4091c403024505de3388b44824705dc202812282ef0ffc640817707e201b40718f4f168a00f45a485590bf20d8c22080ae82ef0e54641412387fe3204084806d07822e6c7558b4507361f1c3a28800813705e4205406d80da30dc0d6809b00da30dc0ba8bd7024617a45a241239b06026e11d8bf70246054c071809b1902018c5a2806d186e04ec5eb8177190e0e745a28b9b190625bc1238629090a0d3422f84f31909091e63b8b9b08a2113c629895904e61c3a091c0e3013632040318b451736321c641839d17ee04ec5eb8123142a0ee4228838a8137026c11dc06d0bee30da075cc3701c606aa04dc5a9168a31dc5cd80eb0782159c305864b0136134c121824718a6322463a81c1052e0a5411d8c85091a3e7a075cd4b01d517a609d8bf68b53321c0718db880db038c0368b4517ee04e43388bd686c3360c5cd406d832a01b42d443419ace3722078cb451692155c077c5fd01d7248464140e9986e211c64140e3990603a45cd80eb068232040788c771046019c1eb83c10fde03bc61b80f118ee020c07185631016321a1a0cd9d01d703a45cd8c83102a032c0638b4501d630dc372884b190e0e2c1a0889119010d0661b83d7102a034c1a08361069e17a41f6c3ed0acd17a606380cb0dca31dc151864a87db352c4904361806e15642b085f90bd20d846a283ec871731dc629838b1ace026a448c39d08a202ba425c3b901d22e6c1de8c8507823ad464040eb908e2d12074cc8301d22d140758c37108f03745fb438b968a25641c58c52905b31dc411c4d3191120561c9896f19060e5479c8c809017026c67c8c528fdf14dc63f4791901606743c847dd89ee176a3cccabd0a5d1dfe27e853b0b0500460e380108ef7061c10f877a82830c9c0a0465996ee3c8c23f8d688b2f07a41568c6485670acc4a08b428b1320b4454810d0f5113963cc87ee892f10ac51943af94c613421b5c3af1c120c84423810106d61c7c7b18e1c86d70ebc7048321108e040404684ff092e1d041b586591d620c447084497875e38241908847020202345f7875b025e0dac019822d02a10ebe2cb8497075e13fc217890a875f0ebc2178bfd0b361d0458d8032875f0dac1d7449789ca0c8420e80ad030e165c2cd84ff085e162424b45cb9cf6287c4e1832713dd165e00883b709cb00c4017801f0e85125e3a088c08673287419c89ed092e22442e584e514e22a140ce898d16a22d8c0a18b691352270219fc19d0bea165c19f8a2d18c5139654283eb09c9172e4748937092e224450e82a10b9611c441145cb926e) (ReplayFast.packedGroup 6 0x36427d89ae847b0e0c25e84bf0721018e057806306be1f94153838308f21ff425f84d50caa38dc06c406386be1f94153838309fa12341cb87fd085612fc26a86550b9e08f4249821f01b2089c05783250972115c03181d11aae0b3c50b87da80c712e4159867f00c50e5e05783830d2212e46278355072e0bd443687f51dae1fda1cbccff07050e462df87fc871707641af43839cf620021bac589021e0444413435f86ea0e0c3d78391080a1ea41af838a87230dd43d684fd01b20e0c29d83910b062dd43d080431d190e467bb83831a8a1eba1c4c42708250e0e1ba838308fe0e443d6438387061ea41c487b311ee0d541c5ced70f550e261c4838b06d61eb41c187a909f21234059865f0c8a12bc683839187d60aba1c5c3830f5213e43d68f771c310e261ba8407055e1e9c1f287ac870710141bace7b0f690dc628e85ab00090d9e0828bec840f10e41034363885a253a1b0c4bb13310d5e1d0890c868b10bc1c1433b89d62a4216fc4bb096e00da15ec10d1e1d0abe3d288cf117e234445282d1080a233214dc31f0632225477f40cf8076033c2fd429993fe0a9448f427b863e0c4a13ac4fb0a8a075462a41f98592216206fc2bd130a0b7c29d80df04f6260c45682df05361b0c0fc897112aa0a9c770827481bf0a6c36181f912aa037c14c898281bf0b7c15e898501be1bdc25c8c4f06aa21b4157807285370b7c4aa82bd130a1bf414d89831eb217b20fcc0df097625540fc89890a7622b41538415067507e6288866703f221244c141f9857a261406f836b097639ec4c48c4f08f20ddc4aa80d90df606b4039812503f22f3215ec2bd12aa22b41538405067701cc27c8edf1222337219ac1d102550b7e73d8988857b1c444c442978a760f0a06fc2970c86037c73d8989080a01cc2218983057a0d5415742bd872623dc108851506020ab41cb42af9dae25f214bc9631cf6101c4c440df92aa037c47a88ad0d860abc4c2842b05be195c31a8465052e24fa157c6c311ea037c45684df130639ec4c48479055a0a8c57b8b6e81bf22b43618e7b131223d425e84bf130a14ec2df853913060c9462b863b01be255214bc6c31cf6262447a87fb052e080207accbb01ea238a14dc4cb0c923d5c456429992e2109c14c887d0776211214cc971097a0a6413a86490c760c9406f88ac853325c44c484270532100c38280728533258c5348e9c852f02cc47a832f0c9212f437d865284f70bd43ce42758882109c7848e9d00e61024057427189f60fca136c4fb0cf5092e7b381348137026c0d6424797321bb211dc80f1dae205a107c33b1aad083615181d506763cda100c20113d6101c106420184022524039820f02221f82107c0730dea2522106c23b040201cc4e988bb041a240c15187e100de08742d785cf12762522106c9cb117608ec10689d3054e1f84037821d0b6617c4238885b06d6083a11dc949048e22ec10681d512060dac11d42479292216c1008073022a22ec4f18e650c3617d43f089cb10ae31e211dc20f13a508062028200841f0f9c4ec420d93d225242bc88ba840339ec4f541f588f224220f7c4bf1271075e17e892e83a739ec40c41c98abe210a0e3ca7d03b2237a0dcc9a9137906ae26681f481df03bc48041a9821a22320d2c1d90f69063e17e844882ef33fc29d8b7d03922d3c17386c9096221e20b3c515002d055e17a8b4f01c9051e27f842f047e2ff40f1823113aa1df2099ca491049048e6158157189103fe5e8894281f3275c746896a80871edc02140ef83ae26fa075c87306ee3cd43cb40e980a204040b6812081cb07dc00b40e389ee335206cc0d90f9e101c1f587c681b339ec3e940d5883a0c84056877b0e3d031e014808f003202440f784b5095901ce4bb88d909f628247a68073141214ec1928539097a2364060c2a71d1d027627d80e480f713ec0ea8b6f01ea3312039ce7b14d901b625f82a70c21019e0ec82a71eb2138a021c7c10fa207543d740379cf6163c0f488e7055a0bf462f402380ce010c00b82d700460e4c5ac8073006e2ec40368c9680cf010c0038067167a014c3ad87c90cea2d4a01bc07300462d640218677000e019c00b82d708820e4c0e08d6b06ea2ec447b8cad069e25941df8557193a32c469c827904022d2c01b40738086008c5418067167a0af43e482ac80cf010c00b82d7004602340478081011602445d88b59192e32c461580d504fe019c5ff8cb3031e03fc2a1406d9aea0d3a033c0cd018e010c33b83ae8087001c1c981bf0086117c45382d700ce02340488cb1195e30ac1c6860319e2196c5ff406789fe010c2168007037e229c0118a570dd20e92021c007170e38cc06681bf06ea2a5469080431e761152021c007170e34847994007880e156c73d800711aa0fa44724007880e39ec00384ff00860fd44d0827b085a19dc14c83670f263aca031cb430b0a019a021c063055a101c73d806d097a018c0118b43008614e410782e70b1e3272021c4071cf6001c28e845d0d920bf4021406d96aa008c0368b4300ce0a64268406d80c60ab2033cca716c208646394063880e156c73d8b5500463c8c0898ec31dde12e41aa8371084610b419c886f00ce024c03188eb11aa254c25f83890921019e25c8f2302263bbc216886f1cf6108c5aa8271043e018c46d84f911d628cc19c406385fa))) (q (ReplayFast.packedGroup 6 0x16607c81ad001e0bec201809100b207f448e8b8880b303e40d682fb076601646238a1900fa3b2c4d340919106100c46180af001e0bec0d680f91422106425d81070c9e0f4c7558944805335b413940278052009c1f2405985f606b473d813301f2311a018c031009f12d421e822f1449003e2018059080a003c0278179013639ec07c82fd1891013e02c804f080a0bf46ce8090801f02fc05884bb009e003c2808e0b1df61014751848b148d02fe027840509023a8c1ff8a468163044c202800f0a020ff429785351efd027e73d80f91891017620c88aa80b3013c202848a809f0f1c20181130a02003c17086db086212e42028b79123616da011c53b0a5d003e202840301e2016400782c7058a0b0c011804f1b2204840e2885280b3101402c82c5058e0174045803310ca0d9475582fd091602464ae80ae80bb0b1402c82c30046044c201840507fe017403c8b5711fe393438340798806048a02ec8b9097603c202cc2c50586008c02783730245003e16282c30046044c007805900b601543f6851d048217dc1344059801e016408f81ac80b31014201809a809f044c25d80ab04fa015c45c400f9e3e003c25c82c50586008c35d804f0c7e1b947b7400f801e0d240d6404f8226013a007c113001e013c383400f8a3a0b0c0118113035a01640ba800e80b3147c0d6851d0586008c08988ff1e860f84007c1b10bee032c007404f9b8606ba011c0b105860b14163804f00b201743968403080a02440e8809f032a01e417e83910045027e05884ef096a024402c82c7038a013c09081130836061412f84a90a620d22048c05901620b1c027805d0122048425a841b038a13bc05f84a90456044c063809f04e5031e08982590bee061205fc091096a044c2518d3d10c61b6404fc0a101a1017602783ff00b202c416282c7096a13bc256808f06a600ca02cc04f096a0164028805d08320f4a02ec4050162013c73d82b50212345c4cf404f816202fc27780ed009e016c0268403015e17446c980fa809f12d405884ef017e007c13e8a2504560064027809f01a1013e05f84b5022609cc02783fb08063dd402e404f817e02c41618205035a02fc200804f04fa02c416182051cf61014201831b09de03b400f84b501f20ec406342058226029c41541c5858e0e3a05fc0b1058a0b1c08984b5017e245c019840311fe048e20280f0818f2dac24089a4817f02c427780c7080602fa063c59b018d02fe05884ef096a02fc200851f080a048c0e2845483db17445dc8062838b12243ca84cb05d1048e16281ec817f02c416282c710ca07b2058c6890162101420183190db610bc4ca80bf0832106c1fd81ad029a0714029804d05fa121c0918be5195a2d64624813f0262018c1ad878e817f02c420183190db610f425a840100b60d1405f814d1f66272205fc401022602b43118e09017e17dc1b083ce816310144ca84b50226140448b80b103ae1a8a058c40508060c6436d8995096a044c13e820502f2026c05887b11cf60c6c07c8346840b12d42028403085e015402782eb10c60814089882a86331b6c4ca8319080610141f8c43b085e10f425a811307ca015c0258051023e218c102c1ad090e08121f2c0331b86048219dc0df01b21bec0cd8842863728f4031896b13ae291459f88748633265420281d685db12d40898501063237c4118810101d217ac431420585fa38fc5ce8a3e83af0b1c01681d71efd03e64fc8508819b13fc1bd88708047174407c400f8d7609ba003c407000e0c6c00783250b3639ec39a87030e3a1e0408984b90479003e003859b019a003c68388a11ed5003e20380071cf61dd41f48748800f101c17e83e5000e0b0c1764007800e008c10889a1080e0bf41f2800f09fe081452b845b0a3a12dc29c883d080639ec25e815105da032c5fa83f3056a06c474c88191a2d081600380231342101c17e833a801f044c09784b9040a003a1f2c007004608442038325065e0f9425c8b771dee0fc21f2c2fd1cf60f921f8c113172d0f96156858f15d6163c1f28cdd1d910e4628886650cda173c31684210722037a011c4030046101c5fa842f03a20fd41f880d901be152c2f686650a22256c33488fa87e32fd41f880b309c2206458e43f189c20fc474685750fc50fd621681e505fa2dea1f9c8fb16de22ba1f8c97b1d1a2782011c4ff080e13c415a81d108062fd473d854b0a3217b42eb82cf01b2256c45788cb01bd001e2038023073a001a1f6cb2b01650f962c7865f19ba17145b689148047114417e802287b7109451d41fb83f637221ebc1bf0ab90f4661f8be904d50f2e5e58e1c87872cd41cc8c2e877f20cc3bb8834877b0a3c5c543af855e0a8c52843ad827a0d7a1d5c1f713550e861d087850f7206743df43a1907e231441d439f8f221f9a1cbc11118150e466ab820087170a84037819f043a15346b24383884a277a159c201053a0fac2038062853b1f8c78c840f0fc50a561c580d880c7018c1c1415783aa3a32031c29500c61ffc05786fd0ffa0b5c0ab835e852b1f9414a87bb054a036403187ff015e01ec1af42958faa036403187ff0a761a243ed829d0fe602bc1b583d1052a1e343fb88390fe90a76190878d06be1f9415380d909f63db43fc423d89f60b747468519053a07442f18c9104d5018e031823d015d018e03187bb0fca) (q (ReplayFast.packedGroup 6 0x61c20e8b90800302e427e800305863ac4202802f0166028c11b80810066012402a8053042202a40068001010a2cc46068c270ba2101c26488310da502e6016800302923eca016c02f000602cc16184fd010200b408f8b3a805b00bc00180b3014608dc05c864102f6002427e8089010600b4310830f02ca2ed45c980bd866e0ab45d3402d82120214044816d11de0aac6c18c23166a303c4858219085e00b205cc02f000602cc05184a51de102a628a840701f6031a051caab000500c60888072805b020c04386b70d72094c3654009805e1b4404386e70d7e13ec0ea8934800700c43248003005e00b400488f10a7613f40408085010e101412780c5180a02a40518c8b1ece0eda051c4cd0496028c1d840a9810e02144788eb71836192427e8d83165e02a424f86bd14ae30644778247027e2efa054c087010a02d405e80b901760edc60e839b1b6a15442b54031800600bc016800911e213f404080310766322c1db80a306663d9a018c02d005e000c29b800911e214ec27e8081049e12a4255843d083a34c4054823902fa25e2004c53b09fa0022001c02d0a7600bc27e8003001307c42518cc90c91000e01680e90a7600bc27e8153016a002400080b9010a020c0438aaf02a2384458c8b9109e22dfc080841d1a62127c00181690c922e3419281a7027215f42bf85770b3204640d18e2313721b3a016c53b005e13f401680310112021461480850112145461840e98a7613f4018c17102e603a2016c53b09fa02240418087174207c40168649199e12843a9402d810602240438ba10c4234140168150805f00c407684fd010a020c0438b75020a0ecc1d8802f1d62092c0a88b83170a135c1718648820b13f40448083010e2e8431081511c2200b427884050a76048c120842f0ece1cac37c874f05a21a72018c77f01da13f401883b3172208c4082830d11e104161758025098a3aa4330403181da020c01880030112021c5d08621061e08c4310832109fa02140448083010e14ec32484bd049e14bc0b58b93020a1a5c34987eb0d410416044808302722e02018c03101da18840b7832109fa093c011403181da0ecc1758031004a376a076c1050a7603b4056832109fa02140448087021e048c20d83490cde098c1d98c1e824702140438123026a1c544dc86f0826b02140448e071bc1048e04280870e2626e4377410f820a14ec0428089021e1c643ac86f90932093c2f083490c4a37843a7410f820a03b405080ad0642090c0428089016e12e432c810f0dfa1b14091825f04222d5423f83571c0a2cd41e18c150522303a091c659021e10bc04084cd0a1d043e29d80850112021c1d98241183d041607680a1014e02b404080850112021c08383b3183e2b1412f810506c6136c24b874707d21dba082c08101da029c0508107010a022404381050eb212743bc41058102029c05081070a7602b40428089010e0ecc60f826306920412083cdf1059606aa082c4f7010a022404385db0e4634343a88de10eb903b629d8173064213f4074c24f0a5d031e04180870e421b4c15787390542094430640c3821e036205fcedb1bc102c66f0861d02c102ae0888de8813f11ac54a409b85aa3a343f1811113c1017e06c85dd056501760dc80de80b321dc502819d14b9013e201800f0226140402c84b500ba092c02f841b0136013c5ca8205015a09641a28a24809f013c089805f0836016425a8def0a02003c02e824b023e047407483e50bd608bc431404f8226017c20d80591bde1404007805d04962ccc04f811d07ca17ac58d804e813f106c7a1409b8226017c20d80591bde1404007805d0496026c04f8b33006200cc08e8f42813f016425a805f0a02003c02e824b022602ac04f81788157047c08e80e900520f9204fc09b0226017c20d80591bde1404007805d0496100c10283450fbe1b6c08282cd0e8208bc69e409b80be1404034836b0ed6365202fc00f00b21014201805f096a0c242658d0f1cd6122a02fc05d0226016402f800f0a02092c20284b508060bec0d6809b1a7e01f40f683fb0a5e14c425383b106ee271a04dc13705f606b404f40919cf603e202fc05d080a0164201800f0a02007400d82cd09e2265403c83f104f9017602c82310226017420c83d5014a1b0477a85350e99017602c8231096a044c02e834900be37c418b84ef0f11017e02c805d0062100c202868d004a120400782fb0226106c6f7824300be13bc1b38acb01860c141a680a107c5017e02e814900b2044c20d8def096a0d2428081350d460bb40538ef506e1017602c84050806003c28082fb00ba017c2788463026e052c0578ca1116d017e02c814f085101760898059046212d46f8830b062d016620280279cf6009c2018a11097602b473e86cd06d20eda013c4031422003c17d802700b2100c0a681fd011a06b407c85010de613c402e802d020221845e48b57087e0fac06f81a900bd017628084f111061d6c5c440598806284420c84bb06f202ac1e94027804e01642018a110976017202cc027080609f45084027801e0bec20181130a02009c02c84ef1a7e024437981fd1421024600782fb01f206b4603840317920244755809b017e043451180b10fe102fe0a2894a81632b1c68a409b85f62ee43cd4091958e0564428886b164e2172013c1ad0056022c01381590d69) (ReplayFast.packedGroup 6 0x3ec4a680bf110a217a07dc95f016a02bc29d845f054e01b4154812301f60c9408c813310aa30e41004133863a222c2ef4123815e0a9c154806d128e1b0c2a2823f0b62160208cca3108522742087c9a3109e264c4af810d9a2619aa085ca03055d04163278e088203119c06f40b59cf625ac149810510ea27fc27d873f0202275c28c85f50b9202bc1b5891f0532388c08d8325032a042c08480b51751042e18f841d0312060c04981490e36095410f81d1171e1cc2080c10510ea02bc1b58101123d041e24480ea820b29144ff84fb0a9617b433588d08203055c46840fd8e6e165a07dc5071ab2176468840f9811602840538107029206aa076c0df1b420802074c987055d017e5cf805f0c4e2e92063c94303ee22ba062cf210bde359205ec0bd017f101c4f983eb00e502f673d8a0c81770c0479c845a817312dc78b40b583aa2342058c3251ce226ba055c0b912f602ac4bd8bf50a32175c058865f0b8a2aac10f80b4816302c44bd40b9941a01cc43f8bf500cd02d65f888da8163278466388da815726c404e88da815313fc2c3400180020f7a051c0011a6d026e000856c812b2ee40114089970e0f42042c0850336066450740858fd20674408402f880a1104042802f12e90216042801506ba0e5c043c3eb1021021600a807187d6037a024c81305a2299200ace7b010228f40248085002a100c46f857914fa01c40e88a671d1a279c01283f7110d01c646f8071010e2eec2bc8a7c810f299c08a8887056226d2038c8df0af2136453e823f13cd00560408a3d00920214540801514fa021c50988df054e2c5448c8c59097e18ec2fa85b50bae31e46ac818d00e1021e0408085147a071c00ac0011502284c3af824309ea110404383390a32176c24b85d7043e022431e89e71d2a0c7479289b7056e183c03689a919a201140db81e101fa0d2c00a408989ea14642eb808906d626d2044c8871e96100c533408789721d8c23d870b0c3e3a1479188df14ce074415383f71d1a0b7444389e7064a29fa024c085010213d40438e7b147a284c044809b012a24b415284f50eca087c051847b0eca0ce471f818f0091028e2e68b54813724b450984bd013613d42a5409b8caa238a04ac92d14f602cc03388868113020401b40878102021473d892d13ce33ec7464085810239ec4c04083833a0602040c40713ea25842028a2b0fee0b4451a40718436355c0de8283065a169c1014067833a170a02fcb9f09ba092462f40538d8607645454049936e237c318892c8067067c039402f91ae29940ec802f09c2299a017c40714ca28ac503806700de2022011c7f1004600bc410402381b213ec01180330a8a3424024805f01b2008c019836b0f3601245d481d109f6146425c831d067e207a024c36b02122d5c40c4033804612e4019882501b213ec3528807026615142ed85191a1218f42fa8e9506720d7c6ac83e7064a200430f8f5b1d0a07440f1809b175229fc40c40238066209406c87c300460acc12687b480471f0c15280d909f6008c28c89e5175233142fa85c90bae0c9410f811b04aa0b3c0ad80708047008c06c403381b213ec019880700a60a742a285191a121724024808101062d540e882cf056a118c3e182a513ca32ec04a8325043e09ec3cd40838672201c06c84fb0a8a18bc410810b050a020c400408180920ce4019880701b213ec2a2862f0102208424082850107100c40740818f6a036427d854b0caa14642fa8053053a0a9c6ac807b09aa0c9456187c2809300cc403802f1042020423d8048810300cc029829d01b213ec403802f1042151468486a516aa23dc0e882cf0c1e0f9c15a87d91002118c1038b7280e31e6c15a827a80a703640298821034a3a32029c81700e2203c02981d106060842038c03301b22e8c4038bbb00930f9c031403380921e6c01982b3102e036440f80f91072203c20183eb00c501260248b6500660acc029ce8d01b1012601982b301b201243d18e8c809300cc15980d900923a340e8821106aa08ea024c42f01b22e8c6f9403381b21a940178821028e1f0c1af858f00f500be06c85790f6900b608480d4804707543da400d85462772001c23f03a20b541678109056a2d5c23140019cf6000c2028001010a0224041800d0de21b9c35480df0dde0fbc0ce815e801b00040428089004606b4092800d0e9601cc39286951bce0674086858d177a3434724400d805a1d5c0068726805b021404480830161008e00086ad0d5602ac345400989ee1462001c0010d661ccc3b080031bce1dca001c733010a022404180870b2616342e28d0d0e36378400486e080030004380876109f6000c3708cd3010a02246f08009809e1d52001c0010e0200042e387328003000c004853b00021d5c378824f00e21d2c006c2d10d2d0006001853b00020214044824f00e2008c27d800d1a861c22011c085011202fc377400d800614ec017824f00e2003436b809d0d8d003627d80850112350a000c02f000602cc0518001061e00342518648801b028c0018001061e093c004802f063e13f40448083001a2ebc5da8023172605ac28940238112020c05e400d80060004127831f09fa05cc0114001805a028c00182c305ae02d405d808501121abc0008bc30c4230a41738d6b1b0630545f58c0f0aa62cd2000c02d00060b0c18f84fd0002)))) (q (q (ReplayFast.packedGroup 6 0x265c4d98083136d000e73d8075010a01ec509898114f60674153866b018a30e42f6892d14ce173c01c800314f901d627a807b00d639ec4db898100ea0adc4968f73004e299a042ce7b11bd01ee01e888080eb284c0338a7a80d700041978e7b058600ec01e8a7b1102192425e807500d624a203ac0850ca501ae5b4859f1d9a0a5c2368f60807b0fac00a403b802a0fac507403983b201aa010c42f0f2e10c4219837d0535000600085230a4e008427f81e9009a374c0e08a4c804302bc73d80010042149c29183a31b0609cc05f403580e61e1c06f40018002008427f84fd007a117c01d809300f62a745738ad901c2168c69c8557006a0e4c2458af8806b008427f85011b8e01d4567803500722f2c0938ab880f7024c01d803d000201ec06780e101ce13f429180210a4e13fc0f48859036600745e5845f01ba155c69c8d190169039e27f84fd0726122c75640dd8a0201d401c81271575033e01d85230042149c27f807b03d221640d9826f09fa024c01e845f00022a6468c8aa70b5a122c303839301b9024e01d803d0002008427f852709fa148c06781e904de024c0738a99153e2a6c553848b0726117c27e82f905ae2d1c2d6860701b9039e27e8217016b0bf400b40938076008427f8001007a13f45738ad915da2be42458093073a2bc2049c45f004213f457982890c0a191c17c82d7168d00ee01084ff09fa00ec0f481c11ad6090c6e9803500b6024c5588af11b920f0457c81b515e5024e049803b0382374c02d803509fe07a41218d6b000213f405a8217155a2b7c5728dc9078206d457040b5807635ac0e08dd300b600d427f81e9048613f40734093807635ac0e08dd300b600d427f81e9048600f400084fd012602d4073ca8f154237241e08aa7036a2a8a05ac45f016a2b7c11a8b04816b117c07385570ab217f42b282891b922aca049c021153a2ac4578834101cd00ee010807b159e000454e803b019e00f422f86dd15e501ee27e8001019e00f422f802109fe149c291807b01262a646a98aa70b5a122c05a8607072609cc06ecaa3071a0a245524093807a13f400080cf00f6117c01084ff0a4e148c070809315ca122c05a839304e62b846e385570bfa35c41448ae3070e2b7a049c03d0002033c03d803b08be354c69c85570126180203dc45f000201ea067c0cf01ba2a5c10b8acc81bb08642b740cf80422a74567821515b102d601e845f09fe13f424583930002008405a8a9d159e2b6407081ff1b8e239c28285570a1634e475c40b588be042c03dca97159a08d4569403d8002008427f84fd09062a9c57c8ae5042e134c588807b072600f45a58b0d016a2b5406782d71ef502d627f81e91ad6090c55a834f1ace1ac201ec4fd09fe120c0108af9042e038429285270a3614042918ae9007a3dec16b8d7700720f2c3cc403d804213fc29384fd0a4609ac01b4001804213fc29384fd0a4607cc00084831c7e2a9c57c803d016a2b54135821911ce227444d84d30a0502d601084ff0a4e148c0df80b4807b13fc12181e900422be456a824515d10006000803c812713fc27e839309163be201ec4fd09fe00da000c001007a2a9c23584d3155100f6000803d161211ac2698b0a807b000422f80210a4e148c01e846b1df2018c1d2811904e62b541c3803b01ba024c586403d8486000422f84ff09d613f4237848b0726048c0998b07007a0a242ff86070aca15846e480dd156e0f5c56b413389a60002091c0210a4e148c08c8273070e134c56b8b0f00760374049cd471ae1000622f80210a4e148c57c8a9d08d603845798afb073204cc0498ab1026a09ac576863315de2afc14381930002151c0918af0826b008457c8af302662b3c085c4ff09fa042a049c02115f204cc56784ff0a4e13f4291809304e6042a099c02109fe13f408c85b907ae07a457880351562090c0fd4123870e2bd208cc05b0b71037610c873a816b21640f4402181ba13fc27e8021024639ec4a188b50af226fa010c0dd0232148c29380b509d60a346bd83cd0041048e06e81190a46149c27e82f7016a146c57e84cf1af60f3400b82db1581046627e82f709fe07a4568810b9cf6239a06ec4ed09fa0374146828b1e15037666f8b2909fa0bf47be8ac91602037456040af89fa13fc24580ae816b13fc27e8483016902fe27f84fd179d02d627e80af85fa2c0a03dcef900c7018c20280b480c702bc03d80bf12ce28bc51c80631cce186413640bf816a02fc216847909fa14ec67f810b08e60b9c535410b88f233fc1728e86817f01ec05a80bf12ce27ec520806305a2101451740bf816a07d4057407b815e0abc085894d09f602fc1d7890700f604645b740bf821627dc05f810b016a117c14b89c500c6253415c83e913e22dd4111885e823312fc4fe410b816a0abc08581190bda048c5ba806312d231e2091c0b5055e0a9c156810f016a2bac28a8af6823302d42a5840512bd042e05a82af054e042c087ce4f19b9042e27d868681f70fa406f40bf816a101405a895f017e03ec4c988fd1c46152c19286550c9212f408540fb817e02d422f82af169e0ebc15681f702ce31ea05fc0af055e02fc1b5801501f60094087811913e2073c4fe411980da290c1f48a2681f702bc05f836b055e03ec087c99d07d2268a07dc445054e0aa410083e9139d02fe05a82af021e) (q (ReplayFast.packedGroup 6 0x179c0448027004a04dc18f80cf0a720344001851d014209cc0e88ef30e460ea40e140cf804a04dc0448427012a087c25e84f71c95025601281370112109c18f83170626050c00180951d26033c28e81f8819f14e425e844702f5025618f83170006050c01281370112109c01380950a3a12ec29c84bd088e070c48c8170812b2e3c6af831f062613bc01280f905ee1f345948cdf019e025207cc28f05ee11dc0fd848306dd02260128243063e054c02984b50d1a04cc344823101f20224241849505ee005c64b8bb104fe06ec2b48d8116b105a60b481fe83e715e40cf417b809e01840e24025804a000a0b4c1bd054e05c2012c31f1b8605a41aa802709f60094029836b02f607cc76b81c483e7386c0ecc3e900e505ee25c802506920df41b6853507da1cba0b4c02506d60ecc0b4808b014e028418f80d102f60cc4286416982d200941b583b305fa20ba0b4c4b906d600940298169097e07ec74280f082d30dac0b8836b004e03040de415f80de2d020adcbdf09a62f9a020c16b0a9617b406f81b1033a0102031c39500c5051e1cc806282570e6c031406f80de018a08cc08f023102e620c80b881f713dc095404198f205a2013c003004e069c1f7804103a61682020c027034e0294020800300a60dac09b80ad083a12ec1f783d306aa39fa013c02700830104052c0fb037d01060ec868d03f6051c05281371bae0cd2006c15f008200346eb815b17e9003606f801503f601040f98137085e2edc0e8800d02d107ce1ed816882bf090c0af8d07006d057e00a80de82b710bc0ad4041842a014c26184c1048607cc0d580df0772073c0d882a5041e2fd428c8cc5093617d40208e2300ce046c19581a102bd085606f81b1041e2fd44d7420f8806005202ec05d03fa037a103c1d5033d07ae0f581bc840b26a40e14059837e06e40da81bd00b204e20f5c1b9036a07ac5b442038156066a0ffccdd037907e618e81f883fb39ec48941379cf604da03ace7b00e9031e73d80c6815739ec05541ef9cf607ba04ace7b012903fe73d80fe804739ec01140599cf6016202ece7b00b903be73d80ee83f739ec19c41f79cf62eca0face7b1d4107ce73d8c0883e339ec42041ed9cf628da0f1ce7b12a1078673d858e83b339ec38141cf9cf61bfa0e6ce7b0e19072e73d89cc838f39ec50d41c59cf6294a0e1ce7b1359070673d8922837f39ec4b941bd9cf628120dcce7b14b906de73d8836836b39ec43b41b39cf622320d8ce7b12b506ae73d894a835339ec4a141a79cf625ea0d2ce7b1335068e73d89b0833f39ec472419b9cf6249a0ccce7b1265064e73d8914831f39ec4de41879cf6276a0c2ce7b1209060673d899082fb39ec4f041759cf624020b9ce7b117905c673d88d482df39ec47d416d9cf6227a0b5ce7b109905a673d88ae82cf39ec46441659cf622d209ace7b10a101962a285db1a12354401640539cf6287c73d86c302ce05ac19782c3026a3aec0a1805311262a1c0ce816514e601942ca85f302d104d673d8135150d05ae73d86c300a6224c27d89c302ca29cc675869882d319ac47541659cf6059454341359cf604d449c41679cf62a1c73d89ef0d86014c449819d02ca29cc41c800282cb39ec0b381359cf6014c44986c309f6019a029ce7b143e1b0c0b489ef057204d472c85cb02ca014a0b4ce7b000602cc361816902ca270c15b804f14e639a401141699cf604dc73d86c30af223aa0b2c1651cf605a41b58a6107d22a1a0b4ce7b13de1b0c49c815711d5059e013893882cb39ec36180b3001e29cc2b98022826b39ec4f784fb1c46345409a8519127206546a885d7064208f429482ba82c30b0c03d415f80da02620adc403091221ca083c403020d049e38f822d0d9a0da4093414f883a0524589414d853e1c5a0a2cc17184a085c59b413f86b2018a029c05311d504de09b80368273219c78d41378006262c6eb85450c2a013c4dd8a6e826b13ec2ed413381f20baa014c0ad022612ec0148273164a2f2c3a1412786f2223a091c3750f05046606886811cad00b66ab85dd03a200b2000c0011e55043600086a28217000434140fd800219ba07ac0010399039e0008f7881c300043c940dd80021a6a067c0011a5103160008cda817f00043b640b78002369a05ac00114ad02be0008dc481370004485409380021baa043c00119b1021600081ca810700046744081800214ba03dc00109e101d65d489a901dd01c61728b5a80d7166c72640498002396c0f3848903861f1201dc0011dea361a017c5d100c5000e001803a802b0fac031400380d60054038806b005e000a00ac40700c5000e024801500d6020400183eb1251000e035808100060dac05b807507d2200c1688a4e80eb01cc52a881106b20e5a024ca75002a24ac0278048802b01d400a83eb11b901d615280150486000c0ea807500f6021c00a407b83aa0a94121838b00de087410785af0b6a08042e0865d01ea02ca03ac2ad00d607a407e406b9cf601aa036c565013501ae00a83eb14f500f61f3806280730d740314003807a283c00182011102037c408827711b9000e0018039007a2374035802f14e901ae50780df00d6183c79081d1125208fc1b18a7900da29da035ca0f054e174c2e7854f0bda296c6ac403980f601ac49e8997136622c427d810c800701ec03580850006) (ReplayFast.packedGroup 6 0x3a3a012c4d9021207440ee811b026e06540c18189028626e40c5821f00a6011c6d1402197ea0194008c027032500260108008800b00440038057000a009405e81a3064e05040cd82a50aaa366410f81e3026e1d9425e8226804b0014003805709f6176c28c8d510bae0094022802d032501160128057004e0012012c00509f6015c32f85c50bb635442a585ed00060094022806702ea08840258cba808b001c1b5805d026d00961f7800509f614642eb865f0b8a176c6a88007077200ec0a98025039a011410f89b91b42050c0c8832900a201d40ba82a503b6126c4d780db01320f64036407589f614642eb85db1aa200b4003405185a632ec084887b02e901160038e8d03a21c7c0284025800e014c25984fb0a32175c2ed8d510a9617b41938ef3121e32fc736814d1c46011410f822506120092033c90f163e05b202ec0050af2001c0a0816480af00140e5818100ae061404e817280af09c4003400580ae06ac02b80090042001202bc1b103520c9c5fa85db1b1e35440a18cbf043e015c00388531d26065419e4057836206a45fa83271c4605ba027c1d502e5011e1e28210801b008c2b9802300e602ac0cd800d03a62d9c055819b02261364786817d057a050c79489a903450036003836b026e001c008817d09b23a343ee810903a200346a880d50335001e007800517ea029402381bd01e214642fa81710af2243c09b80070385011e1f480df000a3a340e38047009e014c0f981d1037204dc25c819f007a030430f8076809f000c0238005038e037c27d85db1aa213640848e8d03a2013c0fd819f000a0ae439480c1026e12f4217812f1d6a1932027c00501be0ae417f84b5099618e410f822b01da0c1c32883250286044c0d985390076097431f8370808f037c0cc82071d1a0012013c15702cd0016002804f00cd00160238067001e000c01384fb000a014c02e83a900ae07ac03a405d800a009c03c805d00e901e618e8f3116d10176002805c80ef12fc0fd407580ae0812023c075001e12d400480270d1a07ec27d86890cbe146431b85d7008e04dc744817100bb0fa402e40758006003c0be81ab09f6151430a8e67004501a62bc817280cf061c1f482008023004400280b280c32d045f9813b17a5016600a8678809f013c00880b2809f013c0308067001e02ac01b800700b200540fe4059806e302c1aa813f00b223b40e88ba880cf064c0cc800f0336013c168802280c3013c030800f09f6019c0f88ceb1cd9019e15b800f01563dcc04e81b680c3013c00781a5031e04d40ce817501fe04e202bc1c5022a06d2027c00f02d605bc5fa81b100ce037a024c0150331003e202800f009e00da006c1dd0019003e2028403001e2d5c078400f880a100c007807906ee012417c8caf00c632b2024c061009233dc202840305c21222024c079080a018402b8403009e04740244061880610145b8807880a305d4025c1d502c9003e2028061001e008c03a804b00a2047c0d6809100d202e417e81f500de2ce203ac07500c1003e030800f00eb2d5c03a400f80c2003c08182e103ae003e0348061001e048403a8f351112012602480ea80eb03c4034c00700c3101400780368023004403a4047885e01ec492823e8077000c20d8bf50bb6343401d81d91b820eec76b403b8a52002420e852d0a3e06fc0c381bd007608f41928539097a03040b8403b883a06fc2948009030e07dc746402589d207ea010c005096602ca008c4b10013000c03a800917ea01a401085190bae0044012800501660e9c27784ad197a023c07382c9056a07ec17b8351002e12240638a7f1e590086002831f016601a41d38009007600945fa80110cbe176c2a78093062a008425e8533010e02240238077135e011a010c1fb0c9a04dc030809501f603bc274802102dd02560c983830361024e0048bf50cf61894002803b02861042044c199135e071a03bca0302cd01d6002803680d300245fa800500763352030c1990706037a01dc3ef040500960028037000a02cc18484cb002239aa004c011000a02cc004830916d6132c7358025000a02cc21a831f1b86106c03a81090db605e416583110f160d340494009800a106c00881fb004a00ec0ba82b70a0e018409b87770012057474040618332041c023c3e9038100ee0128011007604dc023810700c20fa40e14061804a004401d8137008e00140598ef303a22eec00a404783f6063c318819e807711040ee841b000a100c17d803b090231aa012c20f01bd00860fd8507054a073c09b8dd71d021ddc07d80e31e3a26bc16082bf0686011c1ee81a1032e131c0514011800a0c7c7b4801101663ca40a482c3021a047c18f8f690586001436d8423004205e409b83551089004618f80051e52000c0a180b300c205840cd81a7085e255c09b40058112001418f8f290286000c555821f0022013c03b4005800a00460448025071204da002c04f000a0c940128089026e13dc0b484f70a8a18bc1f481ed1d3d00160448095043e08a4034825b04ae0964002804f0022050c001807780c228a40e24011863e0254034825b0452096412b8005004a04dc0448427004e13dc0018df5075223cc0b840058bce049c062801110a6053c002401181e60042034c095045a08a42f38089091a028425d80ad00d2034403b8dbd1cf9028604a8229043e))) (q (ReplayFast.packedGroup 6 0x36741aa85bd000606b400b83ac8007001c03d82e300ce12f42de800f000a008c000837f131e000c00a8d9b0a7a1a3c6ce8065018a10747a180270a562d0c1e480948017001c0078023000a00046cd853d1b3a0d542de81ad002e00dc1df4005800e008c2de800b1b0628847518f7500fa0c0400e801b003e003400284ef00220bcc197853708ea054421f817f00250016003802300160c04006807d003601fc0658f751d4628846c185bd00ca00140b0807b02a201c40bf883d00270c8c07b8020800b001c171807a800300342268161000e003422680b50192114c002801300460c042de8065000203d4089891b03be09bc0668e13027a2012002c00d0106001c03c80230b7a0204217816111ee21a4064800d00b6019403580130602003c16b81e70f3e033412180411b4635ac0028151083e034c0a98019162e2f640a2803f012e159c2bf865b001300245964019804603a2009c007001a008c00785bd055a3944096826503ca004400c801311ee10bc25680cd1c05006621b842d01c1004e00382ad001a0794728802301260c040078065107a0b8c00580cd015d003600385bd16aa003415680931af6044c03a84b91e46021c45c400d800e16f45aa8065001a044c03a84b91e4609ac0438240801b001c2de800f00460064008800d05e60d7c00982b501be009468b4019800e16f4011800f064a0b9c015800d96860034510801908ad00ae0078a0b0026231c1198cdc802f06b40928017101a04f414a8cee802f005c5e64029800e019419782e716860ab42fb804f05e204f419d80990261009e2fb80931af605fa00ccd830a5214ac40d400d835a049400683a10f7a2f3200bc33b17aa04c2009ca0b06be005c0098ded0179005e505835f1bda228a009c57306bd004600382e70216019a006c011001a04941528243055a06b45e38f7704ea0cea008c00d0022036413a835e802302f40068125002600440ea82d50baa1864011806f1dce139c1064011835a049400688290022001a009c007035a0cec008c5bd1799003604e812305420114044400b800e16f4008400780460194003806d00160214028400b801a001c034800b00262a4c227844b002e012c05d88050052009a00bc00b001a004c003837b05dd001e032800f001a366c1bf864f000e3674062802d00b2018200ac15100ee052a009c00d003200ac009800f0709004e009808b011e023400680691ed63cd425b84511ca210743e5803300be06bc0ac86a6802700ac00c800d001e0e02006c02f00d233e46dd8eab001a005c6dc807d0196007404f820b00ce11a406e400d801a018c57f8012801b00346338c9902a6084c00a401380160b5c64d8c6900262eb2016c2ad006100a60128467022200b200ac27900463aac00582d7164616942b28d7f175a018c5d5400d8046003c092803517c1002e011801501be00e400588b301d20d7c15b8029085a017400684b708aa0d540234029802a037c00588b3056e0d7c02188e08017005401c800b007600a4032806c807736746c18f7500fe0c0403e8a211d46032c00e82d902f20824402802517b900a60058029055a17dc01d81050d9900ee2fb8805177216ec0174029802a002c01d8029100a01bc5a6803d0135010e0078048807707a4018867902bd005601c801500ae01a201cc0230072010c05f80168073002c01d8015009a01a401c8073017e0ab41198959169a11440958c98809b037c27d80730121010e01e80e9002a0eac52c403b8086360c6ce800b0142007c02680530746198c01d848505b208440808805076a0444417817912fe0092029cd830016010c40e80528143008c03e404380463a8a005c00f001500c60f48043048e317a006c42d00ba21ca005c00d0016008c01a8023024a184c5f2805d0062139400a87d7017e039201cc48500d100360118006801704940d681231eee2f22003c035024a06b43098f770262001c01c83f917c2185c6ce86370016003406c409d8abe072406180bc8137234c1538a008123226404888c6808b13e40224035802a00d204cc1630565025645488971d1d00ce094803312d9001608c800481270ef400240919cea0012044c10f0009021e14b8004810305dc00240798dfa001203bc77f000901d61b1800480e72dd4002406d8f3a0012034ccff0009019e324800480cb14ec002405d88f2001202bc47d0009014e28b800480a32df4002404f864203140c48081014e099a025c0c90c9e112c04d404980e600e4023c07301be009472f4045800a101c00a80728083044c07e4031806200ee79c8be100c62f8a01bc155178900ce22580a8806301bc590402d87d225fa013cb21028e2f8a012c03101bd008e20380048003016c000402180b231bc0318c70802300445ae806316bd004609581471969003620b8e9a8013051c6014007817a00cc1cf4005801e00145fa800d008100160038009000a0b5c0a980110356072c010836b00d204da010c17d17ea061415281ab0772152c71185ed0236013c0c6865f0b8a2ea46628255022e0a0406b8099065a17942b1401185be2fd400881b10a9618ac06f867d004500467468bf500ca0044010852117ea00940588e22804b2fd42a585ed00421484032816d03c235641928e711d1d00865fa854b0bda01940e8803b0042009402480370c3e07840fd826103de) (q (ReplayFast.packedGroup 1 0x263c6cd853d06fe36741aa85bd002a000c27780b705e6015429b847500161074013802906be056c004813b0a91000e003800f000a008c0008d9b0a7a) (ReplayFast.packedGroup 0 0x1c17a8011000e001400780230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22127 : (runProg 6 (evenMask 217) (s22127,get4 s22127 0) p22127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h107 h108 h111 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u111 (R u108 (R u107 Z2216 107) 108) 111)
  have u99 := (R u111 (R u108 (R u107 Z2220 107) 108) 111)
  have u123 := (R u111 (R u108 (R u107 Z2221 107) 108) 111)
  have u75 := (R u111 (R u108 (R u107 Z2222 107) 108) 111)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2444 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22127 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4847 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5601 u96 96) u112 112),Z942,Z942⟩,⟨(R Z2187 u105 105),(R (R Z7265 u75 75) u99 99),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3645⟩,⟨⟨Z194,(R (R Z5029 u109 109) u112 112),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5833 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2713 u120 120),(R Z7589 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3879⟩,⟨⟨(R u65 Z418 65),Z5220,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z6542 u28 28) u99 99),Z1461,Z1461⟩,(R u126 (R u121 Z2997 121) 126),(R Z4307 u90 90)⟩,⟨⟨Z700,(R (R Z5395 u90 90) u109 109),Z700,Z700⟩,⟨Z1760,(R Z6911 u75 75),Z1760,Z1760⟩,Z3427,Z4716⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4892 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5653,Z1032,Z1032⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z7346 u99 99),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3737⟩,⟨⟨Z287,(R (R Z5074 u84 84) u90 90),Z287,Z287⟩,⟨Z1193,Z5998,Z1193,Z1193⟩,⟨Z2758,(R Z7705 u99 99),Z2758,Z2758⟩,(R Z4035 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5261 u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z6738 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z3203 126),(R Z4423 u96 96)⟩,⟨⟨Z778,(R Z5446 u109 109),Z778,Z778⟩,⟨Z1860,Z6976,Z1860,Z1860⟩,Z3495,(R (R Z4754 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R Z5688 u112 112),Z1075,Z1075⟩,⟨Z2560,(R Z7444 u28 28),Z2560,Z2560⟩,Z3787⟩,⟨⟨(R u7 Z315 7),(R (R Z5116 u84 84) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1251 57),(R (R Z6194 u28 28) u75 75),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u56 Z2828 56),(R Z4142 u84 84)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5321 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R Z6796 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3321,(R Z4526 u112 112)⟩,⟨⟨(R u65 Z843 65),Z5501,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1937 40),(R Z7058 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3528,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4981 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,Z5748,Z1109,Z1109⟩,⟨Z2630,(R Z7515 u99 99),Z2630,Z2630⟩,Z3854⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5172 u84 84) u112 112),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1364 u28 28),(R Z6422 u99 99),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2941 57),Z4247⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5355 u90 90) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,(R Z6883 u52 52),Z1735,Z1735⟩,Z3359,(R Z4643 u109 109)⟩,⟨⟨Z887,Z5549,Z887,Z887⟩,⟨(R u40 Z2035 40),(R Z7129 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3595,(R (R Z4819 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4860 u76 76) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5610 u96 96) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2282 108),(R Z7300 u99 99),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3663⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5036 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z5855,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7596 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3947 u112 112)⟩,⟨⟨Z440,(R Z5236 u96 96),Z440,Z440⟩,⟨Z1475,(R (R Z6646 u52 52) u99 99),Z1475,Z1475⟩,Z3071,Z4331⟩,⟨⟨Z704,(R (R Z5401 u90 90) u112 112),Z704,Z704⟩,⟨Z1764,Z6926,Z1764,Z1764⟩,Z3437,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4908 u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z5661,Z1051,Z1051⟩,⟨(R u57 Z2515 57),(R Z7356 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3756⟩,⟨⟨Z291,(R (R Z5078 u84 84) u90 90),Z291,Z291⟩,⟨Z1203,Z6026,Z1203,Z1203⟩,⟨(R Z2767 u125 125),(R (R Z7741 u28 28) u99 99),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4059 u90 90)⟩,⟨⟨(R Z491 u90 90),(R (R Z5285 u109 109) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1555,(R (R Z6754 u28 28) u75 75),Z1555,Z1555⟩,(R u126 Z3207 126),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5454,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1879,(R Z6990 u52 52),Z1879,Z1879⟩,Z3503,(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4945 u90 90) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5696,Z1082,Z1082⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7451 u28 28) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3805⟩,⟨⟨(R u71 Z319 71),(R (R Z5125 u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z6310 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2851 u63 63),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z631,(R (R Z5333 u90 90) u112 112),Z631,Z631⟩,⟨(R u1 Z1675 1),(R Z6816 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3328,Z4548⟩,⟨⟨(R u65 Z851 65),(R (R Z5513 u96 96) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u104 104),(R Z7072 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3534,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4986 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5768 u112 112),Z1123,Z1123⟩,⟨Z2643,(R (R Z7524 u28 28) u99 99),Z2643,Z2643⟩,Z3861⟩,⟨⟨(R u71 Z361 71),(R Z5185 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R Z6486 u52 52),Z1378,Z1378⟩,(R (R u57 Z2948 57) u61 61),(R Z4266 u90 90)⟩,⟨⟨Z681,(R Z5359 u90 90),Z681,Z681⟩,⟨Z1743,Z6887,Z1743,Z1743⟩,Z3378,(R Z4654 u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5566 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z7181 u75 75) u99 99),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3613,(R (R (R Z4830 u76 76) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4876 u76 76) u109 109) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R (R Z5626 u96 96) u109 109),Z969,Z969⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7322 u28 28),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3696⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5049,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5957,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7633 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4004 u76 76)⟩,⟨⟨Z456,(R Z5241 u96 96),Z456,Z456⟩,⟨Z1490,(R Z6710 u52 52),Z1490,Z1490⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4374⟩,⟨⟨(R u7 Z719 7),Z5429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z6939 u99 99),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3454,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4914 u84 84) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z5668,Z1058,Z1058⟩,⟨(R u121 Z2541 121),(R Z7386 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨Z295,(R (R Z5094 u84 84) u109 109),Z295,Z295⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6058,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2803 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4114⟩,⟨⟨(R Z515 u43 43),(R Z5294 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u127 Z1594 127),(R Z6769 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 (R u111 Z3245 111) 127),(R Z4462 u96 96)⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5471,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z6999 u28 28) u52 52),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3510,(R (R Z4763 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4964,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5710 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2602,(R (R Z7472 u52 52) u99 99),Z2602,Z2602⟩,Z3824⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5136 u84 84),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6362 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2874 u103 103) u120 120),(R Z4203 u96 96)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5342 u90 90) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1704 65),(R Z6837 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3337,Z4575⟩,⟨⟨Z864,Z5522,Z864,Z864⟩,⟨Z1975,Z7084,Z1975,Z1975⟩,Z3566,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4995 u112 112),Z162,Z162⟩,⟨Z1127,Z5781,Z1127,Z1127⟩,⟨(R Z2661 u123 123),(R (R Z7550 u52 52) u99 99),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3866⟩,⟨⟨(R u71 Z366 71),(R Z5198 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1392 u75 75) u123 123),Z6502,(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z686,(R (R Z5366 u90 90) u112 112),Z686,Z686⟩,⟨Z1752,(R Z6891 u28 28),Z1752,Z1752⟩,Z3386,(R Z4666 u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5587 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2136,(R (R Z7200 u52 52) u75 75),Z2136,Z2136⟩,Z3617,(R (R Z4836 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4883 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R (R Z5634 u96 96) u112 112),Z982,Z982⟩,⟨(R u126 Z2391 126),Z7332,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3713⟩,⟨⟨Z269,(R (R Z5066 u84 84) u112 112),Z269,Z269⟩,⟨(R u71 Z1174 71),Z5978,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2748,(R Z7689 u28 28),Z2748,Z2748⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z461,Z5248,Z461,Z461⟩,⟨(R Z1498 u125 125),(R Z6731 u75 75),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4399⟩,⟨⟨Z770,(R Z5437 u96 96),Z770,Z770⟩,⟨(R u40 Z1825 40),(R Z6957 u52 52),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3471,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4921 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5682 u109 109),Z1070,Z1070⟩,⟨(R u121 Z2548 121),(R Z7416 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨(R u7 Z308 7),(R (R Z5107 u84 84) u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),Z6126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2816 126),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z547,Z5308,Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6783 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4475⟩,⟨⟨(R u1 Z819 1),(R Z5488 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1924,(R (R Z7043 u28 28) u75 75),Z1924,Z1924⟩,Z3519,(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4971 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5733 u112 112),Z1105,Z1105⟩,⟨Z2610,Z7501,Z2610,Z2610⟩,Z3829⟩,⟨⟨(R u7 Z337 7),(R (R Z5150 u84 84) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,Z6406,Z1355,Z1355⟩,(R u57 Z2936 57),(R Z4223 u109 109)⟩,⟨⟨Z657,(R (R Z5348 u90 90) u96 96),Z657,Z657⟩,⟨Z1723,(R (R Z6846 u28 28) u52 52),Z1723,Z1723⟩,Z3352,(R Z4627 u109 109)⟩,⟨⟨Z879,(R Z5535 u112 112),Z879,Z879⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7105 u52 52),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3572,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5013 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R (R Z5819 u109 109) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2694,(R Z7581 u99 99),Z2694,Z2694⟩,Z3875⟩,⟨⟨(R u1 Z389 1),(R Z5204 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6526 u52 52),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4291 u90 90)⟩,⟨⟨Z692,(R Z5376 u90 90),Z692,Z692⟩,⟨Z1756,Z6895,Z1756,Z1756⟩,Z3415,Z4679⟩,⟨⟨Z935,(R Z5592 u96 96),Z935,Z935⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z7220 u75 75) u99 99),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3633,(R (R Z4842 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4851 u76 76) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z5603 u96 96),Z943,Z943⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R (R Z7276 u52 52) u75 75) u99 99),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3647⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5841 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7590 u28 28) u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3881⟩,⟨⟨(R u65 Z421 65),(R Z5228 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6562 u28 28) u52 52),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z3020 57),(R Z4308 u90 90)⟩,⟨⟨Z701,(R (R Z5397 u90 90) u112 112),Z701,Z701⟩,⟨Z1761,Z6920,Z1761,Z1761⟩,Z3428,(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4896 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5657,Z1044,Z1044⟩,⟨Z2507,Z7347,Z2507,Z2507⟩,Z3738⟩,⟨⟨Z288,(R (R (R Z5075 u84 84) u90 90) u96 96),Z288,Z288⟩,⟨(R u56 Z1195 56),(R Z6002 u99 99),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2761,(R (R Z7716 u52 52) u99 99),Z2761,Z2761⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z488 u76 76),Z5266,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6741 u99 99),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u126 Z3204 126),(R Z4427 u96 96)⟩,⟨⟨Z779,(R Z5447 u112 112),Z779,Z779⟩,⟨(R u108 Z1864 108),(R Z6980 u52 52),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z3498,(R (R (R Z4755 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4939 u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5689 u112 112),Z1076,Z1076⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7445 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3789⟩,⟨⟨(R u7 Z316 7),(R (R Z5117 u84 84) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z6233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u56 Z2829 56),(R Z4143 u84 84)⟩,⟨⟨Z599,(R Z5325 u90 90),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z6804 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3322,Z4531⟩,⟨⟨(R u65 Z845 65),Z5504,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7062,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3530,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4983 u96 96) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5761 u109 109) u112 112),Z1112,Z1112⟩,⟨Z2632,Z7516,Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u7 Z342 7),(R (R Z5174 u84 84) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,Z6426,Z1368,Z1368⟩,(R u57 Z2945 57),Z4248⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5356 u90 90) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1738,(R Z6884 u75 75),Z1738,Z1738⟩,Z3372,(R Z4644 u109 109)⟩,⟨⟨Z897,(R (R Z5559 u109 109) u112 112),Z897,Z897⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z7130 u28 28) u99 99),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3596,(R Z4824 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4861 u76 76) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R Z5611 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z7305 u52 52),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3665⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5037 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5858,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7605 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3975 u76 76)⟩,⟨⟨Z446,(R Z5237 u96 96),Z446,Z446⟩,⟨Z1484,(R Z6650 u99 99),Z1484,Z1484⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4342 u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5406 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R Z6930 u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3443,(R (R Z4738 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4909 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R Z5664 u109 109),Z1053,Z1053⟩,⟨(R u57 Z2518 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩,⟨⟨Z292,(R (R (R Z5080 u84 84) u90 90) u109 109),Z292,Z292⟩,⟨(R (R Z1229 u84 84) u96 96),Z6030,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2769 u125 125),(R Z7742 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4083⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5286 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1556,(R (R Z6757 u75 75) u99 99),Z1556,Z1556⟩,(R u126 Z3208 126),(R Z4447 u96 96)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z5457 u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1893,(R Z6993 u28 28),Z1893,Z1893⟩,Z3505,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4946 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5700,Z1088,Z1088⟩,⟨Z2589,(R Z7452 u28 28),Z2589,Z2589⟩,Z3806⟩,⟨⟨(R u71 Z321 71),(R Z5127 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R Z6321 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 Z2862 127),(R Z4167 u84 84)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5338 u90 90),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u1 Z1677 1),(R Z6822 u99 99),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z3331,(R Z4559 u109 109)⟩,⟨⟨(R u65 Z853 65),(R (R Z5514 u96 96) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1972 u104 104),(R Z7075 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3550,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5769 u112 112),Z1124,Z1124⟩,⟨Z2646,(R (R Z7529 u28 28) u52 52),Z2646,Z2646⟩,Z3862⟩,⟨⟨(R u71 Z362 71),(R Z5188 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1389 u123 123),(R Z6493 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u121 Z2951 121),(R Z4267 u90 90)⟩,⟨⟨Z682,(R Z5361 u90 90),Z682,Z682⟩,⟨Z1744,Z6888,Z1744,Z1744⟩,Z3382,(R Z4655 u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z5570 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z7182 u75 75),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3614,(R (R (R Z4831 u76 76) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4877 u76 76) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R (R Z5630 u96 96) u109 109),Z971,Z971⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7325 u99 99),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3708⟩,⟨⟨Z247,Z5052,Z247,Z247⟩,⟨(R u71 Z1169 71),Z5958,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7637,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4007 u76 76)⟩,⟨⟨Z457,(R Z5243 u96 96),Z457,Z457⟩,⟨(R Z1495 u125 125),Z6713,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z3116 108),Z4383⟩,⟨⟨(R u7 Z722 7),(R Z5431 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6940,Z1818,Z1818⟩,Z3455,(R (R Z4743 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4915 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1060,Z5670,Z1060,Z1060⟩,⟨(R u121 Z2542 121),(R Z7404 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨Z296,(R (R Z5095 u84 84) u112 112),Z296,Z296⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z6074 u99 99),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u126 Z2806 126),(R (R Z7768 u28 28) u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4115⟩,⟨⟨(R Z517 u43 43),(R Z5296 u112 112),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u127 Z1597 127),(R Z6772 u99 99),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z3246 127),(R Z4463 u96 96)⟩,⟨⟨Z811,(R (R Z5481 u109 109) u112 112),Z811,Z811⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z7000 u28 28),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3512,(R (R Z4764 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4966 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5715,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2605,(R Z7491 u28 28),Z2605,Z2605⟩,Z3826⟩,⟨⟨Z334,(R (R Z5141 u84 84) u112 112),Z334,Z334⟩,⟨(R Z1312 u28 28),(R Z6374 u99 99),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u56 (R u40 Z2888 40) 56),Z4207⟩,⟨⟨Z652,(R (R (R Z5344 u90 90) u96 96) u109 109),Z652,Z652⟩,⟨(R (R Z1706 u99 99) u105 105),(R Z6839 u28 28),(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,Z3339,Z4581⟩,⟨⟨Z869,(R Z5525 u112 112),Z869,Z869⟩,⟨(R Z1976 u104 104),(R Z7085 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3568,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨Z163,Z4996,Z163,Z163⟩,⟨Z1128,Z5784,Z1128,Z1128⟩,⟨(R (R Z2663 u99 99) u123 123),(R Z7566 u52 52),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3868⟩,⟨⟨(R u71 Z368 71),(R (R Z5200 u90 90) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1393 u75 75) u123 123),(R Z6506 u99 99),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,Z2965,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z687,(R Z5371 u90 90),Z687,Z687⟩,⟨Z1753,Z6892,Z1753,Z1753⟩,Z3388,(R Z4667 u112 112)⟩,⟨⟨Z917,(R Z5588 u96 96),Z917,Z917⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7205 u28 28) u75 75),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3618,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4884 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5636 u96 96) u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 Z2393 126),Z7335,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3715⟩,⟨⟨Z270,(R Z5067 u84 84),Z270,Z270⟩,⟨(R u71 Z1175 71),Z5982,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2749,(R (R Z7690 u28 28) u99 99),Z2749,Z2749⟩,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨Z462,(R Z5250 u109 109),Z462,Z462⟩,⟨(R Z1499 u125 125),Z6733,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z3200 126),Z4403⟩,⟨⟨Z771,(R Z5441 u96 96),Z771,Z771⟩,⟨(R u40 Z1831 40),(R Z6961 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3472,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4924 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5683 u109 109),Z1072,Z1072⟩,⟨(R u121 Z2550 121),(R Z7421 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3783⟩,⟨⟨(R u7 Z309 7),(R (R Z5108 u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R Z6130 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2818 126),(R Z4131 u84 84)⟩,⟨⟨Z548,(R Z5316 u90 90),Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6785,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4486 u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5490 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1925 40),(R (R Z7051 u52 52) u75 75),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3521,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4972 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5734 u112 112),Z1106,Z1106⟩,⟨Z2611,(R Z7502 u28 28),Z2611,Z2611⟩,Z3830⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5155 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1358,(R Z6409 u28 28),Z1358,Z1358⟩,(R u57 Z2937 57),(R Z4227 u112 112)⟩,⟨⟨Z663,(R (R Z5350 u90 90) u96 96),Z663,Z663⟩,⟨Z1724,(R Z6847 u28 28),Z1724,Z1724⟩,Z3353,(R Z4631 u109 109)⟩,⟨⟨Z881,Z5540,Z881,Z881⟩,⟨(R u7 Z1990 7),Z7107,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3579,(R Z4814 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5014 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5821 u109 109) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2695,(R Z7586 u52 52),Z2695,Z2695⟩,Z3876⟩,⟨⟨(R u1 Z395 1),(R Z5206 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6530,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4295 u90 90)⟩,⟨⟨Z693,(R Z5380 u90 90),Z693,Z693⟩,⟨Z1757,(R Z6899 u52 52),Z1757,Z1757⟩,Z3422,Z4695⟩,⟨⟨Z938,(R Z5593 u96 96),Z938,Z938⟩,⟨(R u108 Z2173 108),(R (R Z7241 u75 75) u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3635,(R Z4843 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4852 u76 76) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,(R Z5606 u96 96),Z954,Z954⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7295,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3649⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5032 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5845 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7591 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z430 65),Z5233,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6602 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z3022 57),(R Z4318 u96 96)⟩,⟨⟨Z702,(R (R Z5398 u90 90) u112 112),Z702,Z702⟩,⟨Z1762,(R Z6922 u28 28),Z1762,Z1762⟩,Z3430,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4899 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5658,Z1046,Z1046⟩,⟨(R u57 Z2509 57),(R Z7351 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨Z289,(R (R Z5076 u84 84) u90 90),Z289,Z289⟩,⟨(R u56 Z1197 56),Z6006,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2764,(R Z7717 u99 99),Z2764,Z2764⟩,(R Z4044 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5270 u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z6746 u52 52),Z1553,Z1553⟩,(R u126 Z3205 126),(R Z4431 u96 96)⟩,⟨⟨Z780,Z5449,Z780,Z780⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6982 u28 28),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z3500,(R (R Z4756 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4940 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5691 u112 112),Z1077,Z1077⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7446 u28 28) u99 99),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3801⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5119 u84 84) u96 96) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z6269,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u56 Z2831 56),(R Z4147 u84 84)⟩,⟨⟨Z609,(R (R Z5327 u90 90) u96 96),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z6808 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3325,Z4535⟩,⟨⟨(R u65 Z847 65),(R Z5509 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z7066 u52 52),Z1957,Z1957⟩,Z3531,(R (R (R Z4786 u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4984 u96 96) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5762 u109 109),Z1115,Z1115⟩,⟨(R Z2635 u52 52),(R Z7520 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5176 u84 84) u112 112),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1369,(R Z6442 u52 52),Z1369,Z1369⟩,(R u57 Z2946 57),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z679,(R Z5357 u90 90),Z679,Z679⟩,⟨Z1740,Z6885,Z1740,Z1740⟩,Z3373,(R Z4650 u112 112)⟩,⟨⟨Z909,(R Z5560 u109 109),Z909,Z909⟩,⟨(R u40 Z2041 40),(R (R Z7135 u28 28) u52 52),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3606,(R (R Z4826 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4862 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R Z5615 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2313,(R Z7310 u28 28),Z2313,Z2313⟩,Z3671⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5040 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5864,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2719,(R (R Z7616 u52 52) u99 99),Z2719,Z2719⟩,(R Z3990 u76 76)⟩,⟨⟨Z452,(R (R Z5239 u96 96) u109 109),Z452,Z452⟩,⟨Z1485,(R Z6666 u52 52),Z1485,Z1485⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4361⟩,⟨⟨(R u7 Z713 7),(R Z5410 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z6934,Z1788,Z1788⟩,Z3451,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4911 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5666,Z1054,Z1054⟩,⟨(R u121 Z2535 121),(R Z7370 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z293,(R (R (R Z5081 u84 84) u90 90) u112 112),Z293,Z293⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6050,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2770 u125 125),(R (R Z7746 u28 28) u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4091 u109 109)⟩,⟨⟨Z499,(R Z5290 u109 109),Z499,Z499⟩,⟨(R Z1579 u63 63),(R (R Z6762 u52 52) u75 75),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z3209 126),(R Z4450 u96 96)⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5462,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1894,(R (R Z6994 u28 28) u99 99),Z1894,Z1894⟩,Z3506,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4950 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5703,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2596,(R Z7454 u99 99),Z2596,Z2596⟩,Z3808⟩,⟨⟨(R u71 Z325 71),(R Z5128 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1282 u90 90),Z6350,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u127 Z2866 127),(R Z4191 u90 90)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5340 u90 90) u96 96),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u65 Z1692 65),(R Z6829 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3333,(R Z4563 u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z5519 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u104 104),(R Z7080 u52 52),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3563,(R (R (R Z4791 u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨Z141,Z4992,Z141,Z141⟩,⟨Z1125,(R Z5772 u112 112),Z1125,Z1125⟩,⟨Z2652,(R Z7530 u28 28),Z2652,Z2652⟩,Z3863⟩,⟨⟨(R u71 Z363 71),(R Z5196 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1390 u75 75) u123 123),(R Z6494 u28 28),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,(R u121 Z2953 121),(R Z4271 u90 90)⟩,⟨⟨Z683,(R Z5363 u90 90),Z683,Z683⟩,⟨Z1746,Z6889,Z1746,Z1746⟩,Z3384,(R Z4658 u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5579,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z2052 40),(R (R Z7192 u28 28) u75 75),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3615,(R (R Z4832 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4879 u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R (R Z5632 u96 96) u112 112),Z973,Z973⟩,⟨(R (R Z2320 u46 46) u61 61),Z7326,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z267,(R Z5061 u84 84),Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5961 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7641 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4011 u76 76)⟩,⟨⟨Z459,(R Z5245 u96 96),Z459,Z459⟩,⟨(R Z1496 u125 125),(R Z6724 u99 99),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u108 Z3117 108),(R Z4391 u109 109)⟩,⟨⟨Z758,(R Z5432 u96 96),Z758,Z758⟩,⟨(R u40 Z1819 40),(R Z6944 u52 52),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3456,(R (R Z4744 u76 76) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4916 u84 84),Z35,Z35⟩,⟨Z1064,(R (R Z5680 u109 109) u112 112),Z1064,Z1064⟩,⟨(R u121 Z2544 121),(R Z7409 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3778⟩,⟨⟨(R u7 Z302 7),(R Z5100 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R Z6094 u52 52),Z1235,Z1235⟩,⟨(R u126 Z2807 126),(R (R Z7801 u52 52) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4116⟩,⟨⟨(R Z518 u43 43),Z5301,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6773,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u127 (R u111 Z3247 111) 127),(R Z4464 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5482 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u109 109),Z7003,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3515,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4967,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5725 u109 109) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2607,(R Z7494 u99 99),Z2607,Z2607⟩,Z3827⟩,⟨⟨(R u7 Z335 7),(R Z5146 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6394 u52 52),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4211⟩,⟨⟨Z653,(R (R (R Z5345 u90 90) u96 96) u112 112),Z653,Z653⟩,⟨Z1712,(R Z6840 u28 28),Z1712,Z1712⟩,Z3341,Z4583⟩,⟨⟨Z875,Z5526,Z875,Z875⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7093 u52 52),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3569,(R Z4801 u76 76)⟩⟩,⟨⟨⟨Z164,Z5000,Z164,Z164⟩,⟨Z1129,(R (R Z5817 u109 109) u112 112),Z1129,Z1129⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z7568 u28 28),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3873⟩,⟨⟨(R Z386 u104 104),(R (R Z5201 u90 90) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z6510,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4287 u90 90) u112 112)⟩,⟨⟨Z689,(R (R Z5374 u90 90) u109 109),Z689,Z689⟩,⟨Z1754,Z6893,Z1754,Z1754⟩,Z3390,(R Z4668 u112 112)⟩,⟨⟨Z924,(R (R Z5590 u96 96) u109 109),Z924,Z924⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7208 u75 75) u99 99),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3619,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4885 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5645 u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u126 Z2394 126),(R Z7336 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨Z272,(R Z5068 u84 84),Z272,Z272⟩,⟨Z1182,Z5986,Z1182,Z1182⟩,⟨Z2755,(R (R Z7695 u28 28) u52 52),Z2755,Z2755⟩,(R Z4027 u76 76)⟩,⟨⟨Z473,Z5252,Z473,Z473⟩,⟨(R u126 Z1535 126),Z6735,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z3201 126),Z4416⟩,⟨⟨Z774,Z5443,Z774,Z774⟩,⟨(R u108 Z1858 108),(R Z6969 u52 52),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z3489,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R Z5685 u109 109),Z1073,Z1073⟩,⟨(R u121 Z2551 121),(R Z7427 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3784⟩,⟨⟨(R u7 Z310 7),(R Z5113 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),(R Z6162 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2825,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨Z551,(R (R Z5319 u90 90) u109 109),Z551,Z551⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6786 u99 99),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z3318,Z4506⟩,⟨⟨(R u1 Z825 1),(R Z5492 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1928 40),Z7053,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3524,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z87,Z4977,Z87,Z87⟩,⟨Z1107,(R Z5736 u112 112),Z1107,Z1107⟩,⟨Z2612,(R Z7510 u52 52),Z2612,Z2612⟩,Z3832⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5165 u84 84) u109 109) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1361,(R Z6410 u28 28),Z1361,Z1361⟩,(R u57 Z2939 57),Z4231⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5352 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,(R Z6861 u52 52),Z1726,Z1726⟩,Z3355,(R Z4635 u109 109)⟩,⟨⟨Z882,(R Z5543 u109 109),Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z7118 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3589,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5015,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5826 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2700,Z7587,Z2700,Z2700⟩,Z3877⟩,⟨⟨(R u1 Z396 1),Z5210,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z6534 u28 28),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4299 u90 90)⟩,⟨⟨Z695,(R (R (R Z5390 u90 90) u109 109) u112 112),Z695,Z695⟩,⟨Z1758,Z6900,Z1758,Z1758⟩,Z3424,Z4703⟩,⟨⟨Z940,(R Z5594 u96 96),Z940,Z940⟩,⟨(R u108 Z2175 108),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3642,(R Z4844 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4857 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R (R Z5609 u96 96) u109 109),Z958,Z958⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7297 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3651⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5848 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2716 u84 84),(R (R Z7595 u28 28) u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3927⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5235 u96 96),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6626,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z3033 57),Z4322⟩,⟨⟨Z703,(R (R Z5399 u90 90) u112 112),Z703,Z703⟩,⟨Z1763,(R Z6925 u99 99),Z1763,Z1763⟩,Z3433,(R (R Z4735 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4905 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z5659,Z1049,Z1049⟩,⟨(R u57 Z2512 57),(R (R Z7355 u28 28) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3741⟩,⟨⟨Z290,(R (R Z5077 u84 84) u90 90),Z290,Z290⟩,⟨(R u56 Z1200 56),(R Z6022 u52 52),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2766 u125 125),(R Z7732 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4056⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5275,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1554,Z6747,Z1554,Z1554⟩,(R u126 Z3206 126),(R (R Z4439 u96 96) u109 109)⟩,⟨⟨Z784,Z5450,Z784,Z784⟩,⟨Z1871,Z6986,Z1871,Z1871⟩,Z3501,(R (R Z4757 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4944 u90 90) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5694,Z1079,Z1079⟩,⟨(R Z2585 u54 54),(R Z7447 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3803⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z6309 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u56 Z2832 56),(R Z4151 u84 84)⟩,⟨⟨Z620,(R Z5328 u90 90),Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z6811 u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3326,Z4539⟩,⟨⟨(R u65 Z849 65),(R Z5511 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,Z7071,Z1968,Z1968⟩,Z3533,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5766 u109 109),Z1118,Z1118⟩,⟨Z2640,(R Z7523 u28 28),Z2640,Z2640⟩,Z3860⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5181 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1372,Z6450,Z1372,Z1372⟩,(R u57 Z2947 57),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨Z680,(R Z5358 u90 90),Z680,Z680⟩,⟨Z1741,Z6886,Z1741,Z1741⟩,Z3375,(R Z4651 u112 112)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5564 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z7172 u52 52),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3609,(R (R Z4828 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4866 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5625 u96 96) u109 109) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7314,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3677⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5045,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5954,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2735,(R Z7632 u52 52),Z2735,Z2735⟩,(R Z4002 u76 76)⟩,⟨⟨Z453,(R (R Z5240 u96 96) u112 112),Z453,Z453⟩,⟨Z1487,Z6670,Z1487,Z1487⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4370 u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z5413 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),(R Z6936 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3452,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4913 u84 84) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z5667,Z1056,Z1056⟩,⟨(R u121 Z2538 121),(R Z7377 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨Z294,(R (R Z5086 u84 84) u90 90),Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),Z6053,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2771 u125 125),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4103⟩,⟨⟨Z514,(R Z5292 u112 112),Z514,Z514⟩,⟨(R u127 Z1592 127),Z6767,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 (R Z3210 u125 125) 126),(R Z4451 u96 96)⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z5466 u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1903,(R Z6995 u28 28),Z1903,Z1903⟩,Z3509,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4954,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1099 u54 54),(R Z5709 u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2598,(R Z7461 u99 99),Z2598,Z2598⟩,Z3823⟩,⟨⟨(R u71 Z328 71),(R (R Z5131 u84 84) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6358,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u127 Z2869 127),Z4199⟩,⟨⟨(R Z650 u109 109),(R (R Z5341 u90 90) u96 96),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1695 65),(R Z6832 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3335,Z4567⟩,⟨⟨(R u65 Z856 65),Z5521,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u104 104),Z7083,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3564,(R (R (R Z4792 u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z4994 u109 109),Z161,Z161⟩,⟨Z1126,Z5777,Z1126,Z1126⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z7544 u52 52),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3864⟩,⟨⟨(R u71 Z365 71),(R Z5197 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1391 u75 75) u123 123),Z6498,(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,(R u121 Z2962 121),(R Z4275 u90 90)⟩,⟨⟨Z685,(R (R Z5365 u90 90) u109 109),Z685,Z685⟩,⟨Z1750,Z6890,Z1750,Z1750⟩,Z3385,(R Z4659 u112 112)⟩,⟨⟨(R Z915 u90 90),Z5582,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2089 57),(R (R Z7195 u75 75) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3616,(R (R Z4833 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4881 u76 76) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R (R Z5633 u96 96) u112 112),Z976,Z976⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7330 u52 52),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3712⟩,⟨⟨Z268,(R Z5063 u84 84),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5974,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7650 u28 28) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4019 u76 76) u109 109)⟩,⟨⟨Z460,Z5247,Z460,Z460⟩,⟨(R Z1497 u125 125),(R Z6729 u52 52),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z3119 u123 123),(R Z4394 u112 112)⟩,⟨⟨Z768,(R (R Z5435 u96 96) u109 109),Z768,Z768⟩,⟨Z1822,(R Z6949 u28 28),Z1822,Z1822⟩,Z3458,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4919 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,(R Z5681 u109 109),Z1067,Z1067⟩,⟨(R u121 Z2547 121),(R Z7413 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u7 Z304 7),(R Z5103 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),Z6098,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2815 126),(R Z4123 u84 84)⟩,⟨⟨(R Z519 u43 43),Z5305,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1614,(R Z6777 u52 52),Z1614,Z1614⟩,(R u127 (R u111 Z3257 111) 127),Z4474⟩,⟨⟨(R u1 Z817 1),(R Z5486 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z7037 u75 75),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3517,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4969,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5730 u109 109),Z1103,Z1103⟩,⟨Z2608,(R Z7499 u52 52),Z2608,Z2608⟩,Z3828⟩,⟨⟨(R u7 Z336 7),(R (R Z5149 u84 84) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z6398,Z1341,Z1341⟩,(R u57 Z2935 57),Z4215⟩,⟨⟨Z654,(R (R Z5346 u90 90) u96 96),Z654,Z654⟩,⟨Z1718,(R (R Z6841 u28 28) u99 99),Z1718,Z1718⟩,Z3351,(R (R Z4623 u109 109) u112 112)⟩,⟨⟨Z877,Z5530,Z877,Z877⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7097 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3570,(R (R Z4806 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5010,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5818 u109 109) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7578 u28 28),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3874⟩,⟨⟨Z387,(R Z5202 u90 90),Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6525 u52 52),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨Z690,(R (R Z5375 u90 90) u112 112),Z690,Z690⟩,⟨Z1755,(R Z6894 u99 99),Z1755,Z1755⟩,Z3413,Z4675⟩,⟨⟨Z926,(R (R Z5591 u96 96) u112 112),Z926,Z926⟩,⟨(R Z2161 u46 46),(R (R Z7217 u28 28) u75 75),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3620,(R (R Z4841 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4887 u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5648 u96 96),Z1023,Z1023⟩,⟨(R (R Z2396 u109 109) u112 112),Z7337,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3735⟩,⟨⟨Z285,(R Z5071 u84 84),Z285,Z285⟩,⟨(R u56 Z1191 56),(R Z5990 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2757,(R Z7696 u28 28),Z2757,Z2757⟩,(R Z4030 u76 76)⟩,⟨⟨Z484,Z5256,Z484,Z484⟩,⟨(R u126 Z1536 126),Z6737,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z3202 126),(R Z4422 u96 96)⟩,⟨⟨Z777,Z5444,Z777,Z777⟩,⟨(R u108 Z1859 108),(R Z6972 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3491,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4930 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,(R Z5687 u112 112),Z1074,Z1074⟩,⟨Z2556,(R Z7437 u99 99),Z2556,Z2556⟩,Z3786⟩,⟨⟨(R u7 Z314 7),(R (R Z5115 u84 84) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1250 57),(R Z6190 u75 75),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u56 Z2826 56),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z557,(R (R Z5320 u90 90) u112 112),Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6791 u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3319,Z4508⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z7056,Z1931,Z1931⟩,Z3527,(R (R Z4777 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4979 u96 96),Z88,Z88⟩,⟨Z1108,Z5745,Z1108,Z1108⟩,⟨Z2613,(R Z7512 u28 28),Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u7 Z340 7),(R (R Z5170 u84 84) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z6418,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2940 57),Z4239⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5353 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1729,(R (R Z6867 u52 52) u99 99),Z1729,Z1729⟩,Z3357,(R Z4641 u109 109)⟩,⟨⟨Z885,(R Z5544 u112 112),Z885,Z885⟩,⟨(R u7 Z1996 7),(R Z7126 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3591,(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5019,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5830 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2706,(R Z7588 u28 28),Z2706,Z2706⟩,Z3878⟩,⟨⟨(R u1 Z398 1),(R Z5215 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z6541 u28 28) u99 99),Z1447,Z1447⟩,(R u126 (R u121 Z2996 121) 126),(R Z4305 u90 90)⟩,⟨⟨Z699,(R (R Z5392 u90 90) u109 109),Z699,Z699⟩,⟨Z1759,(R Z6905 u75 75),Z1759,Z1759⟩,Z3425,Z4704⟩,⟨⟨Z941,(R Z5596 u96 96),Z941,Z941⟩,⟨(R u108 Z2177 108),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3644,(R Z4845 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22127 ok22127)
