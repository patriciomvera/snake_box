import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 855785094336987158) (lf 90117)) (node (lf 6912663591) (lf 954873077803057176) (lf 6912663591) (lf 6912663591)) (node (lf 4899528773) (lf 954868679890862144) (lf 4899528773) (lf 4899528773)) (node (lf 7584145509) (lf 1130511269750145062) (lf 7584145509) (lf 7584145509))) (node (node (lf 614411) (lf 136348502523928) (lf 972878685722574886) (lf 614411)) (node (lf 3288719405) (lf 7527172387765978988572) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 7231754255613330292744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 7305793463174249873470) (lf 10403111059)) (node (lf 136902151184567) (lf 900814490588217388) (lf 136902151184567) (lf 136902151184567)) (node (lf 65427317907479) (lf 1117015860944044118) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020074998952721350716) (lf 1071957875511640072) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10478164998020038606860) (lf 1035951068658057312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1597507) (lf 954863183674900534) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7453250294686092181516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3457381) (lf 972859988790345750) (lf 1335431)) (node (lf 58827831861283) (lf 1026937269984591896) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416009) (lf 8855473088855513284672) (lf 5436416009) (lf 5436416009)) (node (lf 8121098313) (lf 1130534359763107882) (lf 8121098313) (lf 8121098313))) (node (node (lf 112711552835717) (lf 10470121500) (lf 7305703380186586021930) (lf 112711552835717)) (node (lf 8855301943827497320592) (lf 954848888949997596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 8855446073854818779212) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 6272568599774962565128) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 109960491778120) (lf 999907975236288582) (lf 117108525670533)) (node (lf 1126004372998078634) (lf 9150539918246993887276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769429) (lf 15435874394) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 8781541966586139164680) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 1080990363466727526) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 126456051843126) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051153) (lf 1130512367516958732) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506491) (lf 909804095912099852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 792718202181648410) (lf 9463472261)) (node (lf 11879686315) (lf 15033171992) (lf 11879686315) (lf 11879686315)) (node (lf 58829979607107) (lf 954873078205808712) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 138002266783818) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 918834388602028086) (lf 7231979457584931782704) (lf 1695889)) (node (lf 1515669) (lf 8855446047466539712540) (lf 1515669) (lf 1515669)) (node (lf 14295916739) (lf 1026937269984608340) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 8191047997842755108872) (lf 1728691) (lf 1728691))) (node (node (lf 86871553228934) (lf 1008922874092453972) (lf 86871553228934) (lf 86871553228934)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123159866671304) (lf 9150621013826612281444) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 15100780689) (lf 16643981319) (lf 15100780689) (lf 15100780689)) (node (lf 125908377215173) (lf 109963645616186) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1130525562193559572) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 828753600833699860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3383707) (lf 6494019617145101828134) (lf 1237127)) (node (lf 4228243499) (lf 94568469331996) (lf 4228243499) (lf 4228243499)) (node (lf 100344827939109294114947140) (lf 123158724870216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856897071) (lf 1130525565549002822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 12214255627) (lf 909834889216999492) (lf 5435957257)) (node (lf 135802505339063) (lf 837764095804915756) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237829) (lf 9150611997831264501844) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583256) (lf 7969759126551875895304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738740763) (lf 126453166162006) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 837769593363054646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869909) (lf 136355548954736) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7305604284502109274124) (lf 3227927) (lf 3227927))) (node (node (lf 1859747) (lf 954863182198259736) (lf 1859747) (lf 1859747)) (node (lf 98530627489893313900199942) (lf 8855473085556978401338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 1130496975293464602) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391829) (lf 909808493958610964) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 972878684648833046) (lf 155659)) (node (lf 819750800901554310) (lf 1026930672914726936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 116561118134336) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098343) (lf 1130525563401519142) (lf 8121098343) (lf 8121098343))) (node (node (lf 1663115) (lf 819740903416971292) (lf 7453340380972290916390) (lf 1663115)) (node (lf 7583834161) (lf 8412616103305648078876) (lf 7583834161) (lf 7583834161)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510795824) (lf 8190984947447971807240) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 918844280247222283) (lf 891817185193279550) (lf 14161240211)) (node (lf 34638710399019) (lf 918828888023990316) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 15301640278) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 855758701360300040) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 15033491552) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 100062672371766) (lf 6644359235) (lf 6644359235)) (node (lf 12913153249393756520526) (lf 1130522262853320712) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440941) (lf 828759097855049740) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3457387) (lf 828753601236353050) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1117009263874179096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125705) (lf 131954281152576) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030211084363) (lf 855780694075883568) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7527046280383705464964) (lf 900814492802809900) (lf 101166478917674) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 8855392004271011168284) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 8855464088253328293964) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007699) (lf 7231799291609604079624) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 13422878792) (lf 999917870841004112) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1116987273641639980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426865689) (lf 1117024657037197402) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 999873890375827464) (lf 3318163) (lf 3318163))) (node (node (lf 1564831) (lf 15435874315) (lf 1564831) (lf 1564831)) (node (lf 97926090784102505085681668) (lf 131953610063926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 1130534357749841932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 8781623033578455236620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 101165405175834) (lf 10000375941)) (node (lf 15906218155) (lf 15435874328) (lf 15906218155) (lf 15906218155)) (node (lf 99740291233317385788735498) (lf 954873079279550536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 1130511271360757822) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302663) (lf 100064618528822) (lf 8781505959779352690736) (lf 1302663)) (node (lf 34638307680279) (lf 1035913683316555804) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972254741) (lf 14227783764) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 828753600028393480) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 1080980467862077524) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405495) (lf 126455380754476) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117015867454554312) (lf 15301689444) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 5682272791614206427148) (lf 3162383) (lf 3162383))) (node (node (lf 123155906789520) (lf 1080949679992307736) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111747289221) (lf 116560715481146) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 6494019607249497178132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 100064618266648) (lf 7453250308979743342630) (lf 1677860873)) (node (lf 7449600047) (lf 7084387479601361141788) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 9150611991234194735176) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058063) (lf 1130534361910591562) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 102263641817146) (lf 108863999836230) (lf 11879456909)) (node (lf 105015642841255) (lf 7379562415175108132908) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 126458065109076) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754200477912) (lf 7305703361494888349704) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85232590957989897410068490) (lf 1106006) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028284) (lf 8855301946572114755638) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321741) (lf 138000521404464) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 6272640659568023879692) (lf 3522841) (lf 3522841))) (node (node (lf 12013887651) (lf 12214255640) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 131953878499386) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526567) (lf 1130511268944838682) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 8191048005539336503318) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 7969849206241004863510) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1117002666804314136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 1008911876090445888) (lf 48933703852101) (lf 48933703852101)) (node (lf 991335) (lf 138001058709546) (lf 991335) (lf 991335))) (node (node (lf 42333143932933) (lf 85771235835932) (lf 7453376409769309945894) (lf 42333143932933)) (node (lf 132504104607919) (lf 109961632350236) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 1117004865827684428) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731837104) (lf 6493920521460625080328) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182728842672787832836) (lf 109960223211592) (lf 1071961172301447230) (lf 10182728842672787832836)) (node (lf 34638576115739) (lf 8855355984270085161004) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106603545) (lf 1117024657037197398) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018097) (lf 7305793433487435923464) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832345237) (lf 125353654567012) (lf 14832345237) (lf 14832345237)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1130485979237498892) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 909828289194442764) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 747682205907861530) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 125351037157400) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 110514207752328) (lf 8265060189303468556360) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076604459) (lf 1130514568956166192) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 94567328989228) (lf 8781541985277836836906) (lf 253969)) (node (lf 1466515) (lf 1116978477548617756) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298487312) (lf 1080976068272013388) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 7969669054559328321544) (lf 2023651) (lf 2023651))) (node (node (lf 47830836387863) (lf 1035940073810214988) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 1116987273641672748) (lf 4362575917) (lf 4362575917)) (node (lf 66526426767385) (lf 125359358771296) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1106026) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 864793390150582330) (lf 117111478853827) (lf 117111478853827)) (node (lf 17248821471) (lf 1130496974890811412) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 6493929535256949604372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 7453340374375221149722) (lf 13221666949)) (node (lf 15906218125) (lf 16107044888) (lf 15906218125) (lf 15906218125)) (node (lf 113263389532298) (lf 1117002666804428872) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177933) (lf 1130525565012131902) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695903) (lf 1026920779927552054) (lf 972874282441506864) (lf 1695903)) (node (lf 11437260579116744491030) (lf 10469851164) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726246480931749908) (lf 8412724220483030745172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 747672310303211528) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 14228185172) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372703) (lf 9150666019036560490540) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909840411) (lf 1080990361923174502) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7453160222693544607756) (lf 3293455) (lf 3293455))) (node (node (lf 123158188490896) (lf 954857684640038936) (lf 123158188490896) (lf 123158188490896)) (node (lf 7822338331541218279556) (lf 12482953274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676963) (lf 138001058545686) (lf 15906676963) (lf 15906676963)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79174032212100) (lf 112159514787864) (lf 7305703377987562766374) (lf 79174032212100)) (node (lf 16040468655) (lf 8855274910680699322396) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 126457259802696) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317645164718) (lf 1130534363252768862) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 1080966174479351866) (lf 111063023091786) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9150449846254446313516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990910679573102740) (lf 131955623329876) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754200232120) (lf 8781442887394336833544) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 711654513434574986) (lf 9329000538) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575609) (lf 900819988146356278) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 1130484879457419272) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 7231871351402665394188) (lf 3277083) (lf 3277083))) (node (node (lf 1876131) (lf 900825483422728216) (lf 1876131) (lf 1876131)) (node (lf 927851487757353094) (lf 8412616123096857378880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 1130522264061280282) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 7969741119849947774998) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 882787995705966614) (lf 1335429)) (node (lf 401417) (lf 13690830872) (lf 401417) (lf 401417)) (node (lf 48933166948361) (lf 8486511185782886891584) (lf 48933166948361) (lf 48933166948361)) (node (lf 925797) (lf 1130514568553513002) (lf 925797) (lf 925797))) (node (node (lf 81000834017446539126980612) (lf 1080949681804935196) (lf 8781559997477323096102) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 8412634117704157593628) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 1080976068271882316) (lf 14966972619) (lf 14966972619)) (node (lf 140753663525040) (lf 666607517010395144) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10537312403) (lf 1026930672914726923) (lf 7969885260326791331908) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 8265096202707324796972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 15033172058) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952513) (lf 7453376393276635529224) (lf 17248952513) (lf 17248952513))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8855464076158700388406) (lf 14161633475) (lf 14161633475)) (node (lf 123160269275294) (lf 792710508485935116) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522871) (lf 7453340366678639755276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 7231889373497756303386) (lf 4630585349)) (node (lf 26941055131661) (lf 737304) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 11543085067) (lf 909828291610361904) (lf 1187979)) (node (lf 12550824099) (lf 1116978477548650524) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 131955086458956) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 828747002958528520) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 13690830859) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 9150593961442522431532) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930389) (lf 131956428636256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 828743704692031500) (lf 3227913) (lf 3227913))) (node (node (lf 12953313437) (lf 1117024658312331376) (lf 12953313437) (lf 12953313437)) (node (lf 125908377182403) (lf 7822320309438543102010) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1130507970007253012) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 6272586620770541846548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3441021) (lf 891797393983979546) (lf 188423)) (node (lf 3288719399) (lf 7379472334386467536924) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 1117002666804461640) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 1130525565414785092) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 1080963975187660854) (lf 891817192172601406) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 7379517379178834346028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 6494019600652427411464) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 125353386082390) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299327662) (lf 7527109351664846848054) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 104576584825608357357895706) (lf 136354877866086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227925) (lf 6493947545257412608012) (lf 3227925) (lf 3227925))) (node (node (lf 6644129827) (lf 1080958476085461016) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167501956) (lf 12482986042) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 137998776270870) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7453367392674450538516) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 123154631229464) (lf 882806693175001126) (lf 1138699)) (node (lf 12819226791) (lf 7822284264148849655836) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 9150666034429723279432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 12483387450) (lf 122058139484240) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 900814489246040108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470535) (lf 131948912263254) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 909828288926007304) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 737287) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 918834385582129206) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 1130496974085505032) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 6494019602851450667020) (lf 3490077) (lf 3490077))) (node (node (lf 1876101) (lf 1026926274868150296) (lf 1876101) (lf 1876101)) (node (lf 1035941177349128326) (lf 8265060184905422045248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 1130496976098770982) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359067) (lf 8191120063133374562326) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 882806692101259286) (lf 286725)) (node (lf 88859811120685952352403462) (lf 109956934729752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016421) (lf 1130512369261789222) (lf 8121016421) (lf 8121016421))) (node (node (lf 1155211) (lf 1105944) (lf 999900283486847014) (lf 1155211)) (node (lf 4362477613) (lf 7822320292945868685340) (lf 4362477613) (lf 4362477613)) (node (lf 5436465227) (lf 8412670172889455689804) (lf 5436465227) (lf 5436465227)) (node (lf 7584194641) (lf 7305541231908302716936) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 12886007872) (lf 882809985938522174) (lf 12013723795)) (node (lf 16711688377) (lf 9150485875051465343020) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215151174) (lf 15033172054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105595) (lf 7231979435594699227144) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 1035951068926492768) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 9150539923744552026166) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1130512367248523272) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 765688907835981836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3506533) (lf 8781623039076013375510) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1035944469373550616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973286921) (lf 126456722931776) (lf 5973286921) (lf 5973286921)) (node (lf 991345) (lf 101166881873968) (lf 991345) (lf 991345))) (node (node (lf 112711552966797) (lf 819749699241558060) (lf 7453277332776530870314) (lf 112711552966797)) (node (lf 1080969475564880016) (lf 8265096193911231774748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1071978770998051014) (lf 9150593979034708475980) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974931) (lf 6493929528659879837704) (lf 974931) (lf 974931))) (node (node (lf 14295474325) (lf 1080973870792310856) (lf 8191327255104513048646) (lf 14295474325)) (node (lf 1126004372998078618) (lf 116559775957036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287332377) (lf 131948912394330) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 909801896888844296) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 1080990363735162982) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 1080963973644107830) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 1130514566540247052) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 7969903243938975268876) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 7969786158045244817434) (lf 10000343173)) (node (lf 97318390292621) (lf 1080989262411497496) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 8265096218100487585864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194661) (lf 16845832272) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302667) (lf 918834388870463542) (lf 7305766433879904206896) (lf 1302667)) (node (lf 12349489300) (lf 9150593952646429409308) (lf 12349489300) (lf 12349489300)) (node (lf 14295916691) (lf 116555346788436) (lf 14295916691) (lf 14295916691)) (node (lf 1126035161941164210) (lf 8781343808202534502408) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 100066162565254) (lf 1026937272333533268) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732417495893935505438) (lf 125355869110316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136354476007636) (lf 126459138850916) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 666609716033650700) (lf 3244301) (lf 3244301))) (node (node (lf 15101075613) (lf 16644104312) (lf 15101075613) (lf 15101075613)) (node (lf 117111478853765) (lf 918836584605384762) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1130534358286712852) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 7305658332095684329492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 9060401163) (lf 828755801064947750) (lf 1368199)) (node (lf 7449468971) (lf 7379517370382741323804) (lf 7449468971) (lf 7449468971)) (node (lf 100344237589254090412032012) (lf 8486529204579442917448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666798638) (lf 1130534361642156102) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5436219409) (lf 12214951990) (lf 107764488208452) (lf 5436219409)) (node (lf 101717107859607) (lf 8855274919476792344620) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 125358553464916) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956299961) (lf 8191120055436793167880) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85231410240267290920763402) (lf 131950455947350) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 8855274924974350483510) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 137999045009434) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7453178237092054122508) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 100061329932312) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 126456320278586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 1130500273828397082) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 8781650059574266019860) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 999900282413105174) (lf 286739)) (node (lf 1035923583015338118) (lf 1035937872303685656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1008911876090413120) (lf 5973286983) (lf 5973286983)) (node (lf 7584145481) (lf 1130534359494672422) (lf 7584145481) (lf 7584145481))) (node (node (lf 1155085) (lf 900805696709787676) (lf 7969849215037097885734) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 8486403079600620503068) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5302214727) (lf 116561923440716) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107185) (lf 8781280757807751200776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 918844284475113544) (lf 7969885257028256448574) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 8265060173910305767468) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348821) (lf 15435874390) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105565) (lf 7969849198544423469064) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230805) (lf 15033171979) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 1116992771199778870) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 1130525561388253192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 7010555458514021908492) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3506539) (lf 7010510430214329516058) (lf 1335443)) (node (lf 102816082665643) (lf 14227767320) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 136352327729216) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030211084331) (lf 1130507971886301232) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046286980976582794) (lf 954857688062918700) (lf 972878685991010346) (lf 7527046286980976582794)) (node (lf 1499315) (lf 9150539909450900865052) (lf 1499315) (lf 1499315)) (node (lf 62128917192777) (lf 9150611993433217990732) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 7305586267904576503816) (lf 811091) (lf 811091))) (node (node (lf 17044108140563) (lf 954875280517398604) (lf 1071975465952673872) (lf 17044108140563)) (node (lf 4362575931) (lf 11543429164) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769417) (lf 16107044954) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935))) (node (node (lf 1826975) (lf 15436177510) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 136351656640566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098192) (lf 1130485979774369812) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408193) (lf 5682272796012252938260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 3506553) (lf 972878684917268506) (lf 1155205)) (node (lf 130303739125901) (lf 131948912394264) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813212455107) (lf 9150539933640156676168) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 1130512370872401982) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 100064618561590) (lf 7969876242132420296752) (lf 1433735)) (node (lf 34638307581975) (lf 8855473069064303984668) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 1008922871206723668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 1080980468130512980) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 1080958476085968940) (lf 106115691405487) (lf 106115691405487)) (node (lf 52233044189211) (lf 9150666049822886068324) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 6272568601973985820684) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507292) (lf 10469212184) (lf 123158188507292) (lf 123158188507292)) (node (lf 125907840311429) (lf 102260621885498) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 7010555462912068419604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899151881) (lf 100059182202891) (lf 8781415882289246978086) (lf 4899151881)) (node (lf 11879702699) (lf 7379535384781250838556) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 125357748158536) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 138003608223824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187977) (lf 102263910252602) (lf 972886383511928902) (lf 1187977)) (node (lf 105015642742935) (lf 864785692227010604) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679573217428) (lf 1080980466318524500) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140754200477880) (lf 792708306576998408) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87421711769747) (lf 704523) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 105565330604086) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321693) (lf 138001460928574) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 6494001588452941152268) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 900822184887795736) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 136351925076026) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 1130512368456482842) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 6494001593950499291158) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 8191210135125922136086) (lf 1106053)) (node (lf 3288653833) (lf 13422362648) (lf 3288653833) (lf 3288653833)) (node (lf 5436416069) (lf 1116998268757950528) (lf 5436416069) (lf 5436416069)) (node (lf 843849) (lf 1130507971483648042) (lf 843849) (lf 843849))) (node (node (lf 42334217805837) (lf 1035913685262712860) (lf 891803991053746214) (lf 42334217805837)) (node (lf 106114751766673) (lf 7822338307344378200092) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 13690912844) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990128) (lf 828743704423596040) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980732527781374738436) (lf 109960491647048) (lf 8191327250706466537534) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 16107044950) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018081) (lf 7453367386077380771848) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345229) (lf 1080989263955099748) (lf 14832345229) (lf 14832345229)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 15034212558) (lf 1130488178260787212) (lf 15034212558) (lf 15034212558)) (node (lf 3359031) (lf 101164465651724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3408241) (lf 6494019610548032061466) (lf 1089541)) (node (lf 837764100167843978) (lf 131948912230424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972888033719779464) (lf 8412634141893413404744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 109412288176133265261609034) (lf 96764875636784) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253963) (lf 1080958477897957420) (lf 855785096081817648) (lf 253963)) (node (lf 12550856883) (lf 10469687324) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 1117004865827848268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 8191029983444245594120) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 112159515033676) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 11543461932) (lf 4362575901) (lf 4362575901)) (node (lf 103971162662587912732344344) (lf 8855473106447699329120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 868363) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 8855301948771138011194) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305049) (lf 792714906532446228) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3375485) (lf 7969849208440028119066) (lf 1613957)) (node (lf 1062946280693907596) (lf 16643981336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112163810721930) (lf 13422477384) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177901) (lf 1130534361105285182) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 1035927978913873974) (lf 8191327243009885143088) (lf 1695919)) (node (lf 11437512784544503578662) (lf 9150666010240467468316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400518164) (lf 8486511196778003169364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 7969741112153366380552) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261056275853262856) (lf 14227767307) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015911309487) (lf 131952938975276) (lf 105015911309487) (lf 105015911309487)) (node (lf 50033349713947) (lf 15435907174) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 675616915288408076) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 94563771711512) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1035930175722438714) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789637) (lf 1130507970141470742) (lf 15369789637) (lf 15369789637)) (node (lf 3391821) (lf 999900282278887444) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900799099506311300) (lf 116557561364504) (lf 7969786164642314584102) (lf 900799099506311300)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 1080973869248757832) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436039342) (lf 5460866824533992112136) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 972888582535184458) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 136353669906516) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 855785093397463048) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759242) (lf 131950724382810) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 141300197744825) (lf 8855337975369133785142) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 1130485978969063432) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 7305658327697637818380) (lf 3326235) (lf 3326235))) (node (node (lf 1417349) (lf 954868679756480536) (lf 1417349) (lf 1417349)) (node (lf 8486430125394151096454) (lf 8855337980866691924032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 999883787524096026) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178841) (lf 8191102048734865047574) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 8191246163922941165590) (lf 1597573)) (node (lf 1400875) (lf 116554004594712) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 1008911876761583680) (lf 4899512329) (lf 4899512329)) (node (lf 8121000009) (lf 138000118448170) (lf 8121000009) (lf 8121000009))) (node (node (lf 81000834017453136398098442) (lf 1116978478555529244) (lf 8191327237512327004198) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 918820093004709916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 13690945612) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 8191020976244990836744) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 1035937874518523976) (lf 972885277557784644) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 8412670155297269645356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106505241) (lf 1080989262411497562) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248821441) (lf 891787498379329544) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 15301640203) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 123160269275294) (lf 1130500272888872972) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 7969849200743446724620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 765696604417376282) (lf 1409392645)) (node (lf 11068532865974057410602) (lf 1035951066443415576) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 50032947060803) (lf 9150503904843137646664) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194667) (lf 104465953628222) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187975) (lf 11543863340) (lf 972878686393663536) (lf 1187975)) (node (lf 12550824083) (lf 10469720092) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 136353133035596) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 7010456377123196321800) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279781031942) (lf 13691347020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 123156845821996) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762026697) (lf 136354475212896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260681) (lf 7010429357724455305228) (lf 3260681) (lf 3260681))) (node (node (lf 15100797085) (lf 16107044871) (lf 15100797085) (lf 15100797085)) (node (lf 117111747322053) (lf 8486403096093294919738) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1130512368053829652) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 7453178241490100633620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3473789) (lf 909811792493494298) (lf 319495)) (node (lf 4228259887) (lf 774704904928591900) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 13422510152) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994217999302828) (lf 1130534361507938372) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 104465953325118) (lf 3288473613)) (node (lf 101717107957927) (lf 8855256905078282829868) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785989) (lf 123159530176596) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 828755799051681800) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 125353654517846) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299327646) (lf 837769592020877366) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 104576584816600607743361050) (lf 1117024657037197418) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326229) (lf 828747003226963980) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1116987273641295896) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130525562327777302) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 882786896194338836) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 126452897726488) (lf 891813892429758502) (lf 106507)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097464460) (lf 131954818023496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 6272523563778688778248) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 954868683447631936) (lf 130854232637520) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 900814489514475564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470487) (lf 737366) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056379) (lf 101164197216264) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 1106010) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559289) (lf 9150503894947532996662) (lf 17248559289) (lf 17248559289)) (node (lf 14832803997) (lf 1130500272620437512) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845))) (node (node (lf 125355869618308) (lf 1080969471201902616) (lf 125355869618308) (lf 125355869618308)) (node (lf 1646665) (lf 8486421113790339317824) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 1130500274633703462) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391835) (lf 7010555464011580047382) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 891813891356016662) (lf 548869)) (node (lf 127005875298467) (lf 109957203165208) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 8412670166292385923136) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040457) (lf 1130514568285077542) (lf 6913040457) (lf 6913040457))) (node (node (lf 1269899) (lf 1138712) (lf 1071957877524906022) (lf 1269899)) (node (lf 7583703085) (lf 900805693421453340) (lf 7583703085) (lf 7583703085)) (node (lf 5436465223) (lf 954875278302806092) (lf 5436465223) (lf 5436465223)) (node (lf 7584194609) (lf 7453115184498247565320) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161207443) (lf 12885426187) (lf 7969876249829001691198) (lf 14161207443)) (node (lf 136352328261814) (lf 109962706092076) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511432038939215151126) (lf 1080989262411497558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 7305766411889671651336) (lf 2056429) (lf 2056429))) (node (node (lf 10537361549) (lf 123154631311456) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 116560447045686) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034719) (lf 1130514566271811592) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309867) (lf 7969759128750899150860) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3539301) (lf 8781650060673777647638) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 116555346771992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 12885770304) (lf 119310502125765) (lf 119310502125765)) (node (lf 925769) (lf 101166881923120) (lf 925769) (lf 925769))) (node (node (lf 6346382602072256233604) (lf 864785695783780396) (lf 882806693443436586) (lf 6346382602072256233604)) (node (lf 1080969475564863632) (lf 8412670146501176623132) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750395977) (lf 123158993305676) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 828744803935240200) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 1117002667811340360) (lf 972888576092667978) (lf 14295408773)) (node (lf 1126004372998013082) (lf 1008900880974135340) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426865737) (lf 136347495776346) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 8191264170624869285896) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 1117019160754192486) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 12214681654) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 137998105182220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 8191264172823892541452) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122437) (lf 3408249) (lf 882806692369694746) (lf 1122437)) (node (lf 130304007577771) (lf 15301640216) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 8412670170690432434248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 138003608961118) (lf 7584194637) (lf 7584194637))) (node (node (lf 1433739) (lf 954863185621057590) (lf 855780691592855600) (lf 1433739)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 116562394103954) (lf 1080980466318360660) (lf 116562394103954) (lf 116562394103954)) (node (lf 991349) (lf 6272640657369000624136) (lf 991349) (lf 991349))) (node (node (lf 819742003734659206) (lf 1035944471588290644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 1035922479409578028) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136354006204616) (lf 1080989262411546724) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 8191020978444014092300) (lf 3260685) (lf 3260685))) (node (node (lf 15101075601) (lf 16643981323) (lf 15101075601) (lf 15101075601)) (node (lf 125907571875973) (lf 112162668904506) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 136348770959367) (lf 7010528451209908797478) (lf 1630343)) (node (lf 4228243495) (lf 8855256896282189807644) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114947084) (lf 1026930673317609544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143398363182) (lf 138002265931850) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9731940489) (lf 900822189384204346) (lf 999906881764573252) (lf 9731940489)) (node (lf 135802102669479) (lf 9150422824656682041388) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1035944469642133588) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 828759097586614280) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 131950724382806) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356260913) (lf 102266795671606) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241869853) (lf 137999850315814) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 7969687071156861091852) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 1035927976698888216) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1080966172667363386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 138001058578458) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 6125012669280108625942) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 1071957876451164182) (lf 548883)) (node (lf 1035927981061849222) (lf 109958276907032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1080969471202082880) (lf 48933166964745) (lf 48933166964745)) (node (lf 925799) (lf 1130500274902138922) (lf 925799) (lf 925799))) (node (node (lf 42333143965709) (lf 918820095219302428) (lf 8191210143922015158310) (lf 42333143965709)) (node (lf 106114751783085) (lf 8855337961075482624028) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 112156226535500) (lf 6375989323) (lf 6375989323)) (node (lf 141303419363505) (lf 5534689829625983565832) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 954873077803057163) (lf 8191246185913173721150) (lf 1220629)) (node (lf 33539064422427) (lf 8412634126500250615852) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106603593) (lf 131948912394326) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941725) (lf 8191210127429340741640) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 15033524320) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 12214517814) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 1130534357481406472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522861) (lf 7453277316283856453644) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3285391) (lf 7305658335394219212826) (lf 1597587)) (node (lf 102815948431523) (lf 6040502296) (lf 102815948431523) (lf 102815948431523)) (node (lf 118760746303684) (lf 7822338331533634011208) (lf 118760746303684) (lf 118760746303684)) (node (lf 61030076801099) (lf 1130511270421233712) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046286980775231620) (lf 954857688331354156) (lf 999900283755282474) (lf 7527046286980775231620)) (node (lf 1532083) (lf 116558702215196) (lf 1532083) (lf 1532083)) (node (lf 101553310987325458780586000) (lf 125358016593996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 7453160220494521352200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 30238247673875) (lf 112159514902604) (lf 8781650096957661364312) (lf 30238247673875)) (node (lf 4094124077) (lf 1008900880974168108) (lf 4094124077) (lf 4094124077)) (node (lf 53332287234073) (lf 16643981402) (lf 53332287234073) (lf 53332287234073)) (node (lf 3482023) (lf 8781650052977196253192) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 131950724382826) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 7379562422871689527354) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321437) (lf 1130488178797658132) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 6124994653782087483412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 999900282681540634) (lf 13221601413)) (node (lf 11879686285) (lf 868376) (lf 11879686285) (lf 11879686285)) (node (lf 927853687049044106) (lf 116561655005256) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1130514569895690302) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 100064886997046) (lf 7969885249331675054128) (lf 1695879)) (node (lf 65425170161703) (lf 126454307012636) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 116555346821204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945329673) (lf 1117009264881107028) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 1116987273641803820) (lf 106115691405471) (lf 106115691405471)) (node (lf 51133398212635) (lf 131956697071716) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 828744804203675660) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880251736208) (lf 864785690750451736) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125908377182341) (lf 1080966172667199546) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 792716006044074006) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 7969786154746709934100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79791760533807327459983364) (lf 105562444922904) (lf 828759099599880230) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 8855473093253559795784) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436235982) (lf 138004682096720) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456905) (lf 1035930177937129530) (lf 999907981276201030) (lf 11879456905)) (node (lf 135802505322663) (lf 8412580083304722071596) (lf 135802505322663) (lf 135802505322663)) (node (lf 972894631594852500) (lf 14227947604) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058410315055288) (lf 7969786148149640167432) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008792731) (lf 1138774) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223011888) (lf 7527172402059630149686) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820749) (lf 138002266234954) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 828753600296828940) (lf 3195163) (lf 3195163))) (node (node (lf 1417379) (lf 102260621656088) (lf 1417379) (lf 1417379)) (node (lf 127007486189767) (lf 7822320312737077985344) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 1130514567479771162) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408215) (lf 828753600967917590) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 8781505945485701529622) (lf 1138821)) (node (lf 401447) (lf 954875276826345496) (lf 401447) (lf 401447)) (node (lf 44535120437257) (lf 12885639232) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098341) (lf 1130511270018580522) (lf 8121098341) (lf 8121098341))) (node (node (lf 80999653353768227677749252) (lf 85771235967004) (lf 8191246172719034187814) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 918820091930968092) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449862223) (lf 1008918473160212556) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 7010429355525432049672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981044251920580612) (lf 1008916276754251848) (lf 8781623061066245931070) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 112161729380396) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 16643981398) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 882780299124572168) (lf 17249018049) (lf 17249018049))) (node (node (lf 990878240020267148) (lf 1080989264223535204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 123157516910646) (lf 14161600707) (lf 14161600707)) (node (lf 123160269275294) (lf 1130494775330652172) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408183) (lf 972878683977744396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3457393) (lf 828755800259641370) (lf 872488965)) (node (lf 837765199679471754) (lf 136347495612440) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118760746303624) (lf 8486421118188385828936) (lf 118760746303624) (lf 118760746303624)) (node (lf 109412288176133265261609002) (lf 138000521101360) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647179) (lf 1116987274916986924) (lf 882806693846089776) (lf 647179)) (node (lf 12282388643) (lf 1008892084881145884) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 13691076684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023603) (lf 8781325793804024987656) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1117004867103031372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 1008900881645305900) (lf 4094009373) (lf 4094009373)) (node (lf 103972048137830297449857048) (lf 126458870415456) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 1138794) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 9150449853951027707962) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821465) (lf 1130500273425743892) (lf 17248821465) (lf 17248821465)) (node (lf 3178821) (lf 7010438369321756573716) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3391869) (lf 8191210137324945391642) (lf 1105927)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 113263322349706) (lf 1008916274136957000) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676941) (lf 1130512371275055172) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581133446) (lf 1035927979182309430) (lf 8781623053369664536624) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 131951865233436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510599237843) (lf 1008922871877861460) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 8191102041038283653128) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056275853246472) (lf 9060434006) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911309471) (lf 136350985551916) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608357357961290) (lf 9150666050922397696102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773))) (node (node (lf 2886000675) (lf 1008900880973791256) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 102261695660090) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 7969849205141493235732) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 9060401176) (lf 8191147093527231856678) (lf 900799099506311300)) (node (lf 12819226795) (lf 102265050841116) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097464516) (lf 1117002666804592712) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317645164718) (lf 5534653800828964536328) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812111379) (lf 12483354682) (lf 999910180299456586) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 126450683035734) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 882806691161735176) (lf 1007723) (lf 1007723))) (node (node (lf 837755303000948874) (lf 136348502523994) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953575601) (lf 9150485880549023481910) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 1130488177992351752) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 7453232280287582666764) (lf 3375389) (lf 3375389))) (node (node (lf 1876141) (lf 105558888153112) (lf 1876141) (lf 1876141)) (node (lf 1035937878814244998) (lf 9150485886046581620800) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720846534) (lf 1130525562596212762) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227993) (lf 828755799991205910) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 909809593470238742) (lf 1138823)) (node (lf 58827831877675) (lf 116554273030168) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973352521) (lf 123158187999296) (lf 5973352521) (lf 5973352521)) (node (lf 991333) (lf 1130522265135022122) (lf 991333) (lf 991333))) (node (node (lf 112710479126669) (lf 1116978478823964700) (lf 828759099868315690) (lf 112710479126669)) (node (lf 1080969475564880044) (lf 8855355975473992138780) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966972615) (lf 8412724216084984234060) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 5682272789415183171592) (lf 958547) (lf 958547))) (node (node (lf 14295408787) (lf 1035937874786959432) (lf 8781560015069509140550) (lf 14295408787)) (node (lf 94905178115550791936065562) (lf 954857686116761644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882073) (lf 15301640282) (lf 66526426882073) (lf 66526426882073)) (node (lf 1157561459784024256) (lf 7969885227341442498568) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6375596059) (lf 15301959780) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1035927976967716918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14966964382) (lf 138001058463756) (lf 14966964382) (lf 14966964382)) (node (lf 3391803) (lf 7453367388276404027404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 7969759136447480545306) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1080987063388209176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 58829979623499) (lf 112163608428616) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 138001461477438) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 837769595577647158) (lf 999900284157935664) (lf 1302673)) (node (lf 1515699) (lf 8412724189696705167388) (lf 1515699) (lf 1515699)) (node (lf 5704933443) (lf 116554273046612) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 7305604282303086018568) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 116557292945492) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244511) (lf 1026915280154820652) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904298930377) (lf 1035953265735155812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 15101075615) (lf 16107044875) (lf 15101075615) (lf 15101075615)) (node (lf 125907840344261) (lf 8855337977568157040698) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 1130514567077117972) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 6272640663966070390804) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3506557) (lf 7969903251635556663322) (lf 581639)) (node (lf 7449485359) (lf 8855211860285916020764) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 8855446071655795523656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130514570432561222) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 972881985465417790) (lf 5435957261)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785941) (lf 1026937270387376212) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 7010528434717234380808) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029725442067) (lf 126452897726550) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299262110) (lf 837769592289312822) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810525) (lf 16107044970) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7010456379322219577356) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 11543085080) (lf 1400995) (lf 1400995)) (node (lf 56630687899719) (lf 125356808634426) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 1130534358420930582) (lf 7449927719) (lf 7449927719)) (node (lf 3342673) (lf 891794095449096212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 126453166161944) (lf 909828290939273254) (lf 221195)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 136352864600136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211025) (lf 6493884492663606050824) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 105562445135936) (lf 999917876880851032) (lf 12013707411)) (node (lf 12953526455) (lf 8265042159511796252716) (lf 12953526455) (lf 12953526455)) (node (lf 65427317907527) (lf 1026943867054456918) (lf 65427317907527) (lf 65427317907527)) (node (lf 892989) (lf 972878683709308936) (lf 892989) (lf 892989))) (node (node (lf 33537051025429) (lf 737291) (lf 33537051025429) (lf 33537051025429)) (node (lf 17248559281) (lf 112162400469046) (lf 17248559281) (lf 17248559281)) (node (lf 14832738461) (lf 138001058430984) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7231889365801174908940) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 12885426200) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9150503900445091135552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 138001058676774) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440987) (lf 7969786155846221561878) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548871) (lf 3244383) (lf 101165136740374) (lf 548871)) (node (lf 127005875364007) (lf 1008916274136809496) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 8855392024062220468288) (lf 5436416071) (lf 5436416071)) (node (lf 843877) (lf 137999850012710) (lf 843877) (lf 843877))) (node (node (lf 1400971) (lf 819740903148535836) (lf 7305766428382346068006) (lf 1400971)) (node (lf 62126769446957) (lf 8265042150715703230492) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 8855392030659290234956) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 630578719991365640) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013756563) (lf 918844284206678088) (lf 8781532989073698357310) (lf 12013756563)) (node (lf 1531963) (lf 7822338316140471222316) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 1117018059967332438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056413) (lf 7453340364479616499720) (lf 2056413) (lf 2056413))) (node (node (lf 14832345243) (lf 1117015862219309152) (lf 14832345243) (lf 14832345243)) (node (lf 5033746499) (lf 100061598629942) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 137997836746760) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391789) (lf 8191120057635816423436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3441003) (lf 6272640667264605274138) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1080980466318344216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 9150666030031676768320) (lf 110514274869385) (lf 110514274869385)) (node (lf 991305) (lf 138001058758704) (lf 991305) (lf 991305))) (node (node (lf 7526974222789667537028) (lf 900814492534374444) (lf 891813892698193962) (lf 7526974222789667537028)) (node (lf 1466419) (lf 954848890023739420) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1026932872340865100) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007715) (lf 7010438362724686807048) (lf 1007715) (lf 1007715))) (node (node (lf 954848892909928580) (lf 1117002668079775816) (lf 8191327257303536304202) (lf 954848892909928580)) (node (lf 1126002723126591642) (lf 1080958476085805100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 48933972287513) (lf 868442) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 972852292208951304) (lf 3252619) (lf 3252619))) (node (node (lf 1302679) (lf 15436144742) (lf 1302679) (lf 1302679)) (node (lf 55531042086981) (lf 9150666024534118629430) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 1130525561656688652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 8781559983183671934988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 909828290133966874) (lf 13221568645)) (node (lf 11611234445) (lf 1080990361923141656) (lf 11611234445) (lf 11611234445)) (node (lf 99740291233317385855918090) (lf 8486457146985404858440) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 138004682702958) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695883) (lf 954863185889493046) (lf 7969849220534656024624) (lf 1695883)) (node (lf 34638307680295) (lf 125354795368476) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1117009263874195540) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 6494001586253917896712) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 116557561544788) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732412989545260630046) (lf 8855473077860397006892) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136354476007624) (lf 1117018059967381604) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 8781316788803793485836) (lf 3326221) (lf 3326221))) (node (node (lf 105563720745104) (lf 16644137080) (lf 105563720745104) (lf 105563720745104)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 747680009770287126) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 7969741118750436147220) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 94567328481304) (lf 7305676356389798494246) (lf 1122313)) (node (lf 7449468967) (lf 100066027552796) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 8855464086054305038408) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 1130525565817438282) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187981) (lf 918836587893719098) (lf 1071964475802632260) (lf 1187981)) (node (lf 135802102669463) (lf 102266124582956) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 8855473099850629562452) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956054201) (lf 7010555456314998652936) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590957989897477251082) (lf 136348502523990) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047702576) (lf 7379562420672666271798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 138000118751274) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 8191048000041778364428) (lf 3490073) (lf 3490073))) (node (node (lf 15235080355) (lf 1116992771199516696) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 12483117114) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1130507970409906202) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 7010456384819777716246) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 7305766419586253045782) (lf 548899)) (node (lf 1035927981531652230) (lf 1080973869248479256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4899528713) (lf 12885606464) (lf 4899528713) (lf 4899528713)) (node (lf 8121016393) (lf 101166479220778) (lf 8121016393) (lf 8121016393))) (node (node (lf 42334217707533) (lf 85770967367708) (lf 8781505954281794551846) (lf 42334217707533)) (node (lf 132503030849709) (lf 9150485866255372320796) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 1008918473160179788) (lf 7449731147) (lf 7449731147)) (node (lf 140753663541484) (lf 6124985639985762959368) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190542357) (lf 109960223178824) (lf 972881979022901310) (lf 46731190542357)) (node (lf 34638576115755) (lf 918828889097732140) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882133) (lf 868438) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754267504860) (lf 8781505937789120135176) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10537312397) (lf 1035953267949748324) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 12214550582) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 1130484879725854732) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178801) (lf 882806691430170636) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3309935) (lf 7453232287984164061210) (lf 1597603)) (node (lf 783720904639398026) (lf 123151745466392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972888033719779464) (lf 918844280918343752) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076801067) (lf 1130512369932877872) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 139275) (lf 94567328858156) (lf 7453340383171314171946) (lf 139275)) (node (lf 1466531) (lf 1008892084881113116) (lf 1466531) (lf 1466531)) (node (lf 101553901283135817486237712) (lf 8855473095452583051340) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 675614716265152520) (lf 2056439) (lf 2056439))) (node (node (lf 30238650343447) (lf 1008918476045942860) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 94565114265644) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769369) (lf 8855464099248444571744) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 136348770959466) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 7822284280641524072506) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321433) (lf 1130494775867523092) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 6272568606372032331796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 3187075) (lf 7305766421785276301338) (lf 1220741)) (node (lf 15906250925) (lf 1117024657037197336) (lf 15906250925) (lf 15906250925)) (node (lf 927853687049044106) (lf 1008916274136924232) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 138001460625470) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433759) (lf 1008906381418037302) (lf 7969903263730184568880) (lf 1433759)) (node (lf 65425170161687) (lf 1080949679992946716) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974708232082422267924) (lf 14227816532) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056275853262868) (lf 1117009265149542484) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372719) (lf 11543593004) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909905947) (lf 136354743648356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 7231799293808627335180) (lf 3260687) (lf 3260687))) (node (node (lf 123158188507280) (lf 900814488306286616) (lf 123158188507280) (lf 123158188507280)) (node (lf 8412670172896167502018) (lf 1116994970223034426) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418382426180) (lf 1130500273559961622) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293515) (lf 855785094202769428) (lf 3293515) (lf 3293515)))) (node (node (node (lf 110510650499205) (lf 109960223064088) (lf 7010555472807673069606) (lf 110510650499205)) (node (lf 12819243183) (lf 837755299711893532) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871693) (lf 9150620998433449492552) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235950) (lf 1130525566756962392) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1450129) (lf 102263910383674) (lf 1071965575314260038) (lf 1450129)) (node (lf 135801968320663) (lf 8855301941074556616748) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 9150666041026793046100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708208312) (lf 8191147077034557440008) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 102814874558611) (lf 123154631229530) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 900819986804178998) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820701) (lf 1130480481410842632) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 7010510422517748121612) (lf 3244315) (lf 3244315))) (node (node (lf 15369347235) (lf 12482723864) (lf 15369347235) (lf 15369347235)) (node (lf 127007486173379) (lf 900825484362317888) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 137999044706330) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 7010510428015306260502) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7453367393773962166294) (lf 1204357)) (node (lf 319497) (lf 1026932871938015256) (lf 319497) (lf 319497)) (node (lf 5973286981) (lf 8412724209487914467392) (lf 5973286981) (lf 5973286981)) (node (lf 7584129097) (lf 1130512369530224682) (lf 7584129097) (lf 7584129097))) (node (node (lf 81000833945388945089052676) (lf 1080949681536499740) (lf 8781541983078813581350) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 8265060165114212745244) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893198023) (lf 112157300310092) (lf 13893198023) (lf 13893198023)) (node (lf 140753663541424) (lf 7305577260705321746440) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10182981046451145187332) (lf 1026930675263766600) (lf 891820483728162884) (lf 10182981046451145187332)) (node (lf 94905178124558541550665770) (lf 954857684774584364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348761) (lf 1117015860944044122) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952545) (lf 7969876220142187741192) (lf 17248952545) (lf 17248952545))) (node (node (lf 1302559) (lf 1117018060974129252) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 15034212510) (lf 1130496974353940492) (lf 15034212510) (lf 15034212510)) (node (lf 3424567) (lf 999900281742016524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7010528444612839030810) (lf 1409359877)) (node (lf 1417261) (lf 704536) (lf 1417261) (lf 1417261)) (node (lf 118760746287240) (lf 918844282260521032) (lf 118760746287240) (lf 118760746287240)) (node (lf 109412288167125515646877738) (lf 1130525564072607792) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81605370723245044590002182) (lf 11543830572) (lf 891813893100847152) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1080949679992815644) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9150666036628746534988) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6272586614173472079880) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 13691314252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 15033253984) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 1117024658043895920) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 105565599039546) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942040) (lf 138001058529300) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 7969669061156398088212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3416479) (lf 7453367395972985421850) (lf 73735)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1080973869248626760) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1130522266879852612) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 100064887128118) (lf 882809992917844030) (lf 1187857)) (node (lf 11437512780695877238806) (lf 136349911810076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311307530437) (lf 8855446078252865290324) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 8781397851398063046664) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 123154362794070) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 7379535399074901999670) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 104576584825608357357961242) (lf 131956831289446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 3422904355) (lf 1026915279751708696) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 1080966172667232314) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129757741859012) (lf 1130514567211335702) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178833) (lf 8781505944386189901844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576452) (lf 123154362794008) (lf 855785095410728998) (lf 109960827576452)) (node (lf 16040452267) (lf 7379562406379015110684) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 13422641224) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407076245678) (lf 5682227753418909384712) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 12482723851) (lf 118759604551760) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 7822320301741961707564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 7114276950) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 891813890416492552) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 136348770959450) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744817) (lf 109963377180726) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304989) (lf 1130494775062216712) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 7969741114352389636108) (lf 3440925) (lf 3440925))) (node (node (lf 15369347205) (lf 1008911876090232856) (lf 15369347205) (lf 15369347205)) (node (lf 1035941177416278150) (lf 109964048269376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846502) (lf 1130534358689366042) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342681) (lf 7453250300183650320406) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 8191264178321450680342) (lf 1204359)) (node (lf 58827831894059) (lf 1008922871206674456) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852041) (lf 125357211287616) (lf 48933703852041) (lf 48933703852041)) (node (lf 827465) (lf 1130525563669954602) (lf 827465) (lf 827465))) (node (node (lf 112710479093893) (lf 10469212171) (lf 7010555475006696325162) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 112160655638556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714439) (lf 1008918473831350348) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 6124994647185017716744) (lf 1007735) (lf 1007735))) (node (node (lf 10537312389) (lf 109960223342664) (lf 972886377069412422) (lf 10537312389)) (node (lf 105015911211163) (lf 8855392013067104190508) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 126450951569498) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 8191246156226359771144) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 126453166194790) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8855473083357955145782) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 7969885229540465754124) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 8191120065332397817882) (lf 4630683653)) (node (lf 11068532865974057410572) (lf 1117015860944044056) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 58829979639883) (lf 954873077937373256) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 138001998348358) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1071957878195994672) (lf 1433745)) (node (lf 1466517) (lf 1008892085552283676) (lf 1466517) (lf 1466517)) (node (lf 6107619411) (lf 1008922871206690900) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7453178234893030866952) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 116557561413716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148527) (lf 8855464070661142249516) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454554312) (lf 8855473108646722584676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765))) (node (node (lf 12953297041) (lf 16107266160) (lf 12953297041) (lf 12953297041)) (node (lf 112713432342661) (lf 9150485882748046737466) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 137998642053140) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3539325) (lf 1071941381092147226) (lf 1122439)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 138001997496390) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 12214919222) (lf 999903583229689918) (lf 3288473609)) (node (lf 105015777091735) (lf 7084387488397454164012) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 8855464092651374805076) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7305676339897124077576) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 126450683002891) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 8486340043499488362550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321755) (lf 16643981418) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 7231817308207136849932) (lf 3211543) (lf 3211543))) (node (node (lf 1466531) (lf 900819985864507416) (lf 1466531) (lf 1466531)) (node (lf 56630687883331) (lf 1035930175990972474) (lf 56630687883331) (lf 56630687883331)) (node (lf 6912794663) (lf 1130494776270176282) (lf 6912794663) (lf 6912794663)) (node (lf 3375445) (lf 7969885233938512265236) (lf 3375445) (lf 3375445)))) (node (node (node (lf 352267) (lf 9329000472) (lf 101166210482214) (lf 352267)) (node (lf 1450033) (lf 105563585773596) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 954875277229064268) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210993) (lf 7010393326728413020168) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 1035933476740448320) (lf 1071978769453793374) (lf 14161191059)) (node (lf 16711622839) (lf 8486403088396713525292) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 1080987063388209238) (lf 52232641372183) (lf 52232641372183)) (node (lf 761917) (lf 999900281473581064) (lf 761917) (lf 761917))) (node (node (lf 10478164998020038606868) (lf 1138778) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231119024) (lf 954863182332723254) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008927826794610844) (lf 1130507969201946632) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 7305676342096147333132) (lf 3260711) (lf 3260711))) (node (node (lf 3691372583) (lf 918844280247222296) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 112163071557696) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1130507971215212582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 8191147084731138834454) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p39651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec91552ad81ca01c2955c4891c0d4aa602c80b70f1e04ea950c0f101ee4a82953c4ff0b3a3822952c0e3016d4a8e430879aa543485c6ef529f81a20d8294ecc891cbd491e04092471bc202dc3a587230eda05942a8929b8b3a387a94cc17902c94a5e021918ea52b1bec35d86af0352482417b8360a52738142f28e5ca52321443a0528f9bbe37b42f28c891bd5452e0718e0690731ab4380914b10714a3672f835b1cd54a2e02580a4a51321443c152878e92213c39f5285809a02a2941c08300820292940c6fb17c549fe030807324fb1c1c93dc0410086065293cc48f0926397293bc7c50e5702dc3958752a4eb1c9c939c74d016d49c605b83e30e9a49be42087c0a4db016c02e8e02a4d712642ce4be1843a2f82934c38709fe0f9a933d1e504ea49960158234a4c7123c24992419c6232247175203810a480a6cecc891cc10a2e145922d241e49046ce8e10a4c31d8409a525f8912386a92cc0f101ee485c6f04d9da4b2391c1459241245a497c6ce47918f2202da92bd2570912361a92fc23924b5497627f8e3ea4b71c1438186951c861a045a95259a482389a92ac04300e1490613c806305ba47b2145c27900c6076c92081a905151c7e38f80b6a49321043b0523f80c601c23c7c76110821d3238fc74f231604d2145c27901ce012c041923f00c6391c37d835d06c203541b182eb2466492411b924d24aa389c12e848100c601c46e8805924b2037c05b87490e3e1e3c14586811c85496602c848124af09749258d87016e1a043c8c75105161ca43c852559ba206646f25253a4a237d40d08dc4a4a306640ce8ddaa49f18c46eb524d80fa01fc6f0524b81c6037c6c352498d7647fc16152479bc206646e551ff8106063c8ff475d909e1d72922c0b72403480439a524389fe04ea920c2dd04111dc64168770a47f1bec0f18234a47b17641f3523b8df60dbc91cc2dd06b148de0cc8134a46b084c7055233830a4872918d21f245948be428876ca45b1c1437d82532457021c13a922983ba08d2913c84f0f794896242805d033a02dc3a4874d0e3e1c9c3eb87c1095a160c1f052238eda4886428874aa43f06a437d826f06ea0d7290ec6fb243702140b951f98d761abc030806305ee47e290cc0bd0535485e0d791e4a42b03e409f52138eba213c39a5209a4120bf437d921183520d72904c6fb241147de42887569c8f1bec0d492111c8e0bf48fc8361017e47da908c1a90df60d7405f80cb23ef09e41378e0b23ee38e2907c6fb241b021c906518181124602901c6fb2405483613a8230a4171bec16f920986e20d62903c017005607ea902c085240704040bb5201909e1d228ffc049014947f6248848d23f7398c6448e68a3f31bec06480cb06c147de1098d8d23eb011403851f3817a47c605f8360a3df018c13c91ed83b608228f5c2ff0dd547a60318279106b076c105472d8e5a20d28f3c0eb00e1479637d91e3810a05da1adc49d0b390d661ad80cf06b1478637d827d0cee477e068835ca3bb0eec3ccc57909d11cc6398879883cf07940f386c2a3b714ec37446e1899a1f9c370872f8e5e212a8ecc56b0b4d1ea63d48368a3af027423f51d582be05fa8dad1b50f351b4e36983dd0a05474e15582c2a3a31b6c17f86eca39f1b6c38a83010dd9473638886e8a397461401847338e661ea28e4c5a70d9212e440987e30999471e0ee804b03f50b561b482d5238b1ea43c9c8610f25470e069859aa3831b1437047f982660b523bbc7770fc721243f147758ff221843ba51bf820e1b0a3b3c72f0ecd46f6035851b1d6146ee02781fa8f43200440b87a0a3731f7c8dbc8610ff146d64308842a36703bc14d51b18fbe1fae43087eaa35f0a6414880d4a35b07ac13b822ea3571b5c28b91a9826614128d3c273045d469629c87130dd1468e4238849102546862eb870d09d1467e00b802d07a146760ef81dd064d466e1918327010e077413a822ea333017c0768070889b0e4c2264c898112125c1c984549907322430e8c82a32b465479384071e39465e38986f0a32b10742058f1a864f1bec1935193893a06d42ca5191818203440e4518f80be03ac039518d8f86462e4168762a313031c0668030a30f1c0440f884910b146160ef81e10d85460e032849707e1460624c8454a2ff019437486d907f145f607581a7038d45ee25080d4a2f303fc26251778aea11ea8bac1ab0b2945ce38a86f0a2e31b64377516f81d6069c0e4516d81d645ae02f8070885703ac02f842b00e520164278804a2d303e409341d18aea11fa0e5c1d1017a072a8b3c53d0de1459637d8be6a2c7017c0768074a2c303bc1bc82a2a2bf12b48aec7bd109e1f5a226c089092e11322cbcd850aa2362a2c9c59701a2164a8adc70106ce215442b87aaa2b307e40f88030a2af1b4429786e0a2ab1ae48a9c57d0e1d45462b186f7087a18fc8a7c555229b1c043fc914b90c2214a40ec8571039452611d91478e021e2c41b885aa28b19648a1c5750e1d450637b8563087a156a89fc55f0aad44f636286cf0a3a1b8289dc10902e144e635e86b30bf617d413d820899af44e466b850f19fd44e628a8521198944de36286d10dc1301e6038331163d44d6199833515dd29ee53d833114b944ce26084c300610c5e37c82a906720cac18b51318abe1bdc2c184bf0aa944be14386470475) (ReplayFast.packedGroup 6 0x48f606880cf0192030c7268c8908aa392c017838109fe48f4108534389fe2f429a0c2c523db033c06491eca67f100c1f1533d8bb2082a99dc3450cf20d8c1515339892a47f299bc82d0f494b36246848709224b32986ce2b0596373a3b7c0f7033201fc18982cb02c64c34924876ea443004405b92210e414cd607c82c28f0b202c3c253338df63834998c08724514cbe1388676a6534ca46fb532d83ba4be2995c061036a0502994c3131c411ee642087b8a64f0c4c1a353258f4e1f12991c0830df6090c1185287a50e02da990c74b016d488e18980b72446058a98fc2710d1d4c763ab8110a63738341898e2aa4731bec91c5319810e4baa98bcdf106d94c56074829aa6270ecc8ac52f98df6021c97c531180ae036404a806d261f1ce43a1530d81ee04d2985c55f097e160c2ab530381de4c0a984c6fb260d4b7603192dca60f06bc982c26f06b94c0e0d291e5003e00ac90180850d761abc90f82fb04da082c06a92ff05454c0603f8222a5ff19a497ec7030e0a1a3a96bc3310fc30a0c1b641738e5602143d486bb0d6e1c1437d8be7034a05cc8f281830056005c16192d705fe30945268d5f065601ac63b92fd169e07ec141836d0f56215c3f085d70d8a349c1cf83c119da12ec2b0852909954bf60fa861d1a914bee136829aa5f309ac11a52eb8df64baa3cec8570f394bde02f804323cd4bd617e82f4a5e71f74972c7a70e8d36b6074824d05351cae39592e51b594a2e04180e9049a4a2a395cde50e564bbe6ba92ed808a45b2395d2ed0f521cac5264df1908e1eb2395c057021a1c1c0a3806b00d205346e28df105be069c1718de71bbe09941098de301de073c0e385af032a37d46f78083049a012c0d18487054a0a6c054867904d6115c257924d0e561f72976c10d25ae1ea2975c1e304e608d2973c4031bd14b5e35d92d185fa0b0a6dbc26d041136ae380884510ae21523d4cba525ce1ea44d892cf25a21c1496b8dad240606948f292331b5600ac6c782cb1b6e36bc1bc820904e636d49768db0a5af1ea44da89b1259e4b4437d92eb240606948f2923302e600ac00b81bf00e2293497783791afa051c96b52efa5de35cc10c8dcea5e3094c0fd52ef8e0a051c1658d6f1af635dc10482731af24bb61298239169d4bae5268d0f25d604cc0d38dc4a5d729344d881431a1e04cc6e252e98812480605b920100d94b9e37d92e525c3021497052e585823792971c0bd01924952370c6c5097614a42b086e08e5f1cbc3f352dd84da47b28d1d1a30b4d4b0e37d836f06b1494e35d92528e531ca46fd47fb90ae1fea3d4d2dd184a26d49618a4d25c60dc496c8db90f52051c0228d7ea5c74b8c1b88de6a5c71bec970c0fb030605d2961c6bb258638f296fc28906cd4b765d286fb06c60d6496c8a4d10c304cc68747a9828e45b46bf479b8f3621843d448479092211a96dc751016d4b666f392031ba54b5e6e892d5a4063792969c8570fc14b0e16192c31bc94b3e1b192cf22c94b4637d92d097cb1a045f252d197624b3e5d2833918491cce1b387330f354b3694e8e4ca58f021437d92c6a597077411952c9835e0d82963c233046200ac06791e4a58306949195203835a480a92dc0850df6496a92ec0850df600d401b8d9f1b72496e07d818902e947fe07391fe8eaf1d5c4288736a4a74b0c161520b9bc218c46f651f9a3f2391c905827f24b547e6905827f04fa47e46fe8213258235f22cbc5971ae947e637d827d03520d8490591f9241e0bac92e866f0cee082c33c8481094200ac90b924d24a61bec1b082eb06ba0d8c6e880591c22390c12b80e30f21497613f85f1257a3744722925d16554af6381870509424afa92cc25704b237e2921c0591c3e385c92c81a12485482e13f920b257a1ca2962c6fb03660b7c1b0528381ca4a0a961c0fb242d4b06022805f0e061c1403880c1257f1a64339520ba4164af613e9208a57319bc33b867909021e42905c723032e482c02f92b923ca4aee00b91e6a573065c8b6927d06e203ac0e3520b969e1c8c723920f2416482406280d32572084c6bc52b98c62084c0cb8d731b0a066422a8d75005a4792391c27f0e451e064278780a56f017c06091f4a4cf38646448e168e471ca47239267035248241b880bf038e1c8c244848f09261c9e94e8e648e471bec1b88359058a482413a80d3018a016c12e872308721154925802d242e493405b874d0e4e1df41098d7924564ad60ea85e504051c8e39182131b09491e420877c8e4705e437d837106b20b14904827501a606a4905825d0102491c919924b042635cc6ba80f700b602dc3a582130e4635d42ce876d0b2e0592923c08102f206a402d825d254202dc3a5874d0e461c9c3c18761256a372c92c924703064aca95ac08104ba07543188213044a08e46b752b39b9636c46bc92b1828e04d2950c0df01b635ba933c05f03520dc407581c700e249f400b91e48e73210439c522b9b0a32246c14729a4160a2c915914b1c8e1c143818dc90e52065c0cc8ddf241202148f2923301a609d4016922d1b2a1a547038df908aa08e43408e050c622d2a915c6fb00f201f403f8ddf1bf206bc93347298516372495080591c8e4aac12e86fb016e1d44394882f245637e40d4920906e2034c1ac82c525524a9c7018c891c0a18c470386810cc54abe3188e04a457)) (q (ReplayFast.packedGroup 6 0x69406880cf059e14046f58c8926964d9a280c2cf034a4d7c98c924d032e034406780570a02069c0d481ab27624d3405b874b0e9e2144416876d0f061f2440493c926964f0c0b293c527514f0e9e48c8927964f1c9e180f702d20c4c9e6d3711c994f1e6ee93c71ca54f2e3798d671c26499c6e58e1f1c4203dc0b48d27065e13ea9e4cdd51c2e392c9e3c0f7062605a29e2c16502ce03dc1898dd2a787374c6eb8629267d4f0691d8e10a77f1bec9dec31317b14ece3a980b68a030b3c0d2935f263249340cb80d1019e03240618057034e06a40d593ad27624eac9a68313016e1d2c3a78851105a1db43d293b30a0232249da93b7277a03dc0b153bd86261bcc2b293bb1cce35b42a7916506860d1c315862f06660b229ddc31327731bec91e53b79bb615446eb53b59ce215448fd4501a6324eac1898e610aa239741a38455058a14029d9c1a526be4c6492680cf01a20b3c0d493b1032e015c0d5934d016e1d2442787d7018619cc9a586791cc2397c2108551095e4e5472e53a7a632385c9a593a6a7634ec413082631c964d2c72953b1a632384c70b934b25cd4ebe2418e6ca74f499c2478e20a6e74b9c9d3534d81a2033c9d793391cc24d349b953afa69639842438e5ea75b392c7288c890aa239329d5d2670aa2387a9d4c0f71b954e9e70982631ca54e966e58e1f274713fc67d53a18df62f641898dcb1c3e13fc2c8539f81a202f406187070e0a0294055801b009a115423a539d858a0d1a9cac45708a10b3e1679394a73710240a3806ca733115c2565397828e04da9cad35f07b6033c06486b70d5e076c2fa820aa72713f441c53918bb20d06107829b058a0d8c1a0538f8032082a9c6c6fb17b22f442a8938b89fe375a9b3d35f263206949a2c1732683482c6fb533f8c621122973c26126894b361628208859f0b3c24884850c5b06ac73542cf859e034406786730cf219dc2ec81a526be4c6492681970186015c20792cd0c5a4b9c1f283e309fe0e041c38455034e375a973d24d032e034406186fb0f821f0c420882d0e9a1d8c05b82611bc2386c0d384af1b96115c07b84ff08a204ec70c833f0aa22f62316c057018603440cb935f2632069492680cf0cee1764167840f259a19cc33c81ab1c3e39ac13084b3016e167c3a9932500ae0f8c1c385930c594b363ed87dd10821e9c3e0875307c602dc1c0838704c21ef622a8e18859f0b3c9af81a50f7a379c91d8de48f7b0b3c06880cf0ce619e433b85d9034a4d7c98c924d032e030c02b840f259a06a472781a71ba603dc27f83e50f7a1efc42788510fae1db425784b308ae167c2288e3d1c9a0de42a8929903954b360d581a91ca1497e91d8e4486cb1ce43ed42cf859e0d940d48e2a86cb4d7c98c82cf1c1a06946f1831301a2033c37d83651c5e3224718934b1c7248f63188be6a3fb0cd441c462984c20c4c006800f02d211041144365834a0b3c6f1935f2632383418983648a0300bc10443658df6069c0d58dcf268638da167c0d1019e1c0c38292bf034a4d7c98c924d00ae0a2c9c1923d059e4d7c98c828b27060d94280848f0c5114060d2935f263249341459383032e015c05b874f105a1e94167934106890d960d2935f263249340cb8057265206ac73891fd016e1d3c41687a526820d02167d35f26320a2c9c181a5249a065c06880c300ae4b341678df72652069c0d58ddd1ce203dc8fe80b70e961d3442888410eda1f040b485511cd2322422a8e6307020e3427f83e10806396a167c057034a4d7c145931927064b341b2924d032e0344061938d0a0218c431480b70e9a21043e082cf26ce37b40d38c8908aa37146f58381071a13fc97383e08c5b034406180571cce322422a8e6107020e3499f4629892a4e2a167c313034a4d7c98c924d032e015c05b874f105a1e949a0834685930b3c16488388a0349340cb86f30df637846b3925f034e06ac05b8dcb1c3e1d2c3a6874f01ee2144420882d0eda1d8440484fb24ce13fc09d833917a113ee07b85510c5a18a40b481650b1a1644188856b0a0213ec41c538da49a065c39592cf058a4e3492f81a70356372c70f80f7255213fc693855124cd4e361899164a717124c0d58d9ca6e7322473352cda632493491ec1ab1bce394c7098e51034e374c07b9373032e4b3405b874d10821f04726923d19120b14725938989fe4aa2930c84124c149e693c8e63091639a29c3c7030e0a1a629c2c749016d4e0e9a7825b1c254d7e0d3935ea7031024259537fa6fe099c1348dfea6ff382c1328e52a6fb48a47104d9d9b3a399a99fd33f1cb14dee9968e1aa6f338642a88d20a6ef179499f42cd8bca381a163c2cd058e20e29bac63117a94d7e9af82171b914dce2a893718c62349a3d1c77d10821e8c1a2536f86262d929b6d32d1c214dae09184ee9077215c41d86aca6bf085c9af536983aa0c4c11b8222a6cf06ac6fa5365972a160c5c653638df62e3c19c8bd8a6c30de46fe535f819e04a494a8dff0d761abc17d81a51bbe1bec9af8df906262d944f7813317a14d7e06780c326bb1bec914535b8b3e164a9acc33913dd4d5e2ec8676a6ab057c5685353a65a38829a8cdad1bc54d3e13082571c554d3606880cf0916123c7308e71269717c433b525b806a00dc6ca925b1b5d4d2602b8039083601b29a3c6770be2397a9a2c2691c41) (q (ReplayFast.packedGroup 6 0x383241ed31925ce0d0c1b187030e0a1a3c1514311a632386c204933900fa067402b92e7016e1d44405882f0e9e20b43d2874d10821f043a4884f0fae38846b386f30e061c14188830b27b617642f085e30d5a20f441b882927be1a5470686811aba12bc31f8636a7bf018c044820f04160b14017834508a60d8c22b82a30cf212ba9edc6670cca18ec1c4515d81be03640708e1b1c6a4c8c6d24e5981560b1c04486fb1cb248a48ae5393806a02629becad515a2197c566515d81564ce403e819d066e4dfc02b80b70ea2202c417874d10821f0435782c719121adc2ff854b0a9e1bcc37d93ab1ace37e42f28d5317c61994188830b0c76386c1c4c05708124f4c1f283892725396604486fb26f918b673486b70d5e1bec9ed42c78156154499c819d00fa0b3c02b8e6501c20b1c12a80b70e9e20b43d2862d1c323964726827904de4e1a72cc0cb0aa2399473487030e0a1bec1898e5904da457272cc5511cb239a29edc5ff25262f8a316c0c525d609ac9c342c78aa2399407080ab1cd2152c2a79339033a01f416780570c5a4a1470c8263016e1d2c3a78851105a1e0c3d282c700c64f6c72693dda43e0a2a9edce651cd21c0c38286fb062623e406a80ef22bb1a547188d6d8d022fa2163c2cf0df638141638e4d27aa0d72163ce0503aa098c6b6819d00fa1bcc189822304520d0c1a38641066218bc163462d8aa2399407080ab1cd24ce40ce807d059e015c37d80c109460f6c3168e1904c602dc3a7882d0f4a45749d6836106ba4f5470282dd1c814f561098e4106de38c28aec5511cd2098c732819d0e061c14189834306c61a3c37d8be90d020a8c7184e59862606741318347058a154470282cb02864eda316c0c726b902ae055862d0112322424d845108aa398422b8381071a39642018e6b27aa121407086730cee19e42ec84af22ba4f4a316c0ab0c5a4f56138827b27b118b60558e6b059e1bec31692851c3e4f540cd92511ca20d8490f82eb27b338dc1098e08a7ab19dc2ec80ab1cce4f6c72893d527b24f3e2418057070e4f3a9edc6770bb2120c070807d00ae098405b874b0e9a2144420876d0f061f0431493d327b339849a582171c114f4e02b93cf88120f8a942c6fb266118b60558e671cd6031c060849f1cc24f4c728935d1c3e18b49e792508c5b1bec167835d081202ac733838709060384316807d00ae4f541f185d90cde19e494282571c6e4f5e1b78e44a50b120c05b87490e96213c42887d70f064a129eace670906038403e80570f8221043a680b704ae487c71b53d38156127c7308409070e0304063848301c218b403e805703364d7470f8261016e1d243a5874d109e214442087d70f061f041f185d90cde19e4942c4af08ae10f422c845b044e39646d382372509380602b849124ea3802716c0df01b2366a700c0570f820f8c2018e01042638b29d4c45108aa115c1c093b0815702ac13d827104aa034c0628551270e3224228845508ae0e049d453d1833a01f402b80e1090e4ec405b8e550e92105442793c78fae12ba9d4d3a92787381c1098e34a7534ec49c6ce03042638ba9c3ce310f7b084c70240ab859e1c1c3818705271a19cc055808908a21ef422a40aba71a19cc05585511c9a487c9c3538d8c5a02ac2a8849f093639749e3938c81570b3c38387030e0a02ac044849b08a2115433987bd80460e349e880d481571ef413093c30aa20674316807d00ae4edc73280f701c2121c05b87490e961d34427885110821f5c3b687830f821df40b180ab0ce619dc33c85d9279639749a58e050596075410140ab9cca121c06380cd0182127c72e8409267a02ac11147bd8aa21ef49d480890936008c22a53c380c218b416787070e061c149d482612786022424d845108aa0354339838d27a34f2423f53c38aa2067403e80571cca038424380b70e921d3442788410fae1f049e186730cee19e42ec93cb1cba4d2c10b8e04a797121c0708057081212cc2c183e4a78701f42a88e6501c2067402b8487016e1d3442087c10e9621443c1876d00c20b3c06380c1093e3974204933d044602ac0b180f102814cf602b81d3001e07541f1933d1c0902ae0bc87070e0a08dc9e180a50156013423a53c38e0e1c1437d847b1b46024c5e253a98aa21ef49e293a924cd1ef637d93311c3118b63de93c304fa18b472853c38c5a39449048e44a44b008c06a47bd8f7a01f49e180890936114422a845707024f2c12a827d1c9e48949d653cb8e0a4f0c044849b08a21c1c22a838d08fe008c9e553c38f7a1544726827d241239023dec5510df60c4c9e18021003a008c06580cd046a1ef29e7d2c51c8918b637d83130c5a387a9e5c2cf0e0619cc06a93c981d21a629e3ce4d04fa4b1472053c38df60c4c9e1862d27554f1637d808704ee08d4017849b08a94f0e18993a98aa20b3c38387050df64d7c044849b08a2115422b802f07020e3423f93a92762386c13b8234a76301f4912c0e1081248929d4c6fb04aa096c06a823501d238329afc6fb1c3218b6043827724510b3e0d282cf01c237bc31686fb17b206a416780e126be0c4c727535fa6be0b3c070934da632386a316d34d059e038494e8e650aa20b3c070862ca6cf39c427f8ddca69b06ac0d381a9059e03849af93191c36376472783131cd64d0e37d93428a0313fc5e542cfa6be) (ReplayFast.packedGroup 6 0x21c9758e0b26a64f7a6b5c25b04ca37ea1a3c7030e0a09dc95f4343859e0b36250859c858f03dc0aec2cb255102ae05582c702ba0b341a18e51068e35aa1a1d25f00fa066c1898342a4bf038473543439ce20d0c71b8e6b11db1c0c38286fb0d021a545f44343991239c4730849304c6015c05b874d10821f043be834300c61d3c41687a504da39ac47693d30bb24e7410748ed84da02241c08455018220f21a1ce7104c6398416780570d6e1abc37d8e090bfe07542f2820311da0b1416581431bb50b36163815d1c3e02249758e09059a0224135935c82bb02ac1638e711cce057406f80d91c6e369c90f8e5108760d0a72cc5ff1adb17945ef443b84d64c8a0aec0ab058e399c0ae8e51087635ae704925f051510ee1638347859a0b3c37d826f27ae0d720aec0ab058e39c40ae931906874eec70f415d81560b1c738848f00fa066c02b8269016e1d2c42887831c12057470f863106260754114415d858e38240558e71091e01f40cd805704d202dc0ae82cd842638da0e9c23725950576043874b10a21c843a4884f0e7e0b1c03e80570df609ac9918231046a369c11b81d3006a4e4c04a843b02ba0042163c0ab058e35b41668343068e03849ee8e4e868f35b405582c7059a0d0c72982632672067403e8057016e1d243a68751109e210440587d70f8220bc1a3828b1c564eb472786638d02153c331434781564ce403e819d1ada0b1c16683431ca6098c02b80b70e9a21043e08749109e1f5c1a38e5919121bec5f392750a9f022402b84090a96197c6b5454b8812022402b9376868f01f40ce82630a96153c18a830d068e39667278e49a476390a1a3cc8924ea015c05b8749109e1f5c3a688410f82022420483470bc6178433d8d6b896612bc2c1845707c20e04229467b8d5e1bcc381865f0cf631dc41c86c50d9235ac6af8ced247614ec376434780ae02dc3a688410f821d44405882f0de64f6c90f8d6a8687067403e831306861bec03489ee8687098499c8057016e1d243a6874f109e210441687d70f821e941a38e5906864e3438187050df61a547248e34a71b1bec5f38c8901124ce402b87030e0a1a545f4865f0d0238bc2049377a7a60f941c0858322bb4e642294e59a672098402b80b70e9e20b43d287030e0a1bec71c8695068639261448be8868f4ce402b80b70e9e20b43d28347058a4b72700c057016e1d3442087c10e92213c3eb808927a64f2c1c0867908aa0e2606082a2859b35b416380ab07120b3470080df01c2393c1378e349c0302ac1638d6d07120b34729808901a611541c6838104aa322499c819d00fa015c05b874d10821f04724826f271a38042f287289c9302ac7298057275a37fc9bb8e48859b02240698455071a0e04228845704aa1abc64486b70bfe4ce40ce807d00ae1bec1898e59016e038494e8e6d059a2f8a72cc2550d5e1adc2ff819d0df61d3c41687a51cb20d1c5f18be70cbe4f441008e069cb31d3c41687a50d5e1adc2ff8e591c150e268ae83891ad3037c0708e4f243e38d21c4cd6d0156457472982630d5e0b1c64486b70bfe4ce40ce807d00ae02dc3a688410efa4f949c693b1267201f40ce8e5304c6015c05b8751101620bc3a688410f821d2442787d70a96153c37986fb27d217949e58be30cce084c31d8315061a35a41c453e99bfe1ca63948dfca7cb02ac99c807d033a35b48ae8e5304c6015c05b874d10821df435782c719121adc2ff86fb27d24f945f192750bca487c6ff53e580fa06741318057016e152c2a78315061a4f949f353eb9c960d741b78e3ea7d34ec472f53e5a7ca49d29f3c2cf0df64df66ff937d06b94f963a8880b105e1d34420877d0f82098c16780570de61bec0ea85e527b6080c6b593e3858a0d829d8c263059e015c37d8e071c9e07542f28361058a080a93ad21f1c95457605586af058e322435b85ff1ada067403e86fb0626098493a8be3276203848ae53b18df62f9c3578c890d6e17fc5f1865f17d21c0c38286952672015c05b87490e9e213c41687d70f4a0d1c1a183630df623d404482cf0e0e1c149d8845108aa03549f0c38d01d211fa9d8c6fb0d5e322435b85ff17c64ce406093e10bca4ec470353e18402380a9d8c6fb17ce197c16784090966167c0e75275a4ea038473652759c1609843578c890d6e17fc99c8057016e1d3c41687a51cb1489691284549cb31bec5f18201068d35b60558d6d1cb24c649ee8e129cb335b472c927504ea09ac9d4cdff042638aa93ace5924ea0b1a9bec36f1bf949d6044935ca2bb381c2f28e5e9ca7391c7294e599ada0b1c64480ab2672067403e80571c4237e470982671cb2457493a937c9cb302ac7108df904ce4eac163808901a6114422a8457070239629bec761059e1bec1b082c52486372c9628e109adb0b1c0448d6d01a60954228845508ae0e049be931927514df616380891ada034c22a802f0df64ec4135823301561abc1638c890d6e17fc0448455071a11449f087070e061c1437d847f0d2a028c9be815f17ce2f8c32f8be8a7c3382c9efc2131c714ec616380891ada034c22a838108a2115c12a93a9a75639669d88e1a9adb0b1c055915d1cb24c649d5931925ce02242a5854f0aa2386c18880c127510c4698c8e1b267201f40ce805725ce02dc3a7882d0f4a388438187050df60c4441e86951ada)))) (q (q (ReplayFast.packedGroup 6 0xf7e1ef8d20a2bb0f6c1f083e507020e1c0ec92931cd11f161ed80ab0d6e1abc3e28e511bfe06748ae8e530bfe4a062f28d20a2bb1214055807d00ae126c726838722ba177c9e7515d8f7e1f0442888410f921d3422180b708b6097c6cf843b1c251f16204848507b601f4167805703361f149bf84a3016e1d2442787d72502033406381411c8600b42cf915ca50301f40cd8057016e1d3c416880901a6031c055935d27411f160cd80d3019a031c242807d059e015c37d87c5250202dc13082651c1237e427f82351b9200ac0a052818f8a126c0698409090a0b3c3a4874b0e9a213c42888410fae1db43e081d727a617643378679096635a491dc59f1c87030406686bb0d5e050c0e7837905e51f1624d819b01a6031c204848500fa015c37d8e43016e0984132935f1bf20e1c21d823107c2365411b87c508b64b949c94e4380ae1d2c3a6885110821db43e081d707c135a62ef8e0909fe37220ebc19b015601f4006838702d20c4c9af40ab83ae35a40554e41816e1e3c09b467b8e061c142f1c27d257d17863818705271d154e1758360861b03bc9ed41d981121152055c1d927a202aa0ecc1d70156127425081d91c960c34717828b0a9b084c701430d859e034c37d81d7015612749f581d983ae02ac25081d91c9e0c3471a828b062b084c703430d859e034c37d81d703b2393c1ae836f1c8507660eb80ab0942394c24c87030e0a4a04186869503b20a2c7268e2b0c621a046ae41d98156128418681d71ca64a041318499090201f402b86fb270e18c40ec80b702c22f9a0ecc74d10821f043a4884f0fae10249e785e51bf6164c34081d8861b075c055849926fa0c34726923b1c810c3618681d70156128472993b925010c36055849903ae0c3490f8e4c861b120403e81d701561284729928104c6015c0b080b70e9a21043e08749109e1f5c186831526fa10242a9854d279e17842f185930b3e19ec259537d83ae02ac940849901a60b3c37d939926fa39341ae836f1c814df605584a10d5e127435b85ff03ae394c06982cf0df618c45ef85e526f94e660eb80ab0942394c940826309321204069807d059e015c37d8161016e1d3442087c10efa4f9c0ea85e5279e080c9f18e4ca50302ac25081d725024e6498c828b1c254e66055928127324e729e0c25d04ce37ea9cece0d251b084c6fc528183ae4a0498c93c11c254a060eb80ab0942394c24c849d0d6e1abc2ff928d25024f749ce843b243e384a9eec7070e0a022c22d847b27b94a069499280a7bb1bec5e2528d83ae02ac24080d300fa0b3c37d815f251a395c9ce843b1c260d741b78e10a73b4cb46cb528d8156126472cd32d1c31395e01a845b012e1d0442887d92595075e05582cf03ae038472b85812519395e05581d701b203846d2808301be38d49eb831301ae0b3c03386b70d5e1bec1ed939d0b324f6c9d88e591cda17fc2288e0708d616bc2f28e57085e2eea9edc06304da03529cec0ab09324e7272cc3db2762399473686311cb14f5e6d2843b1c354ec635b86af27b54e760eb80e101b2037c05586fb26b6399471a8da50876386c189923c9cb30f6c35b86af0df639647034e57881a100c72b41d781560b3c93581d6a7231054256538d811211541c6802308a21c1413680d501d207429a5c27b26954e061658b6483af02ac0eb925f859e12042ce41d7a4be02ac16781d727024eec9d8538183ae02ac167933d91da1672163c19b00fa0b1a8fec2cb117923b624e84a11cc5075e05582cf03ae1672316c4091cc9075e92f826100fa066c02b80b70e9621443c193812776075c031865d0e9a21043e0831301a63994204933d044608dc31688ed1c6118b620480c101a6018c03e819b00ae02dc3a7882d0f4a1d3442087c10e9621443b68749109e1f5c316939127a518b606080d300fa00340b18179053e19e48c881d98b3e12ca0ebd3810cba0f6c92f826100fa066c02b80b70e9621443e487830eda0c4c316865d0d5e0f6c35b85ff062609840cd807d0de61bec2a9854d0c5218c4222822917be089c326800b03aa07640eb85e302c635948fe538181561c0c3829381273a4e3473484a1271f09ec95f538d81560b3c9c6938ea73b4e049eb9386a703497c130807d0336015c05b8749109e1f5c05582cf27ba09b49c78e69094219cc2cc86791cca167c9c0538f80c6497c130807d0336015c05b874d10821f043a588510f061d2442787d7062602ac16786fb273a4f3c96585d908ae10f422d938f11de089c2ce8237018212840548da8a7bb0f6c05586b70d5e4f5c73484a127b709c42fd8676a7af497c130807d0336015c05b874b10a21e0c3a4884f0fae0c4c055939d059e4b2c21e82290b3a07542508e0aa73b0b3c2ce935b894239b2965c40926b612b292fc0ab24be0b3c935525fa4be4b2c244848f1cc94b2e92f8269033602ac03e82cf00ae02dc3a4874d0e9e213c420882d0fae1f043d2939d26323864965933ba6324f4499d8e1b1c1a1a04204935b09654f46167859ca67709b498c806304d2030470d8409279e17642c9859f041e12cc162933aa73b497c055939d24e94ec61ad8e5ca73b02ac9ccc2cf250a4e36069859ca6ef1274991c0ef01a949d6134807d0336015c05b874d10821f041678e191bf249d4965c35b1c2d49d62f293cf1c35497e05583431c42) (q (ReplayFast.packedGroup 6 0x59c9ec8167059a086c962925904be37ea962c2cd059e034c37d8d6706ba0d8c24d840902ce01f402b80b70e9a21043e092c5267e4f54702533f80fa015c05b874d10821f043a588510f9202ac1c393cf08921764999d2b9043a0c2a962c0d300ae38c41c383e11c4e13fc9628dce859b1bec06980c7059948a606993329acf034c06386fb1ace0b3691482cca677059c03e80570e061c146b592e5816e075c2ec86990cdd359e0b3883527510b369ce8167859e0b34031931904da059c24092cb26764e9c9a393391ace394c24792e49acf4ce405582cf0df6359c1898e5f11d64dda99dd2cb0902122c24892e59cd639949c68598a59712042428489090635948fd859926964e3472e4e499cda38fe24f8e5e82cf059c1668e491c7d4a662508e6a9c7f059c72780ab0df64ef40b3934d0599359e37d8e611c3e39c4644831326ea399a3e2c45b1259059e166826d02ce018c05582cf01de25fc06a4167a43e059a27dc49f1c7d0f7e1c3933e86230f8400683870276375a185c6fb17b1059e18881670336384424e8e4a82cf0c44166931907be02ac0b38e131c96394c64493cc82cf0b3498c83df26e601f402b80b70e9e20b4404874b10a21db418880c101560b3c37d816706164ef41a0ce1f093a385a185d31900c601f437986fb17b2349c2c683130616167c9338d6709f6372c0a081c901e24a62188c2cd059e0c440cd81992596374a188c2cd26320f7c9b980ab00fa015c05b83110e9621443e483411ca2394c24c8e4d070e1f121a0c2cd26320f7c9b9807d00ae02dc3a7882d0f4a1d3442087c10e9621443c1876d06220304136806301564b941898169001a002c9e982230bb208dc1a052e5a632387c24c874f105a1e943a688410f821d2442787d726324d4c99d8e1886230f7c16680ab059e0c4497292cba59638f2972d3a31ba50c4603e8057016e0f6c2c084a3018202ac37d93bd0e9e20b44048439059a09b405585910b1a13e42d08310a597018c1718db70056051295fce4b277a385a708c19b033a39421efc3df059a4c647088e3d106b02ac9df43df81820b34136806306f20a8c334883483af1d3442087c10e9621443b693cf27a6075c72642cda43e0b341ef8e4ea4eb0b2c5c7525f80ca1adc35783810bee0fe21efc2cd01561bec5ec831326f50b361ef925f059a37fc1ef82cf0b3a02ac03e849d094212647258e531c9a17941c393cf0f8a45763df843b90a21f22166c3df059e10ec242848909060b348fd443b87be0b3c21d859c9cb7021c13580d49cab02242284e4380ae10248ae4bd3862623aa21dc19b07be02ac03e8057093a128424c937f016e1d243a5884f10a21f5c3e4843b1c063814705838725ca4b2a21dc07d0336015c05b874b10a21f243c1876d0d5e128435b849d0bfe126406680ab0876397472a92bf088510ee03e819b00ae02dc3a588510eda02ac16786fb08760c4c0b48bd301e203dc2f281411bb910ee9a9932d24e90f7e1ef8d650876085c6ff4d65890e120c6ce443b88760f7c05582cf1c864dfc72d807d0336015c05b8d65015601ac51c4d6581561bec9af93bd19121d3c41688090e9621443e4819b015601f46b2858d18b6168c99692671c3a110c21284591c294d7e3a588510eda066c055807d059e00340b48165062605e49b680ef26bd396e35b86af0df6398c2ff8d2117b2349c4bd865f062634ac70b826b1b4d390e05582cf0df64ec4138867300ca369c10b93bd1bf1369e37d80870462368614b80d48c5303bc0e4443b87be02ac03e8057018e034c24086291ca2392c0ce8c89093e39349bf8e53016e1d243a5884f10a21cfc3e487c5000a10ec9b88e1288771bec21d82311b3e08dc22d80988f8b4cfc2218e1308b610ec6cf462989020f7c055807d00ae1bec0cd8da126fe02dc3a5874f10a220b43e488090f8a322472d8629277a1c1c3828d650b1a12942218c9b24ce10ec23d4d659cce387c221843b08b6369a314c3df00ae02ac6d0848100fa066c9bf80b70f8a0b3c3a588510eda1d3c41688091912359472d83fb0e9a21043be80cd07020034007816906260fd42ec820306724db41bc8c1482cf1d2c42887830eda066c03e91fb26a618a40b34d658336120403e86f30df635947048e051c162f64693858d0616167c27d8e431b91396e05587030e0a4da40b38d2718b60fb4690865f0d1e34aa0b3c74b10a21f243b6819b0902030406380ab00fa47ec9a984430626115c22c845b02ce396c6d48179009a029a9b4c74b10a21db40cd80c1015601f4167800d02d20594189817926da4d7e1bc81c68f8b02ac37d8bd906261f126d0c19b0902034c063807d0df6126c24f8e5d1c06099405b87490e96213c428873f0eda1e0c3e48e55088600143148e17087608c46d082370131395613280c1018e01f422b845908b639546d0843b009a385c9b480a8a57f066c03e86290f8b4cb470b43df81561adc35783db0f8a4ec42ff83df1bfe4a0472943df87b61f149d8937f08121214055807d059e015c0cd80b70e9a1d3c420882d0f8220248ae80ef07be022422a8023005a0354135814127410f7e3a688410f821d2c42887c90d5e0f6c35b85ff090a02ac03e83df27a64afc94985e508864b9699f845b1bf210ec6ca52bf8e9a21043e0848501561abc1ed86b70bfe0f7c9e985df1c15) (ReplayFast.packedGroup 6 0x1c149d88c89068e02140418ded08f610f449d43478cf611049d8806504e20b3c99142cd84e219ec22086730cf219dc2ec834704c201fc0058057090a10249e88257016e0b343a4874d109e21043eb87c1279612bc6fa8e6708ae0214228467b80160b3c06c80e11b4a48cc6f744418016128412b849f0936120406680c7068e098403f8271059e015c37d80b70e9a21043b084410e4219ec6f79299240605dc6ec80f101f625ce27f93971b7d1c8600582cf00ae1bec6f5920302ee375401580f101f636ec0a38135058a36da33dc00b059e015c37d82cd1bda399c90181771bae03c407d84ff272e36f2220c34700fe098400584a104ae120402b80b70e962144390849f0936031c138844111d2381c33d8e64888301fc0058173059e015c37d8deb1c0639740bb81d5088203c407d8011006e36ea474c00b0942095c24d8481018e0b3c37d82cd1bda399c7028729a40605dc6eb80f105964e221a3c27100160b3c39483472632386c6f092cb010a0c340058de12406372c37d8085059e05dc07d8db1028e00dc0b980570936128424f83431c3e178c41ac4410efb102427f806d07c2489c39a431580160b3c37d8de71c26021418a434784e20b3c1a393b10ce601946d382171bf10d1e39482710016031c24d84a1093e0d1c2f1834304ae099433d472981b203849eb467b81021204138800b00ae02dc3a688410f820b346f792990bbe480c9348dd88bc7002c16786fb1bd60c5470b434780160b3c37d8ddf062a37e21a1c00b059e1bec6f68e19062b49940bb42cd801605cc21e816684af067c0d18ddb240637d20b3c0810812015c05580b70bb21d24337884f0cf24f1a055c057010249dc9e740699bfe394c35b86af0bfe392c2f28d1e801702ac00580691471002e0b382570bc6002c723828b059a084c955400b82ce002c12b84811c6a178418a4311a6c63052166d2631c71095e0b382cd0bc6095c145831084af178c166800b02ce0b3c37d827d06c20d1c12b8343058a01f470382eb0bc2376471f929901ee06649c445e38016393c41a834780164d341a343dfa55e382a1a3c00b1c0e0d0e10982cd8016059c71a400b8016121424484831aca0d0c8fd41d786260b2c5ae400b82ce002c0eb828b059a0c461098728859b059c00581d70516085c6fd41d782ce1c0c382800b0d2a02ac166855300160d1c98c937300fa015c05581d702ce1c0c3828695059a0f7c0cd80b70e9621443c1876d02ae0c4227dc38b07e10f7e7298e4b1c261a046448d22868f0b34055800b02ce1c0c382869524690c46710932911d10b360b387030e0a002c34a81d7015638ac7178e391c8a322404392eb1c620c449e88e37059a066c03e805704d202dc3a8880b105e1d3c41688090e9621443e4800b0156163433284a924be110a188c167043648a2166cd270cbe34aa005c1d702ce0b3c37d800b04fa0d8416685e105ba13ea166c167059a0d1c33d42cd9c5e127c33d400b83ae059c05586fb00164c642f0849f257d002e0eb82cd059e0d1c18881d7059a33dc0b387030e0a1a6403e805703ae0b3412d80b70e9621443c1876d0016075c16683470ce609dc9464347893e1532166c16701561bec717849f068e359a0ebc16701561adc35787030e0a0f6c0eb8695059a0a2c72385ff0aa64a046fd42cd82ce1c0c38281d70d2a02ac2f193191c8a0b340cd8bd6859b075c2f1931926e602ac0b387030e0a1a5472282cd081201f402b80b70e921d2c42788510fae1f243be8e531c261a041ef8973095e4e54726477d83ae178c98c937300fa015c05b874b10a21e0c3b680ab02ce1c0c38286951c8a1df4005c3130015178e0b381d701561c0c38286950bc648d62a992348bc70f6c35786b70bfe37ec9408e3883af0b340b387030e0a178c0b382cd0bc20b3c0eb83118b3a38420ebc16700fa015c0eb934f016e1d2c428876d0f060c44474831319ef084c6ff48e982ce1c0c382869900150c4603e805702ce4d3c05b874b10a21db410d80ab059e1bec98d88e902d203c407b81411b9d075e0b3831103ae35ac12c8dfe83af0c44166807d00ae02dc94693c504ee4d5c0eb431182ce38ac70693c504ee4cea166c16701561c0c38282cd26320c4414586951c8a33dc0cd8e111ca6384c24c86811a4739343188d2299ef02ac0b382cd26320c4414587030e0a1a54722937300fa015c05b874b10a21db43c18cf700160c4c5ebc5531ca5002e055807d0df605a45eb800b050a088a722c6fb1acf4c6c5ec4cf78e061c1434a8e0d0efb38842a9c6811a550c4616680d3059e1bec25083111c22154c928431189361284166931901a610240b380ab059e015c37d877d06ba0d841b182c505ba0bac6b3831104ae490c67b821f17950c46204816700fa015c05b874d10821f043b083112486391499f938aa48738dc27f8dce9acf0f6c70f8e191b960e1c92184ff0eca4c941f0477d8936034c0b3807d00ae1c0c382877d269e4b923bec49b059a4c64069816700fa015c38187051c26383412d92e4859b0f6c0b380ab0d6e1abc381870524b21a542ff82cd033606747298d2b0d0237ec71b92290bca126468f8631270d0b360b39259258a034c03e82cf00ae1bec05b82cd0e9a21043be8d6706c2391c16292b50e514b169bf93c11c8d49660b384a124b206749ec52598942))) (q (ReplayFast.packedGroup 6 0x4aa4393c0d90a9d110616683db24f2002c12b937f061205cc16780570d761abc37d80e10e4e02149018177068e0bec07880fb04d60c3c220807f016e1d3442087c10ec2390c31784ff249d1c9e07083db24f2002c6fb8ddf1bda179405543478df60d1a2f1c00b26890c26166800b02e60c2439082570bc64c64973878f1c92386c31887268f1f033498c877d24061bec06382cf02ee00ac0788721090236dc162867b1cd6376470d84ff00fe4aa23bec00b1bdd178e00583090e42095c06980c7059a0b3c37d937f0bc637bc9018177005603c407d8235253a19ec379472181a6031c0058173059e1bec9ad84991bde39940bb8631005608d470d45e38d5e0b3435b83db0bfe0c240058e6d1bde381c73585e52406376427cc4ff1a150c3e35786b707b617fc27e84f88613120406980cd018e0b3400582cf00ae1bec07083090bc6095c390931925ce0c3c9018177005603c407d820b0efa10e464492671baa36ec03f8147016e36dc3a682c524c11df62ec931925ce002c12b80e10902015c25183ed0efa01fc05b87490ea2213c4058735105e1e3c33e86648f1f038402b8ddd1b8600dc0a3842100d91df638187050d1e388433e842118f51c8600583090bc6095c166937f0e41178e06980cd018e002c0b982cf11da4ddc24c85e30c623972390c0e10902034c06382cf00ae1bec187920302ee00ac07880fb046a1bcc21c8c8924ce380c6ea8dbb00fe0b2c0a3871e8de71204005817300ae0d0c03f80b70e9a21043b0862f0c6238146eb85a11b7918be02b8ddd1b86168470543438902034c063805700ce0d0c6fc8dcb01020b2c05b878f25650c3e00581731bd637dc644932d24150c2606980cd018e0b340058173059e1bec184920302ee00ac07d823525ce057410585d9061e1264315854b8812038424080d3018e015c05583431bae36f403f8037028e4802187c6bb0d5e0b34184920302ba033437d80c7059e05dc01583db01a6082c6db82f5058a176411a92e7005a102407084810016015c12b84a308a6115c18793a500fe02dc3a4884f0fae12bc33c9160861f0f6c251800b04ae1bec06980c7059e0c240bb802b046a4b9c07d80f1240603842408057061e01fc05b87490e9a213c42087d70f821d842a58ddb25623702187c6fb01a6031c167830902ee00ac11a92e701c21204005825724060f6c2518e1f1b960de427f896b1c01057637d80d3018e0b3c0bb802b046a03ec0789203001605cc35d86af05f6057424c830f0c57067c6ee8dd707bf18c46e5430fa5ce0384240800b02e6015c18784fd00fe02dc3a688410ec20f7c02b85e51bba370c2d0c2cb25610c3e1ed86af0d6e17fc070848101563814185c30f1bad057690186bb0d5e0bec1ed86b70bfe1bec06980c7059e05dc015823525ce03c4016921d02f210240708481001605cc02b82570946114c22b844102ba4e9403f80b70e92213c39f87d7095e0c2c10e809b1a42197c2a7d2331b5111061ed86af0d6e17fc7388e091bb61794187415da5ce1024070800b02e6015c22084fd00fe02dc3a4874d109e21043eb87c1095a153c2c18ddd02ba382a27ece210bca37e2220c3db0d5e1adc2ff92e701c2015c27c807f088113e66fc8dcb061f0b2c5d0430981c2120406080d3001605cc02b86f31ac637dc1348721263249346f0920b0c5e18ac24c82571bea02dc3a4874d0e9e213c420882d0fae1f043d288090a9e20f42c6859106120c3c2d084fd09f220e2390c00b1bee0f6c0b986b70d5e17fc6ef85e5265a482c24c8d21001637dc6ef85e507b61abc35b85ff04d20384240805704ae128c6fa89a9088302dc3a4874d109e21043eb87c10a950b3600582cf0df609c433d82cd1bce393c0428177003e4c8c00592d91bce1bec04282cf02ee03ec6dc814724ba015c240849b0942127c7268e511c960e1c3be42cd84e2002c16786fb088224ec22082cd00161ca43908271088219cc166800b059e1aec35793b100ca46bc18882fb2406085c6ef47298e0e1c1404280830112364c23d87c51bd91c86167830c88830b340058721088237bc94c920327463762390c00b0942095c24f8481019a031c33d8271059e015c37d85e31bd601fc130920302ee02dc6ea80f101f61d346dd8841028e1d8409a87210596380a220c00b0942126c16684411bda399c90193a31bad110622093190016128412b8481019a031c33d8271059e015c37d8729240605dc01580f101f6082c2ec93cf01561f0c130882d1c3e372c6d88763106b13fc9cb472988824c6400584a104ae120406080c70cf609c413f8de104c2059c055845708b2116c2ec8de91b2619bc02680a9052a4d42220c00b0942095c24d8481018e19ec13882cf0df6110470283431bda399c132807f0e51110600584a104ae12040638271059e1bec220920302ee00ac11a883504c22f5e1328df8906b0e1c04084090cf6015c05580b70e9a21043e08d6907c1110600584a104ae120433d8ddf04ca177c05542cd8cf609c400582cf0df60b346f38e4f010a05dc00f932300164b646f386fb010a0b3c0bb80fb1b72051c92e817300ae120424d84a1093e393472888351c950b3633d827100160b3c37d8441059a24ee6f78347810a05dc00f9322859b19ec220800b059e0b341a3934b1bd6021418643478cf6110400581730e0e) (q (ReplayFast.packedGroup 6 0xbda055c00b059e015c37d82cd0156379c71592d9010a480c0bb8441005600b407880fb02ba3934644845508a6392c06984810936126422b8315046a4dcc7298e5100fe06842f180b682bb002c05592d91bce1bec04282cf02ee03ec6dc814701e2007c01582cd088205cc04082171bfe4c6470983430c62394c13d816702ba068472884a10bc1057602b815d016d059e240848b2696392a0aec0570e9a21043b092cd026902ae166800b059e02ac0ae806326320d0c1a381671912022421c800b059e015c38187050df613e48fd92411bd6499c06f817700fe00b422a84530902126422b80b71cbe1a546ce87490d02154c4278d130fae160c25844f981120b3c02b86fb0a9613e490e8177088200b407880fb08aa114c240849908ae15342a785e3016e01fc03d862e8bc7015c3a4874d109e21043eb87610bc637644b98e6a8bc710242d0c681095d153e02b8e211bba370c736807f006e051c974454d82f2002c0b98e371b9e490c6da8e0d1c6a4d0c01b814700fe102410e93111656028c6cd44f980160b3c02b8de31b8a49346fb80df092602dc3a4874d0ea2213c420880b0fae1f0441784f903b20e041c68de908060f8427f859d1be9152e00582cf00ae480c6f1924d1bee037c24980b70e921d343a8884f1082202c3eb87c1105e13e40ec802d028113e60058df70926378c06f87030e0a12646f786951bea198c2a94347893617820b3d26b04ad057616680ab191210e40ae854d2481057616680ab02ce022416786bb0d5e1bec187920302ee0bec016845502ba12646ec8e071cd60b2c184c4ff1719059e00582cf0936076401691e502cd02ae055830926320b34005817304321142184c309059a002c167830f24060d1c0cf825706b637521a3c2cd06120d1c3de9240868f02ac9bf82cd061e0d1c27c848f275d13e6963823701021bec04282cf02ee03ec078921d02f211049018057016e1d243a6884f10821cfc3b084f90426496c04a82471b2913e602b8dcf1b6a16846fd43478e4e1d8a184c0ab059a002c0b983472632178c90184410c56178c37d8085059e05dc07d920325ce0f6c93c805709f20c2470c8dd71b7a01fc01b8147016e1d2442787350c5a01b2184c2cf0b3a4b9c02b8081016e1d244278735001605cc90186fb010a0b3c0bb80fb243a05e439083091cae18c42a744f98bc61bec04282cf02ee03ec078920307b649e4005817300ae13e404080b70e9a21043b083df0a9618c49b393971b85152e02b8db1106a387a1efc3df1bb913e602b8e191bae36f4733807f028e13fc72044519c6238343188e38868f02ac166800b061e0d1c12b845102ba1c821a3c2cd01564dfc18786fb010a0b3c0bb80fb01e200ac901844109f21674055937f059a0c3c042920308821bec1678177005603c407d84f907b649e402b867b016e1d344208761068e02ac166937f061e480c37d8085059e05dc078844107b649e4109854a8cf71abc1ed86b70bfe02047348dd71cce4a4c27f895e8a9738c49868dcf2486020495444f98df6034c11a86f281570b3405585e1059a085c10c8dfa88a3002c167859d04ad110616792331c590d1e6e48daf254e4e5a187c00b02cf378c00582131bbd02ae166800b059e015c37d80c7019a034c24084a1093e19ec12b80ab240605dc01580f101f608d41a181671c5e39746ea8dbb0102051c05b874d10821d841098135259a380a0b3c2cd0df6034c06382cf015605dc0158235068603ec901800b0942095c0668167041617641874343a69e4e0c706430f8a96086471a43098cf6015c6d88dcb1c3600dc9cd4167859a4f0c9c3838709020b346b5800b0942095c33d80570df6034c06382cf015605dc0158235240603c407d834300fe02dc3a688410f821aec35782fb02e610242a588e907c217649b19333248502ae00584a104ae19ec24f84810182034c06382cf00ae378c6f68def1bd6096c04081670156102405b845708b2116c2ec87491bd2364c337884f009a02a433c87d7046e12cc95c859f06c6073a166c00b02e60b3c02b86fb059a0c246f392d91ca602140bb925d005a03ec6dc8147061e01fc13186311c9a322422a8e4b0902126433d8e4f1ca210240d09200861f0c2418a826b1c250c2616682cf0e0e1c14184830f263209b41a385e30112114422a93e127b50c3e184800b059e1bec18784410112322422a8deb005a05da220c30f059a4dfc18482cf0d761abc2209203068e0bec2ce84f88ec7085c70544f984d61bec04282cf02ee03ec0789203001605cc02b825709f21c9c9338e051bae36f40ea82cb028e2d9409a821d0ec62b74416828f0efe2ea432f82028e4f1bec04282cf02ee03ec0789203001605cc02b8081091e18c46fc8db11b96051c16581350ec620b43a780b701b218be9198d9689f3002c12b86fb010a0b3c0bb80fb01e2480c02b8e211ce218bc03f93390ec620b43a78727016d0c3e18482cf0b3a0c3a220d32d0bc50c3e35782cd0d6e0f6c2ff937f0612002c167805704ae0c3c21c808908aa00b41c0838d23ca37a46fb928f0806124c1f189a90f8221043a6867b016d0c3e35782cd0d6e0f6c2ff937f0612002c0b982cf0d7649e4220877d24060d1c17d826b061e01fc3c786312526399c27c8dd68f1f1bec04282cf02ee03c4901800b04ae37749b38e0b0596) (ReplayFast.packedGroup 6 0x33c97692a1016e1d3c41687a5068a0b140a18340859f002c9768d8c83af0b3c0d381d6859f02ac1ef92ed059d114600592ed1af5110637d845126362f9a055c0ab010e09dc9ae41d787be4bb40eb43df80164bb46bc40ab80d2002c0558d851c320c4c1118e191c621c1437d82531b4608e4573430f8e9e02da055c06925da02aa185c4832549088e020805f255902ae6b5819b00fa002c6bb8d871af235ec02d80e309060c4c0ea80b70e9621443b68783044608dc11c8d6f0106012c8ff80e71ae2029407a817902c501a6034800b051635d2034c0ab00d2002c6bf80bd019247d2145c045233101a635d86af00d23814185828a80d302ac0d5806882bb016c3b740698d761abc18582fb02ba01a41ed932d061d0d060058d771ae6165c93a430f86820c4c27c830e868337e46e582cb06810c3e37d8b6116ba18c49da415d81561aec357815d1c0a069c145c2fb1bae396416586fb26dd057699680ab03561aec357830b05f601a41ed80ab01a2032400587070e0a0a2c18783110b2e4eac22a831302ba11d421384fa861f0344067867303720a549cf428b8e0e1c14145847b061e0c4c0ae845505960f7a187ce1b1bf2365c9d5845b05962de2185c1a70155057637d8b6116ba10f45ac4069815603449d8815d1c9a394c0348631265a384a034c0d1276201a42a881ab1ca1057635780ab01a24ec435b85ff0d7605747028e692526069c17d830a82bb02ac0d580ab01a24ec40ae932d061d0f7e9b08310861f0c3c70f43438d5e1adc2ff800b1aee36346c1859725010c2627f8c8c81574cb4055428b8e0a1c1c23d93b71bb2364422d8c9a82e74a1c04c40ab8d6e1abc37d80ab02e60d0c0cd8e111c9a37fc7098e5306b618c42ff8e4b00d217940b08bde82e70a2c6f3817304ad0a2e708817386b60a2a055c00b015605cc1a1830907be01942208d7f1c7a03b41bc8347868e071a220c6bb0d5e0bec37d8313088238149c08dd688831aec35782fb07b6110425882cb2776377227cd3bf08ab15449db82cb1c11110618986fb16ba2d842a88631267a39c21efc30902e60d0c357800b0d6e1bec2ff83df1afe39346ff8e4b1ca6017c07685e50c62110403443df8d5e05cc35b85ff06120d0c35d80ab05f61bec18983df1c0a375c734929305962d7a1efc30902e60d0c35d86af01560bec18984550d5e1adc2ff86fb07be382c31892cf1bfa0de45d843df8df60b2c6ea8ddd07be35b2258d3bb1c15115635786b70bfe1bec5b08b5f0c62382c2ef8e62861305cc1a186bb0d5e02ac17d8e131bf2372c165830907b60d6c1a0d3ab171d0c2635b86af1c2e17fc27e8ba082e71aec35780ab05f6002c383870504e205cc3958de71bda35d46ef8dc51bde017c07682cb0612127c06a808306821ca2184cddf1b8a0b2c1458deb061237d20b9c0ab02e6115403283db093e167413886bb0d5e0bec383870503ae03b406a808308f612c472693ad1c9e1f146cf44b18df60c4c45e88eb11de239c9db843d0596381222ac2710d761abc17d93b10516075c22a8e4d1bfe392c7288dd309fe15445c38e3d040233d4334916088ab0a2c37d831309624edc22a8e051cba399c16584ff16b512c637d831116ba2f2c1bc89ed0266374222ac7070e0a1bec9db85511c1239841658b6116b610f427b8b591cde11ec23a80410855075e35d86af05f6002c37d8d771ae635fc2cb81d682e709c435d86af05f6002c38387051af2384c70c8df91b96017c07682cb02e6127c06a808311ae23341a0c47b087a230a0b9cdcb0516385c70f84ff0aa22e1a055c0ab02e60d0c167806106820c5618a917c8683018435d86af068111065ef815f15920d1e93e807082bb0c4c37d923d02ba39c21a1d3410e550b3e00586b70d5e1bec6bb8d7f1b0a3634189863117aa165c1ad85ff1ada360a0b9c0ab00c2002c13880ef02e64ec406a835b059e35d400586fb0b2e2f4c6bf4173801605cc1678d7486830de417992bb027d05ce250800b068205cc1678d8a8683002c1678d8482e702ac1678172862b49f48f342cf80c24aec0a041738aa2002c37d93bd1afd05762a893be81570184055924d001635e470c8de11bf203b402d815d1c42123c16781730e9e20b4404929b001635e470c8e21091e37842a8830f0b1a164451c859f0a2e45bc70e842924fd0b3e0058d791c3238842478df900b6018405582cf02e702dc0b98e1a861f1adc3578e170bfe13f49bc42cf801635e4710848f1bf2016c07680610e9a1d3c420882d0f8220241678341070e13f41f183fb00e6005c0a042cf891e154491d858c80ef011c03b415d801635e4076806104e20574166c0d5004a05020aece191c36120c6fc805b001635e4055924d0942127c0ae80b702e703746cb816780824ab20aece191c2e0e1c6f08e1f0aa2120c0058d79249a1d2c42887c90886116422d8e151b2e011c95640ab8156098412f8dfe81572f5c709400b8156487c005815d02e602aa005c0ab02ba0b3c37d827906c20b74929800a82bb02ac16786fb02ba02240b3920302ee00b422a80d325290a2e25093b082e70d1c145400b8156057416786fb04f20d8416e800b1bc90576005817302ba02ac0b382cd04ea09f42288e47273a18c43de42cda4064a540554167861e0576055800b059e1aec35786fb04de0d741b0836f25aa))))) (q (q (q (ReplayFast.packedGroup 6 0x173a417c103058520b63a18759022120a61c583d490431c043d88368903f0e441c786c2902f012c128847301511156021916a85f301240c7845485e30bc435a82f882e701ec0b9481581c24e42163c265058d12362469268901b1bec8cd480b890a4f4a404c07b272501b602b806c8c6f1bd431b46358dea18d2319c6f50c65156637b85588aab1bdc2aa45cf8d8e173a0b1c07d02c5026603d8098844b01fc112416580fa05920b4c07d02d10f8e02e83e2812b01ec04a4445810211121f0c05d07c10f9e02e83e687cb01741f2420380b6080a09dc059027504de02c81368273016409c413580b204d2221c0810885111e0408446812f01ec04b409b80f6026a267c6c9099d134e36484d289a31b2426844cd8d921332114c07f0451112604084488ab71bdc2ad45578dee155a400c6f7227d0c7637c831c86371be418d43198df20c62265c6c90995089e03f82268fef44d453d47f5866244ba3f8c06124a91fbe42487ee8f2f21243cb47e79092207a3b7c8570edd1f4e42b87d28f0f215c3c34011908200423eec8410fe91d6642087588f8f213c9c247b3909e1f1a3d8c7b30f611e363d9878c8ef71ecc3bd47698f661da23eac81710291f4640b88008f93205c3f847c5902e1f9a3bcc8170ef11f0641b88288f7b20dc3ea47bb906e20823d3c7a710611ede3d3880c8f4b1e9c3fb478f8f4e1f723c5c7a70f751e0e405882e8eff21443db470190be1c023bec85d0e011dbe42a87008edb214c380476b90b61c02392c8590e011ab641f86ac80231c94008476381ee016491b476180c636da3a9c6f726151d4636c91da8e9f021c8d6474d810e469a056c083015902a604180a88413018c104444f8112113a229c08908a508460318210841b018c106420b80c6082a107c063041d08d60438234845f021c1174231810e08c2119c08704650c8e37d832287e701941f9414380c2050a0a2c0610289029e04180a6814b020c052414180c2050203ac05f00e90ca637d8328864b1bec19243218df60c823a5c085227505c6042817082eb02140ba43f580ca0fd21fbc06507ed0fc603283f08e9310e403842578336095a3a0c00b24551cae36c91cc8e530e4c8c14727808a458a215c04708551c860058d8c8de7002c6c5467b80163622331c00b1b0d18be0058d848c5b002c6c1462b801636022f1c00b1af517860058d788b2f002c6bb4591801635ca2c6c00b1ae1154e0058d6e8a9f002c6ba454d801635fa2a5c6550e1d059e03081668a03069c030921489fb20dc3c544fb8e2e1a6227cc37b0e1e19540fd445581ce020c05380a5039211540e344b18e36450a09fc061034e04fa22ac71b228911461608fc4888316cc2da870e87f306ac2d781c887bf01941fc4345835616721a1c70b06fd0d06693935522c90c563d387d086171cfc0bbc84f0ed501c690f806980e201a4042800b0df606940bb801f002e479c6c28d7f0102069490e818302f248cc901800b1af635cc9508d6f1ae2096c02c819f00760c5404a874110a21d2c1858d86862b002c11b8239258e35e2038c07100c601a490180850d761abc37d81a502ee00ac6db82f506f24c0a055c02d07ad01c637d8069010a06940bb8017003e03bc90186bb0d5e0bec00580ab00e235fa055c6fb010a06940bb8017003e48740c1923302ae1ea490186bb01560b0a188c00b1af902ae077837900e20c4400587070e0a35dc6c28d73059610f423d8b7c80d302ac034800b068a35d2055c0ab25da0d0c189831500d24c64005834107be35f21a0c00b1af6361438187051b1a1a541a043df83b6002c05b8d8304f6018c37d820905c64af46b985970a02362a18ac069062a0d0c1a2800b1b0a4eec6c6434380d2002c98c83451af10c56034800b062a0d146c2431580d20c541a28342868f069c06a434580c601148f3434386260d0c1368dad00160de46be43438016361c07787070e0a1bec6b7847b08b6239c5e18597035612849ed431580d24c640058d79008a002c98c8d7901de48fa167c1db03f5075e005828b1afd074e2039270816f127c9a5406980d2002c977406980d202ae00592ed1afd01ce02f804500e901a618a80690156075c0d581d3059e114424787030e0a1a546b5819b00fa002c05b8d772296381c02f80eb0d02071c0e7927d0b3e01cc1fd84b30fba1e9c3a989bb061502de03e819b00d235ac05581d70e061c1434a81d303560b3c228834300b6123c005924b1b0e02dc340874d10821f041a280e70016361c02d848f03560d6c6c181cf070e17941f185af080a36221a2c00b1b0e1c1c3828d6f08f6116c65c434381d6017c1a341d3833601f41b182cf06861144976808700161bec6bb805b03a6495a1a1c703059e1c1434a844125da0d0600586fb1af2361c189863117c9075e0eb831580160d0a0ebc341015601a400582cf08a2075c18a92ed1b150c562478d6b03361aec3578551062225ec17d81a7062a01f4005834501ce071c0e78179031e167c6b8858d01ea20340b287a70ee50d164bc9285254202fc05b81cf0e9e167c41688090b190d06005834106874bb46c243418e0601a41bf83630156002c0eb82cf068235dc704805f0aa225e40b3834486830b3c1b1805b068a088c1a182fd0682069c03280870df604fc015824704650d1624784511ad6066c03e92850196) (ReplayFast.packedGroup 6 0x225443f81c90ae615d44a38933021e024c79840dfa1860c0c4e3823710f200541bc916d01be250444cc0c5004e08240438085204e40cc1098eb681bf21c44b7837b0e1e00548b6837106f203140138209046e020c04382c103f613e42ea864f130a066c44c815b136a230c79a8e7b1ed23d2c7be80df0596051c7e248c3810e02140bd80931f563ef416588c2936b020c0438f7902f63f2244cc62311312616043909f20ca084c76e496f846e250610e837b0e1e005401381fb0c9e188c4d6488d911a057c496492f8e1e193c0fd48cf8112020c23d48c7843a26d243cc0c5018602241b0806890e744d444a4871838621cc438857d229521ce062802704120cb437c86c50c9a24bc43c857b10e60dc446385210e4a211c8e086d111c5231e0448087119e25bc834898490f324bc326832d0df21b140418085032a04340918873118e21e446785291b7e1c92463c6c50a421df439287c51ba121ce3628873118e25046d59156925f020c042855d0ada15a40ca8123128121c619686f90d8a020c0428871118624bc8ab884723061c942ae8567032a048c49551838c8224ca8bdc43d0aa945962918faf897613327d5cfab06e23ed27d5cfaf06263eaa3fcc6d70ff142be25c8511099941a610e843d215e3fdc1659068a2c710f431b514b810602141608194a27f194c12946358f8218d289dc253018a02e4151513582be25c2458d135135a191c45851358c7619044594f9b9faa05ec7cd479d8f3a1e52897c03500da4c3c40442d586561b44154833905a9430e01280c30289415606280b9053d37666ec87249c0f381c2654fe784e6078c1054fc5a692484c09a44db81de3cf40ed87610dba09b40fd829b053e193c2e085d706ea0aac68f86c305860bd426d819122d13cf61368e6a83d7013405441e983d207ac3614ef18d8607ac1934e71a2621454737c5831cdb1fec40885a69cd7076c105444989160e1c1f3915d089139a62d7859a9ccf03bc1bc829a9c8303dc7204e6581d2090c0544e6381de39860d480d49cbf03bc72ec1ab01a9396624f83f69caf09ac1174e5384d609041184e5186f20dc48614e4f805a38e489981269c9b186c30a8c6c8c131824307860318cd392e19883689b2b16f42e746a580a6257a16cc45b08b23cf2168c331050e456a114c2d10d4a0b620b1c03508b6025a0b0c19901ee058a007c26f0535001e247863104c6037422d80970e7e1e043d98445088e001c0078d9502c208a2724c26f06bd391e3ea877c90a300fc4284e45810e09d406a4757883213243ab806c9c8703cc07b8f308eaf1d5c0894e4180b2390271fc053006138e62e38e378dba1b0a3d1c26103aa0b2c3d182029c6b124c2ed83e2854b06b40808144853b0a9405f829c9c6306443874baf86920acc1904a6d94da0ccc5d74e2f8dfe142c8e44e2d8e2a1c3a715c5730e1d38862b98d9e9c3f15cc2744e1d8db6386e38886ea9c330eec2784e178d5e1c3a70ac4e91c271af42eb4e1184ea0d7a706c7110e1d0f663278698879f0f3c00d83d89c1701342358e09871a0f42703c7c50ef93816389870e9c071ac43744e018abe169a6d8c63d1b6137fe1e084f09bf71c6c2db4df98fc6132a6f8c76b0f8218da6f7c6bd0bae014c1c783d09bd31c5c3874de78ef21df26f2c8110b49378e1e091a09bbb1f146edc84b238137663f184cc9baf09d41ae4dd58e321c3a6e9c81110264b4c6e8c847099a1a8c8e04465895219142324dcf878e4daa6e5c12109dd37262e285c30061371629084cb073e11fa6d0c28f1b4136762b08d9c9b8737c41b44dc1838206ec06a4dbf908e44da11ec287047936f631c870e9b771ef43ff4db9855a0c826dbc53b239936d60ee822e9b63020403f8da49b5f0ccc0c04da98ea61ff46d3c847238136962de86369b3f1c6c3874d9d8976156a6cdc275063e4b226cac081091e1f1a6c9c08301ce03526c8c38b084a0fc26c6c04d014d362e72a81d9071a07426c4cd8b033236226c5cd8b1fce068482a4d8b833e066c0d18fe89b1306740cd90129b0f4a443df4d859b0a3b9c1348ef08277016427f848d231a04ea6c2c25d04b63c3a6c1c041014d360632c847c9aff014c0fd802f02460f5a6bec0c1017e19ca6bdc1fb055e0b0a475c38b11d535e606e803d08be02626bbc1a706ea073a6bac1a9039d35ce01680fd01fe0f7c6b8c5e70bda1b0a6b7c5cb0d8535b634582a09ad7020c0ca4d698af61c3a6b3c397072a1b0a6b2c07f04c2488a6b1c24d23fd348e40f83d09a3f0df43874cf784de03bc1ba829a99eb10a403a4c8d893a0f7a5f2c061036603525efc035082a117c0368bd7a61e025a5eac1b502892f4e13882a10ca21a343874bcba38a0d9a5e1c01522d52ec6138829a868f01841a34b87819e071a5bcc26324e52d7e328870e96bb15e43874b5b86ba2d661af8ac985660c9a53dc34d01a927b6328915291db06dc47649bb87060f824bcc05307a125ce0a0802d07e1257e40f83d4927715b438048ed84fa45ea475c49d07e123a622f809691af15e427548cd8caa45da45ec2bd0d85217e05f80bd06b92176128870e90b70e2c1e84859805e0f4a42bd18503f5215627f813a90a71f1c9e348518992044a427c38b07bd21261568326908301148b5483f87060f8a41ec7b10e0120de24f80d4906b09f41ae4831a30e)) (q (ReplayFast.packedGroup 6 0x75620d8421222d04c636785030f92376a02ac06500be3a5c77b805500ca017c0988f1d00c23aac07982031e36495402f806500c23aac1b88f05033e018c76683791dd2096416581d501c6097c95482c700f63af40c28e8284bf017c03280cd0192121c2cc8f1e8407017c03281311e3a152c313896683ab018c032805f1d9a018475580c901760fe40e38f1f06f20dc40d08ee91e0a3c6c12c80e30596121c43192a88263019402f841d1e35015602f80651e36015420e8f1c80ab017c0328f1b10de01847558ef70c5a0fec0118013110604cc09885b30b6a16bc78f870f00aa196432b83d322a90156243806300ca017c76680cb0176080c02a825904ca099c7748e511ada3c8202ad24100c6019402f8ecd019601540109273248e075412f52418196019402f802100fe097e1178ede8407032c05d806500be004c06e80e31d063ba4054865106f20a820eac1d504be184c101454b80be01942da85b30c5a0fec29c854b22a90c2e01f830a90df017c0328ef700be01941fd80c9017621bc78e92410a8d4556032805f1fbb17f478884131e3517f620385fc9d3345542be84ee9d2f1edc1608e971fba103c02f8e989fbb101c74bc06500be499c7ee84211d2d499e16087b69b0f160c4b447b780be499c3db840f1df51ede93384091b0d163e3b287b70b1d499e03290e900be0194932c4211ded498e36791c0a4c31cbc265525f8ae6049a904c0cd0196008c0ec920900d14976032805f081e46524b1c4ff12c618844b352598836108c88c524f8ca61c3a791c7490c5d3a1e791845d1d0d49362b08faea497008c00983d50caa0f422a5c02300260f542a583d0a4871084211911e8bfb100478a45f98bfa1ac42fc523f8cb2028c23f523b8046004c328864f07a546c61c384429c83066472050fd8ca2113a80dc2011fd9361e032805f080e3bda434c0c910d2494a43dc06500c2017c2038eaa90d30c0c43487150dd61b64927887b247e018c2ef90829303193c2eb477f807201b41d5877f0e6d04b6097812d2441234e6c3809690d31c54434806500be0c0480d853b08620e7c18188690a121bac36586d9249e48fc92185df11a625144c0895d0ace12e409991b086031b6c1808bc2a037406c92580650606493c926840921d9406e38a806500c6018445f90fd06061bac36c924f12363fcc2ef901aa1fb04cc4874e9186062f0a434d24f1d2221a40319095842e426a748c86900be493c79548758972132a434c06500c6255c92a871506061bb487e924f0db221d44349259247613dc84a49578db60bfc91448779d460524748486f90de21dc4ab852d121d21de28b851b122921be43b886f0a2621d292dc77f075148ee0318061042e3fca434d23b10d14966032806100be3cac75984f71e3d495e33985fca4ab0324929c0bb039d49464ae8201119143f606680c900c2494487e814b0b36402a87ec0cd0192166c87e5251819a032402f859b1dfd492e927924a9127454c449524f819a03242cd524ba49643e2926c05f1dfd492e06480bb2481490e06480bb00c6420c920c303039d48fe03290eca47b48548d5523b840221ea91bc06500c6103c10b9092a46b090414d52339d22085c7df51b18a0a46c4265522b83ea0a7a914c06300c20aac17b522380ca018c90ec5c10bf542de032805f1dee084c85b52158fd6203a8e2d1c506d1484e0d68140861703740ce817b0aa223a418591c8a4170e0c1ff83e0a33701048cd52038036008c014802f226613b2900c49f07e547ee06880c1039d47d606080bf0ced479e23591db871a113a8e4c0f502f605928d6c1e7041105a62a88168a34f01640d092da8d2f0e6c36146938d261c2434b519b81ca01d28c6c49b0736113a8c3c7c10ffd460e0a082fa859b018416641818eea06028a5c6fb0e1d39160d48e44a27f17042eb4e098bae014c70451358cbe16fc31950e78cb2028c1294ff987660f1401840ab802e02aa7e4c64b06623f16141823e9f5701340564f53a1ce3c0420190ee932b418c83e86312109263630689a4918f20e444489bf118e18344d548c79072222446386d9137e188c4e348c79072222406f8bc3118e26e430e81f51329231e31180df178620e445dc61903ea2662450c6d9178520e647c88391176070c45080df12fe057c4638087010a40d2442c56f021e42ba41cc88512d916ee2dd86c7107122164c6888491c7238c7a984591e9d238e22d845d2031221647180df2186031c06280c306c2166c4424f4b8db21baa442c087010a413486f8313110a04cc7fc4e7b870e48824c6ce7b131937e61cf8df89cf7160c4bf4dd1804e08226d5c0890106195423d4bc38e2a1baa4c2c6c1058525be72385a6926715d449946ad8d5a1f1426549478c9e1c3a4a0c43d226122662be847a81bf0c0c4e380df113222ea457c4bb115d24ce32888ce91330de44448083010e094c32b888d8c462232448c53709d1223630e89949113020c0438295227d21fe386825281bf037c47c4873810602142bd8123032921c6332878325b5037e18189c7218621c406f887f010e03140138209018602e404182c111860de41b881c9113215d4439888d1112024c4da8e7b04263da2444c089010e22248348890918702e45e1487f81be430c18189c710e221fa44acda70e4921fe10e8873018602e404180850582) (q (ReplayFast.packedGroup 6 0x158c68c440b883a105c2059116a347468c8e053a78c9e44fa64ec49b0d252af655e85690ad62a6255ecc9d0ae22af29d2d3a5194a15c456253a58ad215ac54f53a39a6215a465653a18c9e4d7a9cfcccf0ac6322a9cec6fb05661b6c36152cb8ca64b2a550caa10abe15945514aa1999615ac550539b8d1e4e667288692a72f0d7c190432985660ca29cac64b0edd2ad62b78ab4a3af15f48eb5393952e39529c8c649074e381a55ac5610ace2ad29c7c6fb22a54e362b0856d19354e2e02983d4a71312ec703538786621df264ac5610ada159c64a538595ba2cac09989dca707039c0525381a63e4d1a9bfc5750b6d2d660b88b5906494d4627e87c1047e18cc13f865d0d25369610d8da490474d44411537d8e1a1c2496a537b85361a4a98fd31f0d314cbe9978698a6f31afc406537785664dd636e82f6a6e71ec496b537181de2e1c14d4e078d92381a9b7c7e90ed205529b6c13326d71fa43b4814ea6d3197434753678a7a47329b1c04b01594d86227869787321a5a9afc7110d1d4d762fc869324ba4b7267ec50f0a4233f29abc63d26ad2a5e06980c1152d4d6e15983490645329e653864b0c922c3a653cb3d0c9a329a9abc6410c7e2c3254bc29b26992a4e54b9357152615a455153578ad615c46404a978ada159c2b78a96a6ab012c05353538c7e18f465553518f8a134a9a7c33706cd4d3624d8694a6971bec1598e38a69310b40238434a68f126c33b4b5982e22d629a2cc152262303a557c50f155d4d0e19081af02e14d0613e8694a67f0e64084918903b14cf606081d8a677046c018533981a20d7a6e5c5790792372a999c3391b854cb602a89288f430154492431d8f420c72957c6cf255d4ca6015802d046a034c0ec531b819e034498d532784ea4c5e0d7835c9bcb1fec6f24dc5a62e47026d2c63d1b491aae1cd81d88d3b15f442292d31b891a6e3e288228c6f1aac34d869d0c6e461c2ad46ab8eda37c48db86aaa64700ec0b9531b846a00bc0ec5311877a44fa987c39f0bad4c360d6810102e14c2e2878894a607126c33952ef8b824ba2975c2090bf14ba636c85f4a573148c95c52e58a2a14ac61f51b9897636748dc84caa5b71c2c34c485381c6214a407c5a9236e203a96cc0cf039d4b5629e85b6a59f014c23f4dc39b8644da966c1a501a94b2e14a8ee887970f2c23f4df18dea37c2964c6430e014b1631d8d4aa57f09dc34952bd8eee05fa95dc51f0a42142c62852b98a3e142c50152b58a2a286a959cd5b0c86351a958c2770ce54abe28a88949acb066c6b24115807e0452953c0eb00e50be638282f88f47067c3d1413b834204ea93cc261264d35ce24f8d72a4b318f493c51d5865e47526bbc0ef1aed17f620785fca47f103c92c51658ac245920b4c19d02d139363018e4c91d303744744e6384de398a734c1ab1cd12f7e3288698912303745ef448d80ba123216dc573112107960f282da9d2f120c74b521383623a0a8b3c1b102e144d62be923e9bef069c0a04d958c7a36526f6c101242537ae31d9134901303644044de18e26459a6efc07d010237b46448deb00fe378498c8ddf278a37dc35b86af254d4aae37d8175005a486c06881d9035e01a294ac0cb00c2008c06681d900c64a5403451578d8a455a43cc6fb10f1092e237824b255602a400c801b045e034c22746ab8d56156a956c70d0e124a6a955c0bf018208bc017844ea553128413b80d4a54f17942ff89a8a54b12746c8529d8e5e44f294dc5370b6d24660ed8208921b14f429c8919074e243294cc2b305e54a4e033839f08614a3e136820e822b132408a42db85b60832946c1db04194a1635f85faa5030de47234a79855a0c8a536ca6d06560cbc53c527f95660cbc5e8527da5a6133254ac561152949e61d38d94a0a7414c93c86450c86329a93cd0531a8a192465850538c7618fc31e8ca8952b15bc2b68a949f373e6c82952758ae613aa935c6dd07e949a630b860b0c423502933cc710cbe31da92ec6dd0b8217d2921c6230c1a31ba8cad2432329492e19382411019490e2079242a48f18943118c68a483180430b861518dd1826634860918c5360e0728d82a47707740fd523780d6294a904c0dd091205ca8eac56523a94556361881f215b17240184ee98e321a5274bc38508b2110a1b0c32706c11d360f1874c9d0712642cc4e518536194c1514e4781de071c0e7829b054619be2bb8717249d19b633680d30cdd258e02680a492bb01f407b8199244121ee28885170a3a3362231c1c91b3e071a163c073231e030400d83f084b315a4231405580c2017c02a825910f63aba02ac055081e0b1a449c57909dd0b1e02a82c7112525660c280a69127017c2fe47b78ac212ec26542c79c8e0b1c3db80551d2e220c0a383fb1126256402f8ddb12ba48ec2a385af12c63ca26edc5b51bb525760a383fb11261384904870e91274824011801307aa0f44925895d1126488c372854492bb1b9c2da85489127018c02f8e51128a043c44949598dca14e443484ff12ba187c4ac495d80c6017c911895d1ca3177c7684e47880e01526edc37b24a935b601180cd03b121be72385aa8f5f0db42d587d50f5d218e32a91528a971acc36082fa858f497402a4267a1fe43d431890ac84bf068427f813680ab096402a4135834204d212cc421246d080e143833106d9) (ReplayFast.packedGroup 6 0x504c4838dbf194a318466d843d074214943db91b90f8a055c425935b226e2e526dfc907122222dca0986271b7d50ae3118cf09b7f0ab437d8c4d187a14843118c7b0e32193c387880d0316055c1618ccb05fa1ff46df8b76a827241c69d8c7d138633cca09855f285e512465d4b2f887211d245bc8b7165e513463048b7916e2cbc483944d189922de59788b7289a31da7e2c15714f122de4888b2f27be1c749e988b7289a316a45bcfc50c8222dca244fc58ace3f14290942b289b0154a24c2ad0caa20340b781f9282e4ffc2eb83b722b150ae36494530e4a4e246d3839f0d9a4e9c6384fc58ace1b2432a857d185631f45aa851f06624e24380839f0f1a11fc0458fc4a61f0e7c23a4b2f920e4c3c66d930f2846244469d8b3b183a0cc4597541fa3ee1efa9f4c15710194c3e4838c7f12224f4c9879429191633cc5918c4d18121294362833127d228aa987c6c9120e31fc9e9930f1612326c60a8c5b1666129419893e914714c3e4838911055a07e4406942b0c9e055c63f941727a64fb4a0f851f28a22ffc58a893706624ffc9879388a8570ab4406815718fe4f4ca158d2d18b61884695542b961e507ca288cbb0c4232e2a0fc6c928a650ac61e4c1b85fe474a59ac2ad10192446a248b350afa0f2c32a88cf12220edca0f82ad1b720c9c0d7816f28b92cd659a8c1b194931568db85569837241c59a8c8b166a326c9e99449166a241c63f8c3d0a3e1b249f68b1517fe324c198858312dd2cd6a248907055a20340ab944f19b6115ca11890718fe4f4c59a8c55165a30441d094550662513259ac457284612ec63083a128aa46e4703843d18360cc459a54558a1a149c517544f88ae241c156880d02ae31fca279455189a1294a2c545da2b20084a2dc95728195166a2b8de51991515e289852d14355156a27890708ae5124156880d02ae31fc9e9945128aa18fc3268b00a8ab4f4ca24890708ae31fc156880d02ae513ca2886c92856514e5fb833116095036156941700625034065835f1b7150aea15876d236e332aa28c4bb0d92115c1d0851f099646e43e293ed087a1df46128331169d513e4838ccf18b6115c5848907289231fc1d0851f289a30541988b32a89b4f4c703944b897233eaa24c907288f1c5418186f18a821bc2a22c7fd0fc61edaa15d42b18ed510ea139441809a0652a1fc4bf0b0646aaa1ec4a90d1124461e5857d0caa24449ff85d6a8771d4c6498ccb199137ae6458ccf19d233c421e8deaa87306a4708c3271c220c8aa1bc1db0bf550d66528ccb1a3150ce33690bea863126422742bb8c9e20349bc82b905763fe2985c1dd1cad3256367930a98ff325463f542f897610f428f83a1094a132c23087bd0fc950b6143836ca857147c1d09388a85350a4326863f163950a66428641160d200625d8800a84f065407380a8a84b367465d843d1abd508621e91b8999712ec8a04c81803200bc1e84c7f990215a42af8c7e990332042b18cca9c6f170471b53d38dea4f4a597cc9518c23464a10852527112c26597863f0c822c22a11d4230c7e19045855423993e193459a5421994a0e8463053ff8b8a170c9ff541b8a42506a1e5c57d0caa027c1e5541d99b614bc515541585ba5072a09cd5f0c822d52972c085003a0c9295dd41525764b94a0951b98ac246e2a0fc1dd28195076031874d27f20c82a0ad41d28365052a06d40d27fd507665f8cd90a32310aa0dc50f0a4a313aa0cc3f10bf1505e04280272755505662f850d1a01504e66385131895502e36886cd17410d269ad834902da247e0a082f0922335b423a49078af6502c1dc83cd120e0ab409182c31ad60c0c0f8880d27fe05b49294907a8160f341e083b9078e15ec0918d6b03e24ffc02a8907123e245449289110ad210f4738890ea82312949f54de58ea6160c6f2540f8d8a2252a05c57b28160ab409182c309de35ac18184c1098649548ac540b8246502aa06c0cb045d502e2bd84f10a8e13bc26184c11ad64564a04c05f00ca10c2a03d3f503520c8aa02c26b01d20a7a192c323064a021c9fc5403810a021c19254018a5e14542958a02a7ff4fe401893fd82de4eaa9fdd3fb0a3a14c462753fb940e146451753f985720aec0184d6b810a35aa9fbc0d301820a7a9fac19501ce073a692c6f70dea34929f9c58322a14fc614383668e9f0c843a786c2a7df0f1c8ed53eda7da18fc3208b14a7db2d3c3268cb4a7d7160c6f29130961f2c3c31f86410c762c429f4c52d10dd333666686410c762d4264bd0f521ca11747cb4b2f965e193464b53e78c9e38329bcd3790bad4f962fd85f727c7127c1f853e18caa4c429efc655271d4f760ab855aa7b31b6c159918386420c8c3a6816d02de460a9ebc2870f121eb49eac7f504364d3c19053d38dee349a9c4c6f727114f463b787ab06d94f369418430999b356c3238b4c9963159c2af8ccc96971bec01882b922a92c3e5878cb10c9a2d2a9e5c7fd0fde46aa9e3c38d08a52c3e3228647161d4f063f787fc967b4f04323864316794f0e3688ba4a78335143258b4aa77f012405253bd8ca6452a9ddc56b02fd4ee625f8554a76f09b43484d178dba17243614ab99572345c2b28ac29573157c2b58ab8a76b1d3419053ad8af24eb29d7c33110dd4eb604f83c908fd4eae193832304ea08ba9d4d3a90abe15a464d53a9994a)))) (q (q (ReplayFast.packedGroup 6 0x1dac3e887bb1b2a0e7c27784b722823292592c7f5055a0f2c0c58b0b18224f62585cb2d16162c9458c53d987960ab43fa89f718fe1b1c6b687d118ba055c9b94c5da86a336a4fbc9f718051fd61e5857d18ba0f2c3fa8b3a98231b6c9ec82ff06aa07a4161816f009e504a3fac3cb0afa1bec9c38c1d182236e410d9311066218f437a86c70ed613f43fa8d3898230cdc60893119a32158466d4c118c7a1bd43639438964b2c944ea85111b4927de6058c110a2227da62ec6fb270e4c4430c861f18b950e6198828322b530466088da517f150ae2bd82ad0246501a912c08924494fc62b3855f199d2cd62be938687970f2c156830327e22cd2401c39f087211da1e5c18b10060f2c68e8cad1a923424522843d1283160c4a05345983e0cc45a143cb8316200c65393d3268a0f2ca154fc58e2239b636d91ea9283157c28b8e6d22610f2e3638fc5128229344ee83cb146d25062af86c72872160c28b896f0b4e0cc44088b4f0ff62502a1cc55f0d8e4c4c595542d82460b0a7e2c55f19262c5450c85831f8950ae9a286c70316200c653942a9f8b145c7e2542ba7a64ea49898b32a68b30544019344a827050416782f6a68b0ab45ff8c0f184a27f4a09843d097e160c091934505861ff417f87ef23562daaa12c4a910dd504e5ff8c15184a27f460493ff8a4636929f9c439050e0cc436387010f1a08fc045876b0f7636541cf8476900715f40c586fb270e2cf440148019cda20029f8c18305854ebe198914d8ede1eaca164de5828e3ff259ecb3d0c76190431e8b3e90072cd40ab86fb0afa4e1c0c58de5183e35345a18d091a3a0cc43a988030f6250b26f2cb3502ae4f4c6f28b2b16662774737c5170abe39bc3a94de5855a1b1c37d857d270e37948a693af0ace157c6678d2b26224f2e30b8c5aa75f1dbc3b687ab236e50b469587531a25453660a8c0f0abe45343a94de58dfe0cc460a89fd181e30a43a98583097e145c3fe8de50fc61fbc25591ab28a62dac98882ff18120b0c08690aea70f19447064ef18df63bc49d553798f1a20929b9d43914f1054e099806b02a616ac40cc76910314d5e1d293888c6b1dac2de8634a62315f429d81231c314b469e08504a47b126c34b81d8a373461c319483780ca20da8a8d4451001118621e84609f8b0cc44b74da5887a0e9c3db91b90fca055c3e08da5064d3ebe2bd812309e2014c40f83d2879712fc1e54ca7a6ae329a719c4bf1c6507a637d93ab064e00ac0f44e338b064f2c3a94deb8d320a2c2184da99ace0f7a0f4c02f098a07a26d3c133050608047f54c4f84f646b23a7c6fb0e9d30fea2b8c3f0a2e2802503d455189e14445034d6d8dea19049c34cb18d9e36a245bc33105061c048ad878d066e22dc11d4b098a5213324d8c4a10b2924de082813e8b4b48f42d249118d924c4a483c337116f086c6dc46cd85122ba21e5c33127e5062e1e588b703162624488418b8796062c3118d3887970f2c45b83bd0caa15f423a8d6d28910f2e0c588b7079626c43118d5c8797241c0c582ad116e0f2c488880d02ae25ec49b8951087a148466591b90ffa0e7c6d393a70d9a269a1e5c18b0796188c69543cb920e31fc0c593d328562c2431184bb055a32e45288cb10ffa0f2a658c521108e1f8c8ab84cd175204349684b09961e0ab43628b0927fe148421e84a927d614843628c0f275e2caa584cb0f19722d4c61483310eda46dc1e5d3e91995062e0c58d37031622dc58483bd27be0f2c32a8deb1abd2c260c58d27116e2c244d8c9b112212c264838cb1055a33b465a8d5d149a12a42918d0f101a055c6f2418b831634640c588b716120ef49ef83cb0caa37ac6964b09831634b445b890718fe2c244bd891096132c249e98ccf1666326c51c8d2b0d9212a429193af182a1c5418186eb0db20aee3068d20831722dc0c582bb079634ec32a93df077a37ae38a8e328577062c69d890719b622dca11890718fe4f4c4c48b3b194a244469c82850576307438a83030dd61b643068d3485771b24198876d22b646dc19b8fc51995062e45b82bb03164f7c38a87190caa4c446ac860d1ac1062e483818b19e6062c45b8cbb1386294c2918deb122235826f5c43d0abe12a49f58d1483170aec48387150abe1bec15683030dd60b0c8b986d9101a0434284815703164f9ca1d87fd0ffe1f8c3e08faf1bd50aee45b82bb0afa0ef49ef83cb0caa38cc38e84751ada2442719d3790bae02140b7816d0b86517215dc55f116e4f4c48393ed1c66271c61589c316aa33cc19886c90eda1c048db87b1284a055c53c82bb066e4fc46b04e33a7da157c45b93d3120e45446458c0916462544198891119e20a74254828725ae1eac719876ea2a322dc0fc91511222008400f80230192516a8a8d3d30abe4fb436493ff22a24dca9ffcbff26262c528a8d3d327da45442c186c90abe12a49ff8523146d4ffe9f68b2b27a64ebc60751518d92157c8a88bff162a2864198852312dd454625d86c90abe10f425491510aaa1fec40885a50a4627f419889dca6e730a45a9931386624dcc38046ef85fe1bba488c2ad282e07e49ff82bb122226026dfc4991ca924460b79312916f244445b862718ed244645b89111abd22de45b8dbf0c4e316a6dfc8b7122234b245bc911116e504c6df93df0e325136313942f8c4631ea6dfc911116e) (q (ReplayFast.packedGroup 6 0x13c435986bd09820e7c02983bb282a36548c793e5104a0fd43d8919517ea4b5c581534f855a07a409182c313ee062c3fa880d02da505c2bb86fb0e1e196c9be859d094212749c4927509e2130402983bb282a17e49a75389a6fa16bc0c5537d8df6062c2bb870f0cb616dc9abc1e913ee0ab4091880d030a0b0c0c585370fea15dc9ab8dcb07921acc35e84772306322416e85fb269d4d5e156818b03d227dc3fa8123058614dc16781fb005e07740f0832105c24d469f2934fa48235824fbc18b13ee1c4c9a2c2ad02464ed24fbc2ad024620340b689f7031615dc37d870f0cb64d1493a84f10b6e13041e4859d281a034c0ee9396a68b0ab409182c303164a6629c830499f312ec25c8cf8a35304cc80451258d9e324a0f4c61d03d1408e36e85f6a03312e48d44da58c2a33c20f4c2ad03d12cb659687b685431c5c9f441e983d20a8480c8d5f1a5a369465d501983d233cc150cdf9054220340b6818b0aee1bec702865b2032187c63b5019a6fa16740e080d309424e62150c9f7101a05b40a09125054240646648da5192540664068157031615dc37d8e050cb6329c25f9023271a369450c901916f944960c58e6d8e2639b280cc4bf02ae4a64099858126fa0f3c61e83a520324bb42108ea8a04716f46048b2319160cc421e91410ffa1ffc3f38d95073e0e8c62693510a7a117c2168c8922490a8664d8cfb199e0e9c25c938d0d36132a0f4c1e91bf20a8262acc550ed937e60e1818a85430a846af4d6d831627b638b8d6c8543062c37d8d1519e612e4150871713d935b62bb914a85432d5461583311a4a2d34363818b0aee35841438d2d0ac235b43b787d10f564d140ab93f283d3062c0e181e91bf215846768561031615dc37d93870542313437d818b0aee4e1c30b8cf0854333c46048b23050e0a8432f82c919d11f6621d87d885431c4c2bb853d25aa06ac0e0859d01a6128415090d49bf3062c2bb86fb270e349c69593cb1a562ccc60a82870e2615dc29e92d5035607042ce80d309420a8486a865f1a420b2636c945083d3062c0e1934f0df6062c2bb9387167a0b240c58ced03d21b6c6fc8c25169e4d5c63b41e9831615dc67681e902ae12ec37b87130d8e30945a783310eda4e248db83a50aae511463b42c98df6062c2bb9387167a4d3ca27902328961b2c36d82c89bf312ec389857725aa16040d58e110b3a055c0c284990aae11dc6fc87fc859312ec2de86f70e261b1c2bb8c291a262d4c9d78ba9066235b496a876f0f9216043d585050592392aa25c6fb031615dc9c38b3d269e408ca279451275f30a45a98c7b26af0cc49ab50238dee062c37d8577270e27dc30b944b0db21b6c33687130aee4ebc5828b490a7a4b5432f81ab02824e1481153af8d8e18049d78c22a897513c0c5857703d2055ca288617160a185ca2884bb0dee1b1c5fb944b1ad95146389853d0dd1513e37d818b0aee4e1c678944f0db21804674544f831615dc0f481570dee1b1c5918c09199235b425f944b8fa24fce9f9855aa69f062c0e1934ea89303042ce534f8df6062c2bb9387269e1b6469086011a554d3e0c585770df64e1c59e8ccf182a512c0c586fb0aee4e1c9a78b32a88b160496a534fa7a60cc470383a503161c4c374853d0c32315a9a2d34f0645304625d84bf198d0f2e2bd84ea877f461c8a0418b83160efc698818b077e352415683bf031651249a283cb077e062c1a4880d02ae304428a944498232e6c6848d1d182229129a2c3bf031651249a254458a5e28c29a2c3cb0dea0efc0c594450d8a4d143b788451a1244f452254498abe3472a22c641168550ee28a8cc0a55f1b1495743cb877e0f2c0c58d4e877f0ab41df50ad8b8e42b2a1ac651077611d2a16cd17006150ae28e8a40a8270ed427743bf8c3a0efa9fec05307a638ce01781fa877f0efc1e58d3a877f38cc1df4cb18a2a32c2719c61d1c6515666ca843d103646dc2ac4e33824620340ab82c307964ff417e8d2d1756294c7198d14982312fc60853fd87964ff42af8d2ca7ff304c1988b30a7fb0f2c6928b4d0d8e30ac9898b54877f18741df525986be09f413c85f8a2cb4c4c59143bf83160f2c6a783cb077e34ea411c65108fd0d2615689f706910efe9fe942b0796062c1df4803874e208c92c43bf855a357c6968a5327fe32ec2be94131ac2185c63e880d100636e40ee822f01a607ec00d809f077e076423b4803855a294c9ff8cbb10060dc4161480382ae15f40c491650fca1f7c3dd91b71b2a200c6ce542ba7fa0f2c5aa83cb169a1b1c2b38d25262630aa5a6c64b0c7a2d328b2c10d22ca294a1a4cbaf05fa1d341a454138e324fa29fec3cb19e54c3e97984aca2a3160c9879150963b192c31e8b1c945f14a42878a2ea7d319449c753d98fd6210a608c6d7026630429dac30505854a6636b92989823160c60852d18dae340a94cc1331821317629d8c5a8d371a6c92c4c11a5a2155a596c69b1b291fd617f942c87970f2c0c58d310fea0f2c69b4b2585664ed494c4b0b85fe45c23facb0b0fea0f2c15683030586048c8b985091a3232946d28cda96171bec2be93870fea0f2c1818d390c02228469a49f780564ff23fac6c707960ab43fa8b250aba15ec4fb8b0b1ada1f4415693e918b92c963fa83cb164a50ac0918157183a2cec68c93a9066218f437a86c71ada) (ReplayFast.packedGroup 6 0x572295c5250a3e506c9f7852a82bb4b740a28efd209642048558fd121ba40240a3815c86e3061c0c8837127e30ab4161437186e229e29f7c32d0d8a09fc50d9429178f08748a4452b8a562f1a9e4c38d006114ae290852aa6f703cc09b409d813a1c649e481c326f54f26327857b02461c3c35c84ef03f20f1c0fa93c901514dee04e87192336193c0c985490e1e4d5e95d867a84eb09d411a531583b201a297dc2f705e606cc0a0520185820c425e9c0bd28912ede13c820a84b309f433b416b82d64bea04ec1f517a602742be804b176e0964041864f265a4e6490085d6a5f7069c08552018d621adc23a86ab247a034c9bd4afb95f62d52705cbeb06722eaa5e9c04b03ea09649d393f101512ede12c864f0b86175a57ec4011e3917be9a68e5484b3096437d864f1bd20fce0fa818a84b3193c12c871703ea4c5212cc04d0106096411b85ef17a64cb42f7919b010601341f98259046e2edc1e892bb0cf6170404e839f22b24e6470584b70d664f9457e92fb0d252bf62f8919527fe2bf2834d3571fa92bf69e99265189a2bf463b4e0b82320b0c71b8304976f096411b83b701ce07aa2f7c259046e0fcc2e0864f009a020c28485490af60f1c1dc84e509ae07ac05d80bf017a0304074885f0d261a64381823127de509c9f98031273204043618e370d9617bc5db8bab17d6357c65d90691a592ede36291c1108a4f4c11b93ed27521dbc3e9c32d06622eda12cc04d010609640fa87d317a70f1c1dc81eb017607c49be4b15a2b24e6490047d39c1609640fa83f3009a466ca0083d1013a2c542be80711b5a2f4c06987d2962b09640fa83f323365004349866907e22c52a00c38b162b465458247d387e24d7212cc3f30b82193c026839f0106022c2848549078e0ee426b81f503d602ec07486990e064e6436186cb16aa470442287d316762d3c58a8b33087a09629f9c02b23c52bde36e93970d850fce3278af7046e0fcc38b93158d324c7c98a520182320b0a1f9caf7046e01349f9854923364804074829b0152034c1db83f32801480657b8237009a4fcc2a4919b0d2647d405483b7240250068ca93faa7ff0cb41988baca7f731c43088c7ca7e70f1c0f593f181d24fa68fa8692a7af00dc03653cb8c9a08fa9d7c61118e14c461c59398977350049fd452b8a562ee2932d3f12621454617b8d87820a1b0a57ec6411c0d2bee6af821d17d52bde026919b0c9e07d457b80e901520a6c23580cf1e4637a40e74af9880e499257bc69315ee126c8f34af78c9e07d434c87170e161a4c026919b0106229c8fa80a9078e0edc8ac92010232151c2928d87232a055c57e8af915ee454457d539f823200c29ccc2af056200c244ac6c5281622529cbc2b5272d1496292851ea72f0adc01850758cee1a4a76ad39720ea086476a5397842a085c7774d87a7ea47ec6c3538d84f6082a8f0d1e100d1361e067867684b315a46c38258a713329421e8d189b0f119c252863f18ed25ee4c48d8712f54df62bd91330062046c2754de98aee37a228fcc7d19e6147c69d5357a022051c7854c3fa57230fa9a8ca39269f160c51b52ad83261c3a912c0a31131453636d8da49c0b15dc70240fd81fa03fc3614df98db217ea6d2c2b705e527ce4f9906d042e3b92598c57d1b0129ee9218c6d0c2231e2516c9c30c22269a4facba906722fa24f9c21504323b221a5c34b14f51fd62bb8d9e8a1b27cc3fa85270a1a27d24f9cc0117da146c4f94a1da71a4e7a4e7ca1d0a1e14a451647f593e214445f744338026008c02f806507ae10ca30ac271053d0a866fc818b054218740c581e90a12185459892250566505c2bb81230fea0b0c93a84f10d661af426083c9282a4d4230ac1e9139e3694294861514a1273e9128b3d139e07a265ec49d08692c5e28e8a26943b287428e8cbc939f14240c589cf162e2d52225c44b22ed2c5e284818b139e34943638c2b1ac233cc1988d2d0ac245324e7c71323a114c623d844b9b16112c8c045258a62149429489ce8a632bdc29889d09437286c29285291419286e62485311449146628c8b170a4a14c450d4b178a3231342948a028a33143c28c8c4c93a72c5c287852913a52c5e58b851d13a14a66956934f25314b5e96b934f1426143451b534f8a4e144462952d7989a332428d8a2aa55b331c514851b18954a66508850d146948960f48509055a062c2bb81bb1c22061491280d30b3a16dc3848d8b08f548961af91839b6a36e27d7c435269245aa609c6cf1a252fd63688ba8966315dc1dd91dd09e213045988709031e11fa598c5770b6e063c8c08476914f01544534b03a5ee10ba4fbc0bf017a0d7a412c38b07e9206e24d922483d3062c0e181e88c0b18146aa41e98c3a07a40c5881b0e2e4fa437d85770e1e0ab4091880d02da4bb441292750d663ebc956835b086920960f48123103620940c5871727d2329c2bb853713ee4ff427749f783160ab438b93e90fea1acc8c1833727a630ac3638d2d16aa32ec2b19438904b1bec0c5871727d20ab409182c3253249d43598faf1b6e0c1240dc61d269e062c0f482ad024620344fb87f502ae15dc6af8b0317ea49d427884b7073e365440d88250fce46dc3d88b3122822c4c96b8bfc9663304c9ff8b3127ae34a25fac5b503152c0e0c581e913ee0ab43fa81230586505c2bb935724ea))) (q (ReplayFast.packedGroup 6 0x8eaa47c22d064d216600c8858a91b0ba41045439805e082284bc579078e13a272fc4a11cbd424e1009438a0e34ab4239865703d5000e849909720e2000c7b9548b87ae14dc1e9548780ae521aa44c289163d521e02c805d1d5552162bb81708f0b15ec3c240e580820392a41d315071a01a2a40c05109d151fe25f917aa8fb15ec277541b8daa0804a0d4733862e0ce4399511d8af213c284cc6c90ade1dba848d11d2122176c84c511d8bbe177488e4d559aaa184430e86231a7d35566aa8d4b0c1a35026aac6070c323552a3dc61f1a9537466e880d4a8f3084c7f8547784fa19caa3ac02907a515662b18558a8e703dc09b54719e3e154478c546f870e122c1f1546d806a01b25b7c6d10d9e2dbaa33c01728cd0c661548318836b06d40a1546b80fe01f47ab5469a70a024c5be8a190266324aa33c02d07a5436683d82cb21b109ce32b85d683c7078c1398208a8cb069c9fa546381d6073aa30c49707260f7aa2fc2cf28bb0aac17e804f058550c61c694308ccf1254333545b84f6083aa2cc1b302850d2e1a58db91cb60dfa980c5290ade503a700c5831c011cbe3979262a513120c2574b398ad625ba590c5730e2e4a6a58cc2ff1c35275609191d293a32c644ea852113a1276e5908b390a46276a58cc52f0a522c623e7c57908fd1e1689984e88f030bf48e94635865e1dba2d0c05326ad123e3638634888f0cbc43742e580ce27ca115cd470c9232ca113c22b0315026e1c3848b00ba02040cc93b326420c54944929108864c040af809a844b194432c829c800f038c2d040038c620974247845b000e08e40028003088a08943c287ce800f116c11c863104ba038c247800701321cfc3c087b3044e057c22341e583ca0f7c6d4802f05ca0832a2bc1a109ea4dea905c4912415515624284f72415514e245838707c1513e08091668eaf00dc3ab4855834221521d4c38307fe13241d4544ba1020b2c86e5449a1d613fc804544582be1d4aa1cc2a905a550d61e08980a347159c29091a2a8370aa419c82d2a82f1b749144df98b8201940318df8a82b193ca06c3c1227d362e72a86511b15502e2f8938ca7770ccc9dd52d58aea4b52738c55f1ce149e60cd92789663028c5984ab58af250d2550cab5154150063888bdea7ff03e46fb53fb991201a2727c02f1c9d04b602c812c8e3f0ae4190447980b21c7a23bc4790e1a11da9f9c415007201b2720c07d1c814e56363939485270a4c14680d4a7df010c03a53c98512456a9c9c05107a14cbe15882c28eef159425d810f099a1ddc8ea4e5f84e2397a972d32f0d1d4abe7e88efd028e402291fc0cf01a219ca23ec083011211f257ed23f15fa3c5a911d123081e3caa8fcc66b0d2547d613d8690a3c31acc35a810a96b7021404380c3018a2d6c97240e581ca02a28bbc5c30772175a496c5610ada24b2705c6dd0bf502760fa809c9c1315a49574b1588a601a207fc0ff03292a5e05f92d8943706948f14915856e478a3d0ce0b1855152672a80688a4b00c40b783248a3f07e458a415d83064dca04ed1f50a92142428f93a700a602740f8812309d635ac35992232265027628f85490a1247d40ae809d152e4e9c32780530b8227b42928de907a2382494a92ff00d200a41c58dc106b209f492e4531855638e228fc5490a1247d4327851f024613ac35c8de923f21e8402a89150a2a243a28fc5490a1247d404e864f0a3e2a5c292c7170a6216da28fc54902ba02743278a1b0a3e1c5c4f68de903f24e4c8c780690aa6003c29285e2943715240ae809d0c9e2a5c38b89ed1bd2002c0fc93931436463c8f080690c5e154c3938721001e18c42928ed8952f4aec2a4423b843a08ea2a4c64f0a921c5c0ae809d279207448bb83b7152e07629e4c64f0a9227b438b815d013a37a49c9806910be003c03992a18bc614942a95253878e11fa90cc6f70df22f622a4c54902ba47d404e8123032a069492991f9a3ea048c6b591f91b9e0f340f8854726f947e66e784ef2157130c8ac4dcf87721304277454982ba15246158cf31a761b242b38b551a4a357c32093128a9347d404e864f1b9e062c39392190a9211ec8fc45498582152485590bb1f2a08e495051f9a7924e9c8fc53c9813a47d40ca81a50316467c8f152198c9e4f2464e9218a79338242e18452a78b02e406181cea6af02249e452cb82de04640ca52a18c4e2c122d5c5670b5549b607781cea43307642e183b70bad483e39485f8a3f3189c9fd41ef81a607ba8fac70b07b215dc6e7c15d01de1e440e748e9808e463a40dc1f70d1d1e4606792188bdf0cc41b8c32b15cd003e42f800e83ef47d45d841ef81820a6a0aec1c30e320d8c04e864f0cf205742bd914b0e1e0dc411b8295245a094c0fb81ef00d24c6411a93c52652463c21c8c8926364d3493682550e42478c2f1854d0e8216642498ddf2542095c3c843718e32193c2bd870f0d7206fc0dc80730aa60dc42f1852500d2373c2f74525a41e47e411c85e086e31c643278291243e01a440d868e807b00f4474415d8e320274327815d22961c3c0fa854906e24bb433d85e30aa6149411c85e10e4f077411943718e4e4d5a0aec09d0c9e0dc40ae829503de094c11a8277259505760ae852b8c9e1c6434c415d86e215249768187032206e42be855d02f2394c1bc837527a614ac16191d30562) (q (ReplayFast.packedGroup 6 0x194c4684011842222744d780030432085c00580c5002a021c013801104160824095925d02b2074c45a821d05fa136c84e41d3818e0314444867282b307d40ac415b897e155a0acc0c50172021c042829b116a087484e9033058226d2096c65d0df226bc09689b90c4a249c3b593e10e5a50f449a412d8df222245e388b4825726bc001821900ce2664363861f0c3218f449389b91266261c0488eab120102462b5832f0df24f42008c89d00060244095812d0022020c0438085204e3da40bd82c11f7904b60448083010a3dd4817817b08a104ae04180851ee640b40bd82c11f8500460018083010a103c0088f5502be25da008c3870916088410e821f00ae030c03c8025010a036401a812d02b205cc04c87430e720044a36812b02823f920acc08508b640c2096c15902b64882048c0570112020c03c8087010a41f47b6902920f6418c06c803502b2056c2458387043e08849104003818e03140438027025a02440e9820b000613747e289af134a23cc0fa88b5043a19dc3e6400383a60f8c048812d0f961b6c001871323d5000e46186db0602031c0628671000636ac38591ea8007009c062820b0006268c47f898312620a242548eea8007000c3c48ed68007021c3e680892122020c04285dd0bb6000c81647cd8f9a17742ed90668f9b42c42ef906a8f13177c79043e383a602441f18fc5138d1376043808515910f8e06280b905460c043e541d3812204b406280b924ba074c915812d012249740e9827f1186031405c8087010a193c9d3868d073e1f3414d830126b60bf415589af116a23cc1618641043a08ec08685e10f121c3c71b87e30aba137425b84d1129d074e46183e303ea021c7e28849135e23cc45a821d1db20a0c48082fd1db5024604881d30f9b07d409647cb931a26e20e9c0c501720a6c04dc849118d02460488849018a030c4638356812304b4044808300f2021c04287cb1186074c43288dd135e2404a0190c311e621f419c8ebb1dba39fc7838ee71d4e087c10e822101b6122c1c3819901ee026c1879221087a1dc404881648423212447941d3825a230c3e689ab018a031c33b80270422074c46a47cd818a1f3243ec087010a3b7c4b08ebc83a7177c0e947cd8b821b6448c85fa8f97020c04394031072195c129448d8d6a4a12096c8c302590f9e424835c86c33944347412d86c204b41f3898f134a3f1430c89a287cf181c4ce4361825a21f41b081d3818a031c33b80c5004e08440448ecf010e074c76b85db133d0d862ef89aa83a73b143188ed6825b03140618087010a04b40e986b50dba0d820e9c48d03a604b42ec887d018a030c0448087010a0f9c3e585f50d7e0d8416287cd11e23c9427f89650c32256a478c08300f2021447886311d163cb40468ec291e3021c04288f11d6d1f364c8861913591f2e1f383e28bfb031c062925687cf04b406280c3010e02141f386bf06c22c644e343e7825a031401385fb291a17ec096891d1c36271a1f1c0c7018a19ca0e9c48d03a6030c012814083a7176443e8089010600a400a80851d3a39d47598ead0aa212440ce838703a6110c3e587cd24de1dc41f383e3239213cc1fd84011d1a3ac4754844989ca0f520e9c0891d5a020c73a845b1d5d04b62ec887d0112020c03c8087010a271c78c90c3025a12346c484491cea3a847598ead04c212441c38eaf00ba03740e9448d818e030c2ce44499e3247f4861812d0bb2020c043808508923a247608ee3062612343df922f02c205ec1608e9a891b0224792838709160f8c2038f28889313fc4b6412d8bb202240418079010e021473f8f071d763b740968ea7011a3c32096c0891e0e020c73f86d90052005409682c9234a0f542fe8f0308ee1174485412d818e030c2cd408d833203dc1c3848b09fe154409d848d08921efc3e1922f0876462c0b48165088604dc10f8221011a024409651fd8db2031c06280270dd61c4433992ea9e331b6406280b901060054043802706020bfc37587090e220a8c9784eab802a222416749718e12094a468c8d1133121260438085109123c607b813b1dc522ce45989ad043a23c2468c619137121f643e88d1138d25861898f04923b03140618087010a0b741b048d1810a3af40438edf01123c6406380c501861b644b082ff0db203140438027010a08242fd86bf11a20c9c06f48d1818a009c1048ecd010a3af40438edf01860094193814506ae3aac782831323f921f643e89710c0e2474062802704163b3410082ff11a125c63038998926700a400a8933086a522c218491d810a3af40438edf01123c6406380c5018624744b0c6eb0e261c44339859b1e4251c43188970923b031c06280270db619dc10888d59e421774766487d934a21f44c7861f086a247243ec98f0186009430c89a30282258443e8ef71d5604cc3728b1911a9386629d8e18a95719542eb54a98ca63832a53caab0ace2b0aa52c3350ad61dba9bcc5b70e1a1a3a2e7c64b047e4de42e7413981e604e2a51d2270f69457e8af9452a9430374a29845b11a54fce0cf937a99a703849f94a2399a614bc5114a3b8a4214a451d549f9cbe1a3aa4ec52914611a463358690875300fc1d45351a6a22902a4dc6dd05f5516ea2d928f0d2152660d28628a92f0ce4a4ac6f90656456aa49c39903b1524617982f7036645440a0423b865a) (ReplayFast.packedGroup 6 0x28bc50f4d878a424ad22cdd1910b3533d610e83dd214d30068128f2d028e3f8a5e8c0cf04152f1e14a837e9633235420a8f1c9323018c4c84b0987764472564c3c109da1af44c04a6b86624e5252cc28b0d31276e30e8d30937f005c08c94269373529c2b7856b19b126d60189133076a51f24d6c659031526ae32c9224934b1afc35882f29347121c0d187c6933f09f4730477381d2012c054928b0afa36b46ea829e8887010c67a4315890e037422d855102ca1dcc3b883150e8a110c002809686131544184426d84da4b743c0829a8c131824726924118f12676120829c933316bc909499183b624b24c7c5d907c9263628a85211801261e1c583f093070fec3944971857a24b2332d2ed1ce608643328f3692db19646cf483784e220da332d2ed1ce619946c782171e663ce4136928083cf079c105496586ea0d7a4b0c04722d524c624d8271126120fe24283fd107d041e08381090be505a618381688be717ac2f986c292bb1224134927292b710a4039494f8f1e12b2332c6651e664bb410b8e7290ab0ff44dd473386561cca3d3c70d0d3119964a792ed0f4e3d1c79786651ce51e9e79780bd019e076c104940b058a3cfc4208e73034a06ac7218f4510aa1d9499281db0416502c2ec8f3f0922103c3d3494f819e3ce41718918929715cc27746659e72016433280e11e851e9e27f83e48ccb06a479d826903563d1424a81a51e6201f40cb80cf061e4ecc99b87a7129619942ec820f1fce0b1493c8f349297033c33c91611e6e1a047a1493f893e0f7a499c209005604fa429c68110a5040e0818d869263017c07680d4925b207c71f492b894219ca493c0bf018219d248ec1a91c8d24060718687096523fe13b934691fb09ac91a48fb8932524a47cc42700ed23c622b844c91df06ac1ad48dd884e01d246ac8d51e2e102488d48d587fa100c79348d1a3a623360278126918f308c5f183391741230e5cd8c1f06722f7245dcaf315ba0ce457348b393d24d644fe48b1981230742908c2a915f18445a448ad93a2276a16cc2d91fb522964528fe108ba3d0a452c45f08b23d021c1c3831c69223602983d691130364897487d88b24a22436c0e1083e12cc433c36500d9219697984ae8fc700341f047cd864e06bc19047cb8f9639f410a8e788f97085c10c8f6a843f48cc10f82151d1d1de65c28bc906723022396cbd1171a0ce4607472597ee0ccc1958a6a8cef0cc41998a588ce3104c88f45fd8d8a456a2abc5692849155625c850f09990ca632a8328891b1df43bc817e88a312ec08784cc862f44dc8da831687cf08741f1c0890106021c04280931f023d5c21e815f11dd0cf638b8e2a86770f0470982da865315e41e3847c85cb15cc29b8dfe85a314dc93a4003818e031406180b90052212416881cf038e0b94001864f06ba4c546f44003800618744ce42e58676030c05c82d1038e073c2bb8d6b02460f8c17281f51162043419486f900061b1419e886d11fa23ec452852909760cb46ec43e38112020c466433d85a2030c05c81cf038e15dc6b5810d02460ca419581f511621be400186c50e021ec419e894b040622b219ec6f9065622c436287250fc60cf437c832b0d8a1c043d88203137d0cf643388af16110ca642488f885cb24b449f856312550b4601382d1002a07ec04d878106520b4417e884901720224041801505ca45ac38c864f0e1e01a41ba92a0867722340014329818602e401280150322497c0e442e5817200548b580c5053e000c043862311663b6c10c909c85a3000c44481f51119000e00189c6844310f431f91b90aa90756328868e8007000c063802903aa0f7a10fc21704323efa0eac1d504230c0c45041d5a78a000c0638029138e0fc416483de83a719648a941cd8d6a1afc2fa412b8c8e0b4200ec1471f9d004682785df2055002e20781d48007000c0058011003a04ac0a2c6db018a02e4041808716320bfc15189710dd504ae00e86db0022031c06280b9002a009c14d8b1905fe0b940fd820b0ce6497200ec011003a04ac061812d8172071a095c2c1011b030c05c81cf0aee35aa03cc0c30172073200ec01d0186031c05c80c51ba202240418079004a021c042812b028a167433b821720c6420c7f6907d1eda40a483d90850bb60232095c6d91c3617f2008c3010135002e06380c50186007405c8087010a004400581c3025623cc0c584dd064e22246e8848d0f9504ae005812b111222ec4dc412b804e03140e9820b0006085c4d7800b025600440e189870432005404388b50c82087419682fd0f020b3c707812324ba253c2b3812c83a7000c10b89af001604ac04381d3111222d410e82fd20c5074e3e589b90dba186490e899882570c1c02b80c7018a030c00e80b90112020c04380851ba2430c06f907d1eda40a483d90631fda036401a848b070e088410f895c801726bc001821700ae031c06280c3003a02e4044808300f2021c04289010016374446e884911e6430c1ab833920ca40ac7b790891fde421c110821f01b200d40cc80f7091639ea005c901002226bc0018219042e015c06280b90112020c03c8087004e02140ac832911e6002c14d88b5043a418485190a11ef2427c105840f09160e1c06c833d06761764938400b8016031405c812b054639446f493c482b3031406183e68257020c04382530cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b062b485711581409e6b082891855099619c831882e70ce453340db8076036c0b9426184ca09848314b8d8da22e32812c57916bd1b5e36b8baa88a3158422844a58af61292046c303011908ee320823aa043158ca3f40078912001a150c5cd054107a62e681e89b5f15ac6d75017891646c2771c5731dc525b62ba896c90ab121442a4fef848650127f2c247238d24c604489309fc315e4a094fdba45a4a8270cc5791c313f3e06c946c9f87126c9584fbf8292515a7dec4f324152d6e0148b5a9f6719449af4f798e264b522d4c18f0b5118260c186089ee701eca3541ad835a48127b7c6af0d6e19b42fd849f191251dc0344e4f8052393a64ac6c919291ab636486ac8c6f1bdc31b4f6b856e45427b4c6d90bed200e2b6880296b700545ad45198a324a62232c56908c9345e15a8d169e8f1ca423d4f458e324c7a7a1c0e71b19256607389589e37013c8e54f11833251ca3b9c24d0ee521c6026838d08d60f4a1bbc3770e1d09de13b8db48347068c4384b198cd20fb49ae48d596322354206840507fe3c5258ccb191e2210642088f1a9e23445c20f8f1096332c6488c4f418ae614e438985b69e7f048408d90ac9e7719541de84749e731c5c9bf4f3784f2083a79ac61d19b935a63298d689e670ce47834f319e62062a6e5c655078e45dc4c086bd0b8a51f46e5933a9e6319649c74f2f82664082792c76d25460c6236ac6d521253c8638c829907b13c7636c92ef243a09ec48c4f198d9e468a789c437109e10d22cdc1ab0b3524ae2e0921d0bea09ec4954f0785521fe26ecc6c91bb13b8e29c84ea94771b2451d4edf826614447db4edd8cb2452a76cc33327913b3e2b7810f253a155258ccb19223d2f1e38c8bc6951718345454ec39a56057c56a4ec19ab2358432f8d5e997f0cd40498571188b451c11f4c438d8e1b246224c3f877a260250fd49f0d31281e61f8a071886287c28d8cbe8893014422441e785ea0bdc13c81e69d7b0d6486e4ebb83c636e419382791d6b06bc1af4ead86b242ca755c539232d18ce26090aa877f10f41df863290771be4154883a9d531214257438380ba0e0a750c51524c529a663e8c610a2a314a345c68d0d161c3a52bc6bf056e0ad47fc898094ab29a452b832b14a929a6198832d14d13a7619a832f15c93a6e03293109d273c5422d8f129d1f238c80b48d381ba00d446993ce9cff359c1f84e7d803200ac0934b87817e2e1a73dc11f023242b231ac6f90c6939d60ec84769ce31c6c8a54e0986722fda08bc4c9022d32d60278c5d80960652437c6f70aca190c3f74813855614c4a1647ef865e379c8ea476b81f605c2304c0fb034a05c22d4c0e70093012405344a58c12129468a84e30ae6072c38583030a070b0c35a86ea894b182427185790ae614242528c9b1976329425f85831432306c5be91ab0fde204c70044a58ae6140c30484a50b5210f43b58d3b1282294a3b5c53b18c2250450945a998ba34b2252c50309c615cc2ae850907f61dac43785470b5234642528c1b171e04cc65a8303039532d616190070ffb0ac409f45a98b52160c3098d348da7359c1fa45a9897e51fc3fe87fb0fde20443698d35094a16a2437c50914724d4452484bf28fe4f04369476b8a0613842b9870d0a1244fc3b5861f1a61211e72181ca8ed712943b5880f8c3e34723b5c43d0b06203c89845038c12140c2bc85730a1234dc65a8d271abe14ec63b8a4d1a1e12942c184bf0b52204440987fb0fde1d4c8d5815702be2e945f3935b039518262b986091a6e349c526876b1026211c89e8d0e8ed714247008d0e8c13140c9e985790c121dac8928509238215cc2bc938927a61dac64d850910961f547008c928ed710f431f85730af24e2427185090ed62e3c3c08c150666382467d476b887a157431f86d1281e39d473f46098ae615e42818e7b0c7e4f4c2ae85090c12340c367940f0ae60cd459d81f513b518269e985030c1228e47388a368c1315cc2bc8e7b0c7e1574385870d0a1239f467d8609066a2cac0fa86a18c3a3422304c6c50ed621bca0787c10c121a8431993691a253a2e2b985469d1318746354e7d8c7e39c473e8e7f8c3a347273ece751c1139ee64d8ca51ce2324a73ac335117b07d4599450395a2140c56385bd0ae615e454f8abb087a2b142ae870b0e1a142455984bf0b064fac11084a90cba1a3c56a45038ae622f456b8579153e2aec21e8ac50aba1c3473a8a91281a2acc56684bf0b0616fc28182209ceb22f43138ad6917b15e454f8abb087a15cc562855d0a1214ec54894111565186e45e86ea8c1f4e6498a86c28c1312a44a08c928c0b182493486050c36183c69f4605a4d218146a5496d8d5e25b2302c5cd24d21812739c02f0465140e28a86cf097e44c42c187fd0fde176c28143838706124c93b4e618df20cbca07439b8736114a72ec579270d393632887172285123e31e848e9c871c6432982950d3138fe1e488928d471c2c23f469f8d461a7c2b78dd89c6b0aac17e878106fe0bcc02784da9bff0e340ec4a3b8ade28ea542c56f150928ee0878dd890f721ec6ff85290a5e32fa511ca3b144538ae04484991cb9383e384837e9bff21ec680887b0a46331a6e8c67d1d69363e2c18d12945f28bc51f8a290a1628d248ac2b31229361e9578d871f6605347524d87829605247494a2f9b0e) (ReplayFast.packedGroup 6 0x8492781fa83ff220c4a8801f138607fc4c485670a5e008c46f82d30b4e374c086878085a7008c03280610a8625a417e944883ff007c4c489c30a5e44dc42292d31312159c032805f0a8625a4217839f100d04be15481ff067e0b4a00fc01f025e390c011412f825e16cc2aa412f803e008c38d929500260084497401f804604bc17e80230e364a54031805f08a2007c387872f849e27ca00fc023025e007c00985730aee049c3c04451819602ec14f8450825f04bc46f445180c6017c4f9412f910604bc2c085550a1214dc4e186d1226e210c3f5896920322542097c12f00461c6c228888f0e5e259a101c06100be080c758488f8046018402f89690a3a04cc7588379040511462848537113644dc42292d3112e24f401181c3111e11444aa48978a1244dc42292d30a6e008c31189492162070c44b489b825e259c0998537129a008c0318061003e004c46488a70386226c09388d9821e3eb2464c537129a008c030805f003e004c0e1889b024e043c74648a78a6e25340118061042612f41608fb10386043c44d44bd86f2008a097c06300c2017c2aa88830b5e04bc25e8966825f14dc28483fb00c6018402f9137025e12f60998fed042e3a92097c84b0ece2114969859f00ca018449e88c9114e04bc25e900505962362097c12f029d229e011810f0386223a25ec59f0046007c00984bd114e3f4a46cc023201e0dd485b48c980ca018c030805f1fda41ec7649083025e051c25ec49109791ab625c86ac917f024c11f48a78386049a403c51110e91cbe01181c31136018400f8013222e25344408127021e3b7a32bcde51f99080e031806128f23ff2011c055252a032405d80130042008c92a81fb0cae071c10185770aaa249431189230e2e251a101c72f0406008c02f8021002607ec92a929500ca16cc6ed84310baa1c3a397c6570176032c011829b0042080c00981fb00aa24943118ddb07b2248a32bc0210026008c03180bb01960a6c0fd92551106080c02a890300c20bfc6fc86570a7a22fc48d88a71b4e243a32bc0550aaa24a2219d1a50a721acc93a40238196008c94a80c91c8d008e011865309f64952011c20300aa4a5406480bb00ca017c0118433124649540e38577086a376c3874433804607d405d929501921cbc31181cf038e38144cb402384060154384870d0cae1964160872f122e264c0118623132d008e01186b30dca13ac219472f8176015406481cf0c32181c30e892313420b244db40238046004c374853b0e5d162e1568e10897b49342c5880724de26ec1f084bd099d230609190ca9157407480948a38cae3812397c3d7281102c6058806c8d97143c397856f22191556032805f0869080e101888285ab512c8044203a1b2270c10182c5019202ec0e388f50306240c065835f14f20b5409989688407032405d81c711ea063c08681cf22564364481806300c2080c1789229282e0cdc36585550a52147449e4555a382211442692d30f620da472586ff11461b842aa895491472514455860303ea250a101d2951a82232446289e1238212e4422884d25a61ec42aa84cf0ada0e7c46090891c9a228c10188d891eb4fc48e988df1206436406480cb06ae270c02f82d5003a04cc39642d585aa23d2895d32d019202ec030805f039e071c29b81231b0d4496091898528f9403e032806300c2403a88fc6d90dd9436606480bb265a37840e7500fa1b2403a88bc5732535444e2b985b690d314f4434510d8a1e21d2808d01d2021435602894409a831b3c36888c898d30cb41978a5e989f313c6a0861f18dd313e309860718d1073635f86b50d761b042fd8c4f0399433e0298d7aa19b0ef4a554e15878214ec37487090e163852865c57b09e1430e35886b30a76378a858c56f021e1552855c67d0d0e4352853c0852599319e853861d248e189c63350a7a14e51ec63c50a78c32491a338c4010ce10c261848ffc9ec701ec0408f62922b245419091e2a1472d4c821c28318510c2686690cb21a6433c868904308b20c22249c49307c92d46141828916a1338636386c919c12e363678b8c8133120c22d84ad25e60262850c07f00f602047c0509f8ca613ea849c537212315cc278502ba26613ba517c4a509dd21ee43d8a2ea03b407427f84f52215407688684f7222534de6878d371abe32c46934531873214c2083c3eb020e00c2747c6bd2055238e4718e8f1ea2117c80e50898cb20742843d2f7058541ae07c92e30281419e0d585b6a0cb137c8bc4ca18ac616fc32f822097171be45f5437386e6217a00ec01d1de52c5e2878b1695832b0454e856b19412dfe04392a893cf13d4788417382e629d24f1c58318a5011e02383d693c327845bf89e70a1e278a5bfc5110a522e2a4f0c9e116fe14745c148538912214a830d12b0cfe4342827c35927f23842819c04b2705405e9f891d306b13dfe03f807b1efd258e80b915d28a503a638b85750d3211ec07489629bcf4eec2b58de6891b0ccc2464d4789e613d48074b418d6a1afc2fb496388f6258c23a4b13962632ac3268b409627192c3248b12969b2d345a086411a8d16ee32485ba8f3b126c8ed46358d8e190c31a426584ca1e74a0d503186721e6c1324015802a51d2817c61d158d37fe24d8dfe9f6b3a540a58fb486bb0d74137934082e705cc53f502d8ad62082815c10b2159)) (q (ReplayFast.packedGroup 6 0x194c347870b052e000c0f9916b006210dc05581d91b5a11ea037c29b00de07ea426c0b7008f4bb421a400f855633fc78386df0a8621ec744800f0cd6011c1b3921119fe3c1c36f887b001e3a242a182ab008e0d9c00183550d4229b446d8cff1e0e1b7436f887b001e3a242a182ab008e0d9c37d86c306aa382c1f5884c94db062c563484d8006131401581092756194c34c870b1fa63c6a037c0030032005c037892d086d0d9e7448e0b07d60aac76f86dd262a1b0c8e088430fd63fca023c6dd0d6e171c2f38435085a4d24111804722d6194407686990e1648f423d400f99fe1b741558edf1e0e1b7c2a1887b1d12000c2fb869304fe38ac90c8e8d29360cdc42f826f262e003c0f9916b132e10dc0868955073e2a8436291c1108a213496987b109a63cd453683670ede18f46024e8d9d1a1e4409e81f312ad3a360a088db240d38ae36e85f70d7a1a4c15580031c560d5474688db136a3bc27fcc5eb0bd210d49a491990d2517be90c8ca70bde503a7f9c1290d413f4e05d93f486a70d4c1aa80d49f5b1f4c7c9c61d168523b600d88ec9e0f33fc78380030cd219ac4648f1a9f1f37b453c4f3f8f4e3eba783c00319fe1c5c34980650e1a194c36e81d50f2207bc7834f3385560b7c99a81409e372b1c3504f198c3a307a563c61d158d3c1e15588df01de4f6c0e382fb1bda26fc0a04edf8d9e1a82767c6bd0b8e39142754eb380d20b741884e45824a3912752c71701824e6a73dc5730d7a171c73d83d31c3d21a6159886906453a4e1998a549d1f47ec2274e898c4e3a22746c35511b6062a656c61d19593a1e38b81d49d030ccc95e4e7ba90213aa3d3c71701de1e9c2db4993932613ba731c66b01a91476287851d14552b1e5228ce31d9e2b1a72fc66907da17e272dce5b1a0614bc51b4e5b8a2a50aa15ac02b056a1a16179868505ed393e250827101a9379617e89d499ff18746f24a3d9c9e33fc28e8a3c9c9f14bc28a8a329c97193465f4e45823a00c251dc4b9147538be28e850f144104a636e84b70d7a1b0470582fb07b604a42834e2b85660c8c6f682fa8f5f0814705468586a205022abc6450aad1a0e34186850f5d382637a8d489bf303e417b4de58c4635326edc3332131374e07d81269b973a2463e4dc9835247c40e44dc3975a370c5fb4c41824626dc93a44bd8afa12f2228c451150615bc2b28c40975b37045b38dc11c122eb26e0cbc106722dda18ec21d0639369e27182c29b43461c810455ba8ce004a18ec43d097e057c18e855a9b2735a40c54d8180a6225a6b5c283197d318e3088c62830306042ad4c3197963cca543c10b1c7e00c22b4c5690ae215ac6184569950e15a45404d4189de2dfe26184c103e62d2e0f680309663519c4964af7834e050a574c0c101a2071a542c57b09d6130c50d49638aa2258a516ca2d14af295c22d84591f1d295e870845f1f21008e0118e8708b2117c7424a2d9f2643c422e90e29437286c0ca49498af6028c0ca816f1ad607cc0f68948943f0ce48e28f068e67087439949c3854a51924dbc1230d824ed24dad20702e1269e0e280d48027004c81549a180262dfa4cfc013214d041e0098106932f004c747499380263c6a4c4c013209d18ce009863292f7004c79f49758026287a4b8c0131b9525a60098a5692cf004c7154957802642b24aac0131cf5183e009860e9027004c409492d802624b24a8c01312e1168600985a0929b004c4cf4949802626d24a2c01315ed250e0098dc88f0b004c3c2429380260a4a1a5c013069524f60098e5e8a4b004c292492f80264d5a28fc0130a3d24a6009937c924b004c9cc492380264e5a48ec01327f10c9600983249237004c5a5491780264552487c0131ff1240e0098e4491eb004c72d48ed8026393a46fc0131cc5236e0098da09197004c6c948c980263702462c01311d9229e00991ae9137004c8ac40d580260352018c0130061225e0099132911f004c89c41e98cde07a2443c28911070ccc1b64881874e27fa434cded05e9200618293f08cef19dc53b833515d11f5676e82a08d530e9c54045a785be51622aac2ab1cfd12f60518b31032a10e49ee44518ac22a120bec5831c5e05f440042d3a662094a101c6f518ed03fe116857d014603fc1c783991b0103fe009852500620c7c07f41ff8caa0742081c6f7229d03360d28183038d032e1da879881930dd448e40bb8026047c9cf40658e2e1a3a031c2052045018607c814080ab040c0a040239d263a02009c02300260c0c02a89290026255c030801300ca018c29e897b10d1018e01180131142018c928908080c302ec03088828177004c4ab88de80c304cc00980231142269c03180612035019603280230a12004c06587150dda1ad41618989019202ec44185230a2e0724091893c8197004c181802280cb008c00983030a12465c009405f8d5249f200fc6550961004e996888300be25a400f898900ca145400980cb019a150c46580610266402425e8202819b032405d857b0391032e750884b0faa210c3f585150b0612fc8ec91ab1e32221c2bd88c480bf25a4032801f1312008c06680c900c6018402f888111b604cc4ba85950b063acc8058ff304260de47ff406580460bf4a0b8a2c80431c644a3401380be07fc031806508620f040098d550bf2033406586728027008c38c92950026) (q (ReplayFast.packedGroup 6 0xcec790945d0f020bf408681f11cb603e407d935b09aa3cf467e85c51c5e0bc435789810a120ddc1cf855d0c2233a45f18d531692134c11d897989fa1f9226ac7810c9e51740f88e5b01f23c8436e8b19027a0d4426a40e9801e07d40948717001e193c98f8699000603a48bb8c63236525c600b83cd103745dc00185d70d7a1adc358899281d303a40fa800e81d31b7c007809d025203a456345c58c9e1c5c2e28c8f0d621afc56f82fb07b21c5c1b7881a81d3000c9d3805301d200b41db838f071a3eac40992ed0a2903a62e087170c9e25e47438bdf01d219a49458d8a8a2b1454034453f823651f2094c00f0c9e14fc4b894350b8a0f0435e800322ee3914094497192e2003c29f86df1cc6150c7464e93a5da10da746d1fb25da3c4a73ac22f04d64afa72dc0031cb5398e32780031e4251740f885431c5e396e48789430bad38be38c802d1c263eba715c6111a69384e49f868e991f082c9c693b6934b171410589a498171be45e44aaf8d8a14842878aaf197e323a4b8c6df001e14fc4b8800312d2193c89f941516320e7c1d992ed03ea07c463f93d323b6302c05d818b0f02150c43d85930cf638dc25b93ed1c264d4451c8a19149a10f48934e138d8a384c8b28c089c27132c70387c50fa6212c89e8b2a98171b7c007853f12e250542bf81cb1632193c89f8f211baa04f41a8948298071c0c79183d8931b2634605850f180536b6a11852128512abe5578aa292e330fc2e186b1077a4f840018969113607e40fa8cfd193a088c69b843712e2150a64ec4771cea07bc64e4d37814a4a2c9f44cfd85fa1e0407c8ade99a3518423b497992f22602660c4d70d8520d60d7883499634d541294c638f02047444d453f8a7e2b1a602c3c71c26425a5f2c5c51c892d662c18d3495bf0bdc8f482f4958f189c9d7453f8dbe003c29f809d039514fe9d380530b821b742ec864f058a000c563853f22ee4f9410292ed109a00c42c993c725fe520c31780f10de60fc4175862d0276164229fcac7274e014c32780031bde467c29f92bb25da19ec4094ac7a74e014c2e086dd00060f1c1db853f25764f9410292ed006219ec07e878094db050417a41e98df607a252ace2f293a3302511c56d281d25ee37d8e4c92371c5c7438651270203a23d3c3b112511a8652a8e93065e0cd456f466b805e006c0fd45ef96920cb45f1400f801e17a630e86111a8514be4ed852f00cd15263088a22856b18743138c62801f003c67f8e430569135615592f48737517c1aacf3305ed0b3614c8698856b1b7417e945d28be0ad40fd413d8e32000c453869101a904c638c800326f21e9c0de86691cc503b633485f4816f1b7417982f5040e04f416640678c3a2912007c00f19fe164c1a280d30cd23a92007ccff1d12003c05b80ed06aa1b741558003024a04744ab812300ce45ac2188c89156a0e6a033ccff0dba003c155800301da049408e89571d1202dc1aa810d1642217c37d86c3096e1364216843707b6019c72d8edf2382212c3508767026205549a8439b809245ac21b84d90a2a1b0a1aac6dd0556000c092811d12ae0ec41dd84df278e1b0c48d87050e06217c34c916b1e4503b61cd80ed00063a2400782ab19fe02dc59086dd02521ae41aa84d5156a322491e85f486ab0aac1aa8b7f101a062c3a544d590be1354602916b086d13560948edf0006142426a8d410bdd0e6e07680031d12003c1558cff016e2c8436e83c307760e6c2a484c3112e018c33585e906aa07b40ee881d83162d622f4c1ed1dbe396c2f745498d861c1c275439b8556109470582dd058503b6744800f19fe1b7435e812907760e6c0764129945e13b2076ccff055602dc744800f078604a49f882dd00060d4c1aa86bd16423ccc4cb81570a9203b42f38e2a8a933b7c1cf86df0a124704422881d0d42276c69b8cb11b2a3472094c00310be04a4349866b17ca4c5c4cb4129a60a4c1c0d98996816f0aac0078e890dba33fc0948549016e136427284e30d861c1497f8069191229b472a40b7801e3a2467f80b70ca215e455a83bb08fe088c1b3cc89086102de36e800f0556152474481290a1233fc001839b1caa01a436184d509ae35042f4869306ce4bb405b84308bd31b741558e5500d21e4402a949b05ea081c73345498006003c2e485c71c8a33fc7448b2105561b744bd82070bd217ac34982c305c60a2c2a48997086207ec1dd82970736267a4bdc2ab0dba0bec0078ded000625ec0e545498786011421841299d12003c56382ab0dba33fc0018129024a152426f8897086e081483582fa8a934774361839b0a9104a636e800f05563a245638cff1642000c584839b1caa01a43618c050252225a602c3c3008a10da563c2ab001e3a2436e8cff000617247fc8ecf1cbe0bec386870b1d1a1a622f7c5ef1e3104a610281288a2b3c8c7ed41299dbe1a844ed85151d424f6409440ed886a13ac076870d25b529b6218822308fd17be9d485ee92f715ec4bd9464909b225c4a244a3878610dc02184f088f74bb4218439b8cd20fb423d839b0be911ee33483ed09450a6e1f584c50be502ae30e8ce280df01bc30e943b19a101be30e8cfc801f3c1c74486dd19fe1b7c2a1800f0cd20fb472f8ff90be9003e78386df0a8633fc744800f040e08147fc884d19fe1b7474482ab25fa1a4c2fa83eb00de) (ReplayFast.packedGroup 6 0x37520a7c1f115ea193c06793310ad23c8400189251cb6003c36f82c322d6043407c83111ae622c427d8faf04fe14240a78a6114ce2b4454f8a751566272c55d821d026610f47fb414fa7da245c0a784d3047f2f246458b2319da332418e8cce829f1f943f484fd0ed222fc0a7938528d208fa45fc9dd117e286248bcb65174a2df45c28b8f02be5082458c87b1e42150c33d8d731f5d1b2e1988a608d3f0ce43bc852117b50c5e3689219281e44dc422831714d618f45a744958ef214845ca41a3892a068a297c6df16d61b44458940e89470ab40d7d1831d6a2032033c52f001e1b7c18280668123003c30e88c280cf40bc033852f001e1b2c04882ad27e22034092923b1b7206bc8fc835e812315a403386cb01da14bc04840ed800614dc2b980ed09f61a4c25192f7023a1c1421a84370bda3a6c26f891681231b1478c89db1f261b8434f828301211b2e29793708d3f192c3208d4880cf25a4033852f0d4219dc36584fb0c722c72033c00f0a5e2d9c350827f0d8a3c647c980ab00ce14a40878dc52786190434f4b678f224fc4027923b1c9236e2466c8cd05851b2e0078f1913b602ac29086e126661b2a370c61d17b914be8178b670dc215a42978537164206f40e2835b1f5d14be2b486e115b2329c33b8ac70da214bca0746e18dc22d9e19a8f9295eb033c1178af492d34fc4466d20711991b8656386d116ce25a4033861d021e1b8468e4b678cee2c7658e8ac6934f1c6483389a6963b1b44a078a558c3a295258dcac70da201bca074b01a86e223a57ac34d1b712b6638c865117be07542bc83bb156a0a6433481d908fe006c0524ac7801e1b2a076c717164215cc83382d1068a0d6c35986bd01d9298e1d38bfe92d32c7458d864119b9206e1dd896915691b2e30e8b9a8cef187470445698ad22b1a2e2c11d103515a667e856887df15ec0918dcf07de13aa2b4c627285e189c365800f0dbe1b140018e890c9e02749d3855522ee0f3457a81f11c8a225c2e2867714c615a493a83050a124fc46e1456996de1b7c04e82030ad229a4a074a6384062b645b38a631ad62db22e2c6cb1d12189c2aa8af50dbe027400786c50b8a2c043688a691c5d2c0636f809d0d8a2dc257accbf15ea18fc5804cbf8c82193461b4b7184062dc456c8a6316da190465f827f0a5538be8e088450406318454894a516092d7632c8b5c9bbb3b0c5f445558b821552005c00b1fb92be657c8efb081e43a26dac0fb1c211a4668e85831a11171638b85730c9e4e9c0f8870f0d221abc2e24d8b860a147a365c6cb28992ece5d9832b06622b8a5d9caef065a2eca532cadb066a2992699c56f0ada2a72365c6cb0c4e3132365ce89274e0e7c36f809d0c4e1b2a67ec1f51d110c76154831c8d97314c3658a9099cf033c1a69182998315148ca4c9d87a20e2c8ca4691a5ba1a441044c998e2e2f7a18bcc1f1a922d0c5ee821d062d318e4ab85f6984303e499544d58b82000c8bb85d727ca081426a4c1389da3a2c0094c078ba633025f1c3b729552ebe07e8126968b184467343098c220c222e2c5c1243a0e2c9f243098612171254ac6230c223082495cc3f077a170c64e44d5877213522aac3c729550dde2e184c123410c2631d864716890a6e37a8d5281d31bd46ae400f81d2003c184829b06ee155438ec2e5078214dc97b843686ef003c14d800306ee1c1415586331c6d0fbe261889a86ef003c2e086dd000650348bb85d7254e4f941e3820507de135214dc0e915be0aac18480e9001e1b7c00181f5175e18e438287090e1a195471b83770e3a08140fc85d527a611ec1f5829b020e45e44df880d0f021a843118c1319e2143c54a940e86ef1b742a283770b6e12744954baf8c46003c0748baf0b82175c9f0839f19e203a46098cf90a1e37743db84cb0ada32625d7c0e9289925a6644842c8e3b170436e921d0bee0fb44b4450f8a1e14a438e4b498c222d1a4d2c0cf017a0a7a0f3c6b10d7e1adc35e81e701f2050406781b313490c2618480e915bf188c3088d56959b03bc14f49938c46184467385671a652076001889a8b8b35443208b468aab189c36f92430c2231b2184d2ed001e03a418485c5281a1c142e083c10dba10c41f683eb103a17dc4b486c1056e155240ec309001e17141e0843107d61704a068705000608140fc884c8e3b188c51945c5a5da1b7c00780e90612150c38e80030b8a0f141d989230b821b7433d843507da20742fb89698dba48fca3b80552935207600781f50dba003c2e083090b8a0f1400183b3040a03a436f854327c24f4c63f871d0cf6251401880fd096e0e7c58787810c46304ca0791c124c2301a38ec62319ad171618486df0a863a4a1f7c4531d650c2600781f5001e1b7c001854717720aac18492a703e207e433d88971c6d0c261558bb90dbe151c00786dd01d24a9c0fc867b1c6e0c242ea881f1a4641943c0871d22a6072a184c00f0b821b7c1558bb90a8e4a9c33d8e3701d252ac1bb80d3018236d414f830905fa47ea184c67b0dba034402a80d30b26474c07e91790b8a0fbc29891e30612086477e45558006175c382870d13250dde36e855506ed17165d7881c89ab17041e6884c86ef497490e8207840e19ca074c00f03ea03a2094c611159903a6007864f025213ec38b931f2366003c327812901d213ec13f800312d2)))) (q (q (ReplayFast.packedGroup 6 0x18446a840918ad20f040fc800303e2225c16d830900ce17049f08de31582142427d405f8a7e0c240338569001e2fd402f89c915522b3c14885290dea4f84048940e80bf003c0338bf50a7e0c242e285e9168a15bc294810f2602017c8e045e98a7e0c24033856927c20cec0338091001e2fd427d45c58a7e0c240338a4b144e1bd42b78c9514650c2603385690b8a07d418445c5a7c207d4587405f80be21122b8c61d1951152630e8d048a7f019c30e8d4c8a5f187452145218c3a337a28ec003092913ee074940e89a7187469744a380ce18746a24495839a0fac49242918c460a421b8c611148d0cee58b8cc50a5228ca18ec65518090ac61588aa70ada2a6a158c56f0ae23212048cd3301210a463088aca83ab003c0ea41d7801e18745cc41d58c222e7a081d00102963bca048cc870ae22aa2033c021063a019c0108569001e1b7c0018e430522003c2b4802100ce075472186690ca6503400182b10d1a040c048835903ae0c5e2b981ca83af075c9274103855a040a158c0211c86427c0e541d59c86003c36f800325fa1a4c147829703da07541f58e4527690a5e36086b5235a2d02033c02100ce0c72037cdb90f9a0d7a033c569001e0c5c01081f50562003c36f8e4300de0d640488067015719bc1828e3c80cf008472181f500ce01be0108e4303ea0ac43298569001e1b7c4f6833b00de02fc14b80ab060a150c85d821521010cee007800303e60ab40f682270352496470883eb02de00c2113ca791b7205b411380d4863b07d42f443178cd2397c96e8692856300840fa8f1a8207236c12087cc80cf003c36f830500de150c03340ab83da0822033c00f01223af2032c6031461008603380ab0206193c03285690156040c158802127da31fc3278d6d2432019c0078549112a18442f742b18c9e000c2bd9435078225c435e853f1285019603284fb038607da14dc6bf055e0ac4094c90f1301008608180ab0ad2003c36f80030afa30fc35b85c30042362a076c4bb22f502ae2b480ab0206193c19d8067123603b438b806525ca127c25081291e7e142414d40ab815615a408183170a1215a4055806706e24e9418e43718ca215e41dd8ab508fe51849e643178006193ca1a917717ca2b2212cc5c509dd02ae12c80ab00ce15a42f481291c5615ac18b831c8157096403380ab15260c76094829b85360cd4457429ba7da003c44a861105350c5e495804b1a6d09660338548837f464412c410380ce17a2055c7190ad219445ef868f25ca126c2f483bd251611da033c56900ce02ac2bd81030e2e2c8429b9067038214dc7d783ed0b39040e007856900ce02ac2bd86df0316040c284881b02460c5c27581bf136d0c5e86581eb15090a46182814f8246449416183c307622492081c00f0156019c2b48b8d282a040c653818b2432053ca07861d2745040e03380ab0ca215a41dd91d7275a2ad48b583668157019c2b480ab0c9e4f8458c93a70766113c08184fb0516300c6f44103815615a49f08c7f020504f65ff8339178902ae09e810300ce0c5c055856d195904f608189db0ace02aa081c06702061c5c2b48003027a193c58c931f119104f652a80670206003c36f867705220c1418b8ca7027a2d9c8fc84a2862f1c5c00186511d0e4c7c33488c88523019c0e18102826302ec49282c2820704c408180670316003c90c82911b5a26344e88331050617f434f849485331f4c1b88af2852304c40818067031615a400786df00060a449d383b31b150a4690c8ca7027b2b1c368814f281d04c60338569037e04c43278b19037204f2098c0670316053c09841d58d264b742fc414f9f260cb4370413180ce062c90c8103194e2c6a081c1030ad24f84033818b1f5a019c0c581030ad24f845638f1913b602ac2908316820719440338569001e1c647a281d517be19a48a9810325864c5401783eb04124ec2081c28b062103b60768aad0ada2a7a076c56f0ae2322a033c10300ce15742b4814f282a0a44098937101d90a4632883bb156a11fc9418366829f040c033855d0ad2003c0a7864f27c22c649d38a930e2e13ec98f879106be520c4a3414f80ce40bc2b780aa820715a4033855d0006040ca0a8ad9026203b429b82910532269c1f68fae8263187455e41038e32019c2ae8569001e1b7c081861d0262193c58c93a7128e14ac52c948325860c42098c131190615c455241318ade15b454c41038e32000c0ea8bdf0cd2229c0de8aa080cf15a400786df0006019c32793a7078a0ecc0f88e5b124a040c0a781310d4108fe19986ca829f003c0018067020615a49d383c50766249432781f11cb61b7c098856900ce4f849f6800f020650543279219029e1c5c27d931f2365053e5c686df0a5e503c456941d05062aba098c80d01f62002081c56900ce2c649d3864f03e20e7ca0a800f1e4204f457a81030262274c19a832d14e904c637e8b8d2382211493f92d310ea2ab47308bc88207019c2b4941527c2000c9d3839f078a0ecc58c844f0c9e3c8409e81f10e321a3c57a89251f561b7c362814f058245ac45884fb180609fc11f8509139e04c47d785811ae212dc9f6851d0206343c21e8c92847f003c11f8a6115a22ab453a8ab3047625e443a423f922e0c7411f810f0cca134ca34936a863b277450c8a4d146e27bc18e8a389163150c43d857f0cf6) (q (ReplayFast.packedGroup 6 0x2324290815311b612ac529815515ad14865038c51151e312c5088b75110a043c9b644ab947e2b0c3ca8885021e14820a9c9b9145233646638b830956054a46dca351a02055455848c9940e31e45278ad31a2233bc430c06b021e4dbc44247f78fee31f443087f70a82281c87b84ab1a7522be32c846290c335843fbc54122e51e5651f813317251dde6c78d2a8c6b034c94f41d7984a075c457433b8586013c8b4420da42a50fa0ebcd5f0606075c284917283af0c0c0eb91cf0a52402452688611749075e6ae8ad10606228429e853b060214a419d81f503e21c74106877703ad0cee676871506061fdc19d837f01de07240d28a791192343c25c88d317cd0cee676833b06020cdc6a987950c6a23260878a4c8f2b0c0c18082ad27e21b5c027812701f6492c36ad2ed13e518d636a8d490c6a2f9a36acb8916c212e446946358c6a1e5436a41d7970223240eb8fec91a715bc37c832f1bb123265c0820119c922fe2019058915f30944578d5f0a121332458ca2d186d22be61282b11abd16ae63a86251ab50ac66ae830322e631dc18083030e2a16ac45086eb0d5e1ad416184e305621c3c12792a70d8b4a344f942b186060ac438a86eb0d6a16ac16184e50d5e138c38786c5024a228495381fb005e0fd457c46c58caa4a9c36288199df6106c87147ef89b21b0a2d5c2b1288d0556255806b021e16ac40c81548d8b12ac2538c9e85630c0c1589172899b0c0c8b942b18a720c041588ba3149633ac5678d0d18e61b142b784b902661334290c7e90ed20d06035815085630c0c29c83010a520d041588c85170231240eb84a7200d0ac61818211068214e41588619115e1c540fa86eb161e1c7429086b524320b0c08687ef1bb122be69e860b18c90d0629c83010aea22bc32a8d9f06821ea2457c71506061bac35a896d11991dde5268ad117ce1ddc69348ad955a1594667435b8ae613c438b8b211606419c1ad444b88963ce244ace3912ae2512447d0e7226a26ac0ee808700a60e342d085252651214ea30847486770cec2b3856f157d1ede043808322750dc692687b7021a0dc2370c5250dc200c215cc2b9045a212e19387cd0ed52116308889a9087424c40dc1ed01d10c2618482c28fef190c6a447ef8976349a365c7670d951fae1418b268fab0a1457547d380d63bf23b3d12510e60ee428f47578afa028c0f992cb226a26ac0f6892e8e3b07c415693f1275607e46e946fd8772249237ac1210236250a370c16f0352262236bd1ef03c636e2368c21321651b3e89a892f13551b2e09190cf22490cf619e86b9062213bc16d92968d8b292c0878ace8d432e1c46543098d820c2234fc6fb1b251a7609189488d1b0cac50f42658656099233bc57d0fa90ad615a8c4e8c671b3c36b429190e60a420a7c873029d0fbe43983ee80c71724031461d871e4192308c5c317c5180e03e8f628bfb1b1467045ef89823f822f4c6f90fdd171612e8852828b0c040a2434b90920d2a1dfc63f077d045e01f8116891f1bd4247457188b6234a18ac19d062908862b182208ad71c5c9bc456981ce41c22a4c14d0ead14be28089c28a531404997813e8a43148419a832d14dd1486570832f14b508fe11f8a7f066a2bca28ec6530679143e1d781d089a70284028847e874b0e941d18a14899f03a416d44bd8582004a19dccd50ad62a9a184c2af1c8a38fc49241d7998604cc51240e987860ec4722889705a1019e27484f10982391202fc1d703ea019c56f84bd01d2070c074862300ce017c0c58be9065a2d4a074c623001e15a40eb805f00ce2994074871d0612143c89b884525a60cec4ec8a5d21622c9a19dc06700be0cd456a40e980ce017c31181d70ad24f8419d80e9001e29940fc851d099e335c0f88309226e4eac422815725a61fec37f8cf9099a134c19a810f13b1134e5678ccb156d133e0fc80030782503438681f10026133c72244bd83ae07d4033805f097a003c36f830503ae15a400186230a3e134c54a83311691134e1d984cf87d611ea25ec6230fed128e855906086e30e7c25e433b953a0cd4588430995520cd458f41d780ce33fa074c0e914e20cb452e40e9865e0cd4571405f8c46017a048c4c11135017e033800f17ea0c2402f80910af6019c2b48003024603a48298b3d07763502074c06703ae0c2451e84a309a61bd4a07855f01d10c26001805f012215a41e08291824618cca3e41d78122017c2b4800f0dbe075629b81c31881024602f8067012214840eb84a30a5e1b4437a852903aa134c2b391570522503c31c8b3d01461a7425c854883ab019c0ea85488523128c37a806703ae1b448298a230ae10756033852f0a52075c2b4805f226e212c3b388430fd6211496986d10dbe355400784b90266141c1ed81cd03860c14161810d099e4a4c0a840e98c3a346a048c00f00ce2fd42b4809127c20c24074833b281e32e42b68cf08123019c5a281d506e20a4429486d10dea0c240488993281d024614886f500ce07541b886d10a52017c2b4800f00061b7c184940f0ada02441de94ab0caa1adc2e184b11b1514fe0848259113513ee1f5843084b300bc1ca888e81231844657405f8a7e017c0338569078207c40fc8003112e0b6c12c800f09f62fd428483090122503c37a829084b31574560865504b113ee1e084ed1bc6170c722429180ce) (ReplayFast.packedGroup 6 0x79c1bb886083cf079c8d086b3112e52440628e6a90c3026c1a046df80420ed405c86df00a624840f883b9078e0d04063884907e246541f345138a2629a236fc6df076a02e401088e5024a047415f886103e217042eb91a10e0a25c2430c02111ca049416789f28dbf02e401090550dbe014c43088d383e20ee41a0486183f60b3c01788d310c11b7e01080b920aa11241da891311ca049463381f1112e4682362c05309ca35ea1dac54702ab1b7c010836302aa075a05cc021076a02e40fa8eab05690ed605c81f500421e642a383b50602093c36243b58a8e0ed43578bc28f33133415a43b58a8e2f0c71686b51b4d02e601083b5011202e438d8799052a194c5e3934d038a2534774479983e607b40448341071a225c70f85390e3b07d463340b9876a008405c8295121502e601081ed03e602241a0838d112e1e6438e87051c1e06a438680b88f331e648c88e54868324941a0490b851a02242248729260617d42fc86dd25b90ed6721890b128a0ed438480210e0a07cc0fa865928ce07b400a88971026245c4f943b583da0084499871b1c420dfc35d92310586020c7a183b51c89251648581f303da07d401089450e0a1c3432c8e0f035202e44b4811d057e25b470f8e7b12e31acc26088970fee462406286730be925b6010853918cd25a64c284ee92931dac6e540b983e607b40e480b90892350444b82bf09d21b0c36c8546928b242c0f68021128a1c6c2b98e2106fe39c491880e704ea11d46584945921624ce0f6871d03ea248663389138e2a447a38ec0210a8e1c5436c837f11b646440d488cb04a648c438e8274921707d414a88a118cd144e5dc851291cb261427645dda102052c7f645db8bb617742ef90ee8bb741ec2ed90848b5716ac76685db1dad232683d840920fd22a62d38f8e8eef4f8c347452ba236108478b44db80a22eba0a9c05107a90086953815311522394266802106f21a4c295866b05ab4f8c8ca8dca855f077473a402191522394266815300421c3432788cd055e07ec6e5801b0eee4652010c8c91152239426685190cf6054c38c86990d1e0dd448581f909b60bc416a8913232a00845ba4913a7c639641c593a69217233415781fb1b96006c9f1919491cb054c2a2854106062f0c2d986af0d6a4f9c46648a99c86054a3bbc3f10eee464232bc8a90426195a454cfc7028e3fc2445c247064d1e263948f228b5717743c443e79242242c47288a911160f9c48942cb882a41fa158d0df20160b2c841415382a60ac4266805f0b550ac60a9850905621512495ce3307a9246e23f8e54922f4b748f7837e921f00b400d812682a7017c0a947a39dc23b4c75887a31e15236e05f80cf0391234e06982712831232629482ab067521e6120930a90c307ec14f802f018235f4a0c435585561b74179835105561b741aa48198392033c14f47f79ace462473f47ef8b420e340f883d48f2b316c4f18c608c2f00dc01a8664869f054c0aa834f0ae61e5428486170fde0b0427847ef8a1215cc9538dfb11d6465206fc2fd1092037a3e9c6bd0d662c023cac15302aa0d3c2b986170f2a000c63381f103f212f23cad2a705fa1e5435c86af0d6e1aec955867b0cc621e42728c67080e0ee4316889b07ea0fc49f2810b01a624ca3cac71b0ae61c3c2ea8c668eef12746fd462b8cc618ac1fe862c8c2f4a9c188834f0e362be430b876b903210842098ef48c2f20941c583f127c6034c24e911309ca0b0c8e982968a5b358430b8d4e8a371394184c3b506110d3e1a785138a3614b42898a348a3728fc28d8d008e5f43ec878863121510d3e2a3872f05fa4a9c312834e8e5f151c95392371df90d3e5278d11174e04cc57b91bc82ab12ac0aa834e8b37499c63d434f89560c0c450866d18f6499c629871506060d3c1bf91910b3603bc1fb90ff039243bc0d384ff20190d3e1a783030a5240348c8859b21fe0fdc27f90ee895714e42664155860645cc181815511421c5418184ab06fe464407783f700e62be2255c66d06060d3c294872f27e24a9c27284ab23220fda397c34f1b91055639781551a251cbe38a830306fe166c07781c9034a29e42908ddd2099055618188a102a91c7642482ad27e211243f745218eee34e21cdc2ab06a20e6a0aac303069e05545e186af0d6a0b0c8f792a709c61cbc7164155869e0c0c0aa82ad27e22034673876a869f0c0c15586db069e0d44735835482ab4834294863507ee055452844498d7e171c2e483419c8a0b0a0aac34102663fd480283dd02a90d065b18b9f19ea2b6a0aacbe1168d054e96b815302aa15141a08c51151e31e46258a11021e18ec29082fd08922dd409982c11f6d14866258a11151e043c62884b90a8a3f4429088d101f6234c9ad8bbe8a432844628852923522dd2224c1bd02850d06312815302aa15145278ad31a2233bc08788850fd21da422482fd068111266778a4f15a6043c7e892970fa50d065d3813306810556181830102aa1124450866d24ce4a9c9468f01042e4212224c15506060c0429488a122e62f0c33686af0d6a0b0c953804f024e00b41fa84ab07a2007c22444ab9ea612ac32f8d0b149204cc5d044aba0061004802415598f60554519806b0956187c68244ab860607c40fa871d164e08cc5e681c5043a01cc76d415595aa33c44308a5082a7281c3fb82fd0606))) (q (ReplayFast.packedGroup 6 0xcc453e44e38c8a190c65544cf912e133a201cf0b0806442a225cec121fd0f9e1f3852088470cb46ec4417882e191c32286431619105e20b8b3f0c9a32a220bc6490c962c421a6c34d14f10f9e1f384170c021a4220bcd210b06342a1f3cd350c0234c21e8c3b513b10ede69d8d2d0b0634521dac6470c96290a1cdc58319250dee0f681f30261007600e900086ef1c1c38280692906246a1b7cc691d3a29ca1aac659119d0d4644d91770e1a373a1a7ca8b15190cf643c8db886130cd404993ca85b3014c495427da32a216c119c27d0846105c20e8f14837f229416c8fd88173105445f40ad805a0f52010d2a70042070c01080b9060602b42a081bf224902e601080b9015b13340108233067a15f41a780ad076e36ac28f40ad8466008419e834f0612070c289805307aa0e2c0568dcb0b26488c29686210a410c26439812306110d3e01081c300420cf405685130cf6319c1bd8862867b08cc01080ad05aa0fbc28c919f0cf6014c2ea83d11bde00a464e833d102629ea19ec02104660b541f780ad00a6146433d85d50fea32748cf833d027e0d3a16ac31d079e005442c81231b0213aa119c2330042230428c827d001e31f2119c2d50042230428c80ad06a2070c0fa8529057e147c308827d00be08cc508435185aa008446085190cf607d40fc81f106a215f427c43518042230428c827d015a070c19e8af7069f017c119cc5116ea08cc797433d941e188c50842d5815a319a13ec52b0826106c793423398f230ec2548c5e815b008438c827d04660c0c056864f0ece2f0c37886af1c0902b6056802104fa08cc16a831d060621cc091851b05864ff435d94a884fb133413e431d8af615f41e7427d815a1c64010831d013a0cf4091827d09d50cf6010809d015a1c6428c83cf0cf62d7a18ec0ad004215ec2be809d079d02b6056802104660c0c89282d583861502119c0210173070c2a340ad80421334056809d129102b601080ad099a027438c836305fa0b0486585190cf6493c903866b027e372c57e83f507e2070c29582d50bb203040c5841b06de09b472987a2815b00842bd85770a82008405684cd013902b672184cd004215ec2bb8a070e1a1c64335877715fa372a010d2a7017200840568719063a0b0415e833d09c2135c1a783c70466251c9e392ab00d2169c085434f81720c0c19e8547063a02b472193fd06970de464c433d863a014c05c82c1015a1c64010833d09d61ae42609025128e0f4a19ec0b900420c74056871906060bf438685730af20cf40f883b90eee46541a5433d9c864ff218ec0ad0e3202e4181802105820cf42b984ef0d7213044a3831d1b950cf605c82c1015a1c6418182fd0042151c90184ed09e21af438689810eee1f4c3cc431d86f20b5213ec6b90982014c0ebd02507a502b605c8303015a07c463340ad81720c0c0eb8dcb004202e406f827d03ae014c44b82c106060bf41e381f50baa02b419e831d24ea0d2e28985930f2a3cac10c821721a61d8484d433da556153c2a9858d00be05ec54741d780be075a18ec0b9060600842a384e11b3d09f605c80df06060084160827d03f2319a0ebc363069e075a13ec897182502e695380b883cf37b417841bf978645cc35a84e5058505564648ec8817302e40f382bf037e00840aa85730e360c74029833d11a6014c9fe8d7b23fe09f219ec4e50d8a0b0c35d8946863b055438d81e7122e06fc0108573063a387c35986b90d7a1304376894727ca0fd40058dca863b06fc0aa80210a721dac6e585730c9e0cf216ac00b27c61a4a0f3c1bf0042055405c8781023a47fc0f384e504fa08cc9fe427d8ca2112a0f3c0210f02047415581bf02aa15cc38d81e7128e4e9c357831d0d09079e0aa80b90e3600840f38e1f0d661ae41cd8e3483cf00840aa85390172517c1aa82b4837f02e401081e700a606fc15f88d3004205547558c66837f079c0108781023a06fc119c3b9103906fe01080b902aa079c02982330e3647440df42338ae613943c082c3057e1aec492851b1b3e0ee432d41e7804205542b980b912d204740f38e1f098208cc15f889b04f90afe424883884fb387c359871b0dda319a119c71b1c3e1acc26086bd0d7215cc4b482bf023a0494a488e3503b60d448c4859d0b6d079e01081e702aa15cc4b484d90a7202e438d91ff057e245c63381f104661dac53d42338172055438d8233004215cc63381ff12d204942e085d70e0a1b0c3b582d50bda0d2c981827104fa0dfa1a5c39d068241544f942d5a41e22c43978a5700be30ea119c22f046602fc06780d30695079e01081550ae625a426c853901721c6c15f81e705aa0c741bb83f701a6030414f89f286ef002c53d431da3d23cf41bf42d58b8238dc38285d683cf14e40dfd45f06aa18120aac15500421c640df85470a2619ec81280b903ce014c9fe894703e20ee427383410f024fc441c41e782aa008438c81bf0a8e144c33d80b911ca079c09293a7059e07ec33581e127ca1acc274870d05aa1a3a0dfd17302aa228438c80b900422f0c35786b50d623974161812509ca138c05689810cd648ec18e837f037e1a4a18ec8a107ea002c5e186af1cba1a2c2c984530f2a099c64b8c3682ab0ed401081550a2619ec36f80b903ce014c412860503e20c741dc8341232a21241f341e791ca1e6409282bf03e2) (q (ReplayFast.packedGroup 6 0x16cc574885d26c21e8a037c32104de01ba008d2a7251a0a749038a132066149c5d6835902ea1f2c10f834f02f6043c0088c468a431894309861f1a7d144e369800a89db008418283ff0dca14e4160928d254e0af4369800b0b2600843ca84ed06b22eb4286d08d042e3c32276c7950b2600843788a130cda166c60043ff878e008418282c107fe1c4c0e543ff80420c1495382bd04660f341ff81cb228a4a9c94684ed00422eb41ac8a1315d22e1c33a82a30a26143450b8af71f6a05240a68dd11d5d0a8e07782a289db008437892a7251a2ba45c3806f1fca39543d184cf9412186450743ffa54e0084903866b027e0fd446a8a1315d22e1c267867506b22eb42cd8fd7202a051c78743cd89da13c4359870b0dd10f1e0108305078e1c440fa8021143d0f1e1ff8021060a0f1c1e686e70dca218c4188c81233e25421e6c1f5078e0fbc1ff882511d2008418285d51c0a062c5038520878f0ffc1e38021060a1b9c37283cd0a8207e415e89ff1a450f361e68c06878f07d416083ff104a23a40108305078e0af496b84cf0a4346541ac866d0a41133e0108526878f19b441288e9078e10cc2c991950b361e5479684cf1fc6053489643ff80420c1416081f507fe0a442e186e70dca150495388631c0a15dc0fc81f1057a2bdc43085d10da6186c99f800b1426272461e45c380420c1450683ff05820af4953866d004207d414e8291060a08cc2cd85c30e26280a2e1d2a702f207d40108af70b860d645d69111222a3f5c86491071e1e405407180f30a91170e0c581af0aee16dc069834487ff0b040fa8021060a0ffc37386e5254e0af42e18a1fa74207dc1ec45c38da6002c0f881f9143e15042cd866d004207d414e928d0b860d645d6908f042a43222e1c1f513fe4d8c0f8928d00421bc40d780d31442170c22787a3142528863a5861a943f129400943ff80420c141ff8a0d8e22380c4c043ffa54e08cc1ff417386b205ca1ffc66d00420b040fa81f903e20f7415e859b07fe149e5c381ae87ff0d6450643dd912e13b20b9c3ff02e622cc46387790e5a0f7408785271fbd28365d692d72229280e0c58a0706b22eb488a49ff8caa450a267ca0d1416280c5028a0f099e27fa50bca8d18da2dcc5de826518ad1fae14487ea9393256401147a380462db45408c2d186a1e8c61749af8d662722225c66d0b260edc225451b8a3626ba50acdd7260a094a508c00f1025274e36d82ab23a607c44e949db8db6276a500c66d0e411bd61e086f50bad278e7f38bb7064108862c1822093271b744c9497986021b6c4bc49db8556276c8e981ed13a5276e155920713af4bec8f48e6b05ea033c0a049d393a62edc6fc92fa93a70bd41798bd100c1242e48589ce824315ec09090d528f9274609083c328f9273e8a6891e93931af436094908d3712ec36244d18d3613424dcc09f08ed24a606589290792048427849b791ae0f4c27649a799760e9c67949978af211d24c9d37501f24bea4c6c2b3112926266be8c628e3f08b438f497985560094061815914d925c608c86ce8f4f081497d47858f4e1e124b6c57d013e4b3a4b4c7190ca20eec74c494b8d7a252a4a4c305068123ee1dd911705b6424c47d91ff08ed1e0e60e83331589199e3c1866686b714dc1ad44d1874e1342492c0931f91133e25f8ca08743285c51083a114110e961d284ce836706cc49240c9a43e0322065c4c101950ade8618e14816f0adc05b44d5a81a13524a2c5ef150d041e042810692670ccc6f344018a2228ea0c0c5650301068e13481a2870710041c149259e66516207fc08701fd032613780c892430a5484f491b874e0e8c626409981ba0262489c0d323bd1bd635e86f528f9242e0d382f091cb080467448e3894237ea46cc72d175a0f7446348d396460cb45e448cf9b5210c2464c21720e522fe903862190c2286c02586209163207c44648ad866640b2409cb51184e2d44409474ba75608bc3a548a5855a0c9c3e689b4910346146b74861996a509a42cc873024635041e183b1169520e60ea80208c8b1914643864d163d19163238645160d20c63b383ef05220af4603481d865640c2115d3530455204e1428af0892b07e424a47cf8d7e265a1a0c1f303da0d02094c1f1128604a2132c15f04c91e8e100813311b10f4650d83d1288514a62948a7d065e2ed23ccd2b30c7a4b122f4c5650bd11dde65e8f128e5f069490d46378d8e20c22b7c43d0c6d14a6199832b14e5079e0f38322837f22b42b781be87a3013431043b5876a0f42273c4e715e2139c29447078ca21bf61dd87ce845f033c11787cc8de30a9470881b306451b7e19586c58ada4e42358c0a3075e42220dfc5611575008e0df8023028e238a354cc910ada331a348c3b11c8917b668a8a5302662eaa296c5ed0a591a1672c868e8ce32a0c3548a88899f28044408a088833419c0e34403824a133a1ffc41907fe100a20cd1011e06103488243b5876a190c4eb43cd879a1bf21ffc41907fe3c1220dc41b0842440a310ca1b015202f48f145ed865a0cc45da45a799de1584694459d81a64ce2296cae506562bc2290cbad0b364452271c4e30a42352a295cbdb183a0ce45ca45298666297a205c40b0ce2446c20391188a43190c3248cb68a3722d410e88f28a27431c10a908a8207040c86e44f98d8e1b2451044e7866a) (ReplayFast.packedGroup 6 0x1c242eb861d1835185e204859a8803158c20045d18ba2130c36086bd0d721acc8d291fb039615ec30b83cd0e562a140ca816d039e02fc33989911ed1185e35991a5039615ec8fd84c10d821af435c853b27ca39fc2fa827b0c2e3834339461784f61acc8d291fb039615ec2618709032a286c4cf869f1af9174606383451e8201e64398078826b03cc09a459b8c2e01b22a0cef3042e41da29fc64f0e2e1a3c24d918d23b62602297c52f0432085c837452f9dce0854765451380ba0204245927289db1c2435143d18af60f2c86584c307a1137637d84dd131912460c5823088c33be477f85511d71114670984308837062c39344018b7a18ec8a083bf0ffe1ef433e846087ff0f0414843c786b201a21c4c53716110d3e16a87d91d2d0c5e025885d03f50b56241845910290b3e1fe8ea884b31d7491384ff09221f8c12f417590ba218204fc09f02ea27320f0d1fb124e4b6433a417585120a0c4ec416b8a2e144466d412d819a4dca04fc285050627ea046cd4711550046010830500221b6404686fb0d6e0d64034872925d217ec24d827b28720762046c021060a004436c82c1025a023404f85c1057a0f1c12c86c30e161c4c8f6853f27e9027e1608021060a04b4008809f011a1b6415e816b00a60b540fd82cf03c209620b5d47d079a1af437383c6813f0b040108305025a023400886d9057a027c36b82590b92171c35e80210dc207cc11781af01a639fc92c874f0bf1027e010830500221b6415e86a5254e04b4160809f0a821ba4119870b0a5e0c5a04fc02106b20c1400886d9057a1a9495382c1025a023438983c70d7a05ac04f8175080105ae09f816b0285027e36c87130dd238141ff86bd0836027c1a787291372215a04fc021175a381420986bd06b24a9c0bc86d908360d3c42b809f0b5e0e2410c84511f16431444890c087133b9c7538f0507123c32228c2191f96051c7fd441b8042171c953865b03e609443e7815708a6106c01189eb13be20744f8441b9866186461c438989fe0e22209c24f0539100620d8f0908263c0a0bac61f118504b6010830500221b640ba86e7078e1af42e085c7025a100402983d316ba215a200c2c100420c1400881750dce0f1c35e85c1145e04b21e3c2bd0db2186c12c87d31232034c73f412d857a008418280110db21a9415e8021060a004436c812d15d239fa096c01100420c140ba86e7080204b436b85f91afa48fc0e3412d8016486401085410e4a310c5d68451078e04b2200c5411c9a1004005d2a7001510062848c6b18ee313418e8b2d18b50f1e2d98dbd104105d6010830500221b64374871302e90e263f587d518190c5e1ac8bad099e284a0dac1b50b6d0966361825927c907a6304937282e7034c1c4412d840627c45f88bf317da29dc5f78643080100460108011254e1bec1ac80690872153446c8740802300841828011025a0b04046412d8022030c010812c8023008418283c700221c441608173166a07a46b4857b27fa481c27885390d3e18820f4c173057a00441e38021060a07a437284ed0a8107a60088021060a05cc59a83c7079e4a9c1198317002205cc1e392a7251a07a450387950b26425479541e9a5ae07a2276c66f0ba10c5e0088021060a05cc59a83c7058213b418b854089db0044010830502e62cd41e383cf254e08cc0b982c1254e4a3400883c700420c145d6835907fe281c785821721150ffe59a83178aee19bc45f41758042072a0b9c173057a00440108ae9170e4dcc4cf80ef27d105ce0088021060a05cc01081750a72072a0bac5410e2200845748b870b66493c9b8907482e7008418280110e220f1c0b981751cba4ff418b924e82eb0f3c72681ca82e70b0401081732122072a0b9c02103960b04010830500221c440b98af70dd21cbc8f041738042004495382c102e639341e384ed26c604fc5d683590b360ffc0ba851289db04fc0088e4d05824a9c9468021078e13b45d6817506b2166c1ff85c32516144a2cdca090c0e282a289d1051f3619c2276c0110ca600841828711078e0d3c1e78685001505ce0b98ae907ed133e83483ff9f6a05340a48ea6863b31ac48d8c3c83d307a46354011878e00841828011099e23a4412805305aa24ac0fd84ed03c20ffc8ca42d5857a014c0f682d50dce1b940e98b3085ab0c7416a892903a61b8c4af44ed80420b04029928d11d20c1414e92071256284c0fd813f0b8607841ff44cf80420c1495382bd09da2bdc00883c70582195c2cd8021057a4a3418284cf0dce1b942a081d30a25166e2bd8d408a274a3401081f303da4a9c7028251049e166c33687cb1102144c5094881975a0d6461e910708be4442289c6e10d2e144a267d2a70042133c50985c3106349b43d1c0cf0545133e9538e05049e170c2674657878e0b0415e92a7251a0084182829d240e284c09f85c30dca195c8fd83450f2a3b5232bc4330ba319ac90384c51101170e10f85c30292053475182151d3d170e32b85279da608547764513804630f2276c2330dca144a1ffc6e70dca135c30d434f8e264512056c0170159004600883c700420c141a783cf00a64e2c15e892b103e1b8c8a281ca869f008418282c10866072a008c3c700420c141ff86e509da4a9c15e86d300160af41608021060a1b943738af70da600840088a130a824514953928d0042))))) (q (q (q (ReplayFast.packedGroup 6 0x40a40c78fc1019a3b240a690810b5e420c2da859f01e241f42a8834e81e337f404381930e1e063c0c2846f02e903361118086816f021c1118087016e3f040c780c3a51627ca05bcec9018641e420a80e1028e3fb46fb8ded005a40a405b8c8d28c224fc841907d210a154422c8e970fb209ea05bcec9028e3fb40d38143018641e46fb80cd010e020c3a783ed016e237c4f940cd9bda40a420a872912e641f424e90830aa2316a061c0870e9e37f41c580c31f82051c0a68fed2102069c21292a5028637b49f1872924d6420c814908520fa154400784210cfa316470d8c7a81870e2c2d4818f23fe11c42398463034e177421284e503ea054a043c08720f203c406680d104ee3b242ee8d911eda03340d290290356420c83d827702aa03c47f684ff033e41f404390791d9217740a38fc109ca03dc0d490770482030c3f180d100b2037403d8dfd024e0bc40bc819103723594345899d20c50bc648781d884ef021c83c874f12c1067e22d8962819b03c47f68241010e41e47b68277019a42042ee81491d923f0494b83fb084e067c83b829384de25920cfd07b09ee000c3f1805901ba01ec0cf8293210624f484285db12ba49bc2494293a0f6037403d85a3024e24c483e845b22bd049e84285db0cfa068a066c08720f209040788fed00b23db406e874f1bfa10ac76481471f8201440649077024e071c93680cd02f206442d785b520521c3c84180f7090e0c546b2907d20c60e341358245064a08c2093c08720f209040788fed08563b240a38fc109ca01446fe82930b66070c68f81270baa093c903429384820df40788fed0e9e021c83c842b1d92051c7e080c920ee067c02c8f6d01ba37f40e48179030638c481480f70526420c2438d6520c609ac12284908527037403d874f254a41ec2428d6520c609ac4d08967210a41f4134928702c509de06482f081e309041898ec9061603c40aa907b27fe3f047b68ded205205ec0d38141004a1f8c01d81430e9e003c149907d04ee42142ed85f90cfa31bc70e8c6c8627069c0a080170fa90c2e1fd80f120f64ffc7e08f6d1bda40a40bd8241034e050401287e30076050c3a7800f052641f413b85db0bf235646f08d77139d0a4e22d85710c1a066a078d3ff1f823db46f6902902f6069c0a080f1010e41e41858425084e0a4c840430b91d61ca4841831520f90a4e0a68ec884ef09c424d834684831d3c043907912c227ca0cdc0dd10ca025a043c74f010e0fec20a80731d91021e7b6845f073e011413b819b0192021a0cdc7e31d92015c22f80dd00f6032483b8313046e35e43a392910f1e2054257859f0cf220c40cd8629032e4c84120826083370df411b8d790e7e41dc3f18dfd03720a4c0cd826104d20914842870f1c6224f424d81871f82420c83e830b2051066e83b80dd00f61f1c0cf819b0f510c4e06490770fc63b2402b845f01ba01ec3a7831302f200f439f87470f1e12bc33c829f134a095413587c7033e066c7f69029020224541524313819241dc3f18ec900ae117c06e807b0e9e0c4c3eb878f069a1e2414f82550f8e268c0cf819b21063fb4a2790288f131f8c06e807b1bfa1e2484282690f8e067c0cd8fed261a40a23c4c93d0d1616cc023434da6e2032483b8ec900ae01ec3149499032e4ecc130834d0e4d0c4e40a84af0b3e19e440c4087a0ee02140438089280640a483184770626239a13bc0450f11001e22f87430fb620240038237047209dc8424045808a1f523f1c489090e421449e90828fab1d3c8b5477184463db2187c74f00e50a0601e907e812b00d402b807b0ee21d14187828101291f4e22f930f007909ee244827a8f5340a46f68fec8e9f1d3c077906c8e9f08643a7479588ae116c226907c8f133b2410c906c8ec305347e0474f81d63b223a4c889046e08e413bc27720c51d063888f4a8e5f1c541818e17178517ee2fb85fb093e4ac2392c1ab24d91bd617f916d06211bae5748b87133e0d1c08546e38df64c6c8f246a38c8e04ac48391488d0b15ec0918d408c570ab40b7888b259509f6714949484cb1bd404e41e980be1e82023c7170b6e09f4023862b0e5647440108bf70aee2a440f48b7718b631c41328bc083d3008415681e900220b0a315c04704fa0afe02f8c7c808f1c5c2db870d008e1a6213ec71722263ce41fd827d254e0afa13ec3fb0e2e444c79c92a703f209f215fc3fb079e08ca037c2ad00dd011e0778f390e2e444c02380ef0e2e16dc2bb9113037a24841bc8faf093e229c01288d1057d011e5d881f51d2622341c58046811b023480845e18d7a1afc08545978a7a1ddc7bc4221897e088214ac07f16f109ee33e84ae80eb006c03a827b0df60a543518068852b006c016802f191224bc315427b803601d4017829518f61adc357827b1ede1c842fb926684f71d8410485e304f619fc3904295803601d4188801b00ea1bec01786eb0b2e0a543718684852b006c03a802f0dd6165c35b86af0df61c9496192f91e461d242a685e119121d045d683130bf6177c14a87a9043a2bfa392c01b00ea08542f146eb8e061c143b091f504111b8e35b86af03fa08542fd87890bc51a8e01083588d0b2d5c1008bba80eb1bec8cd8075018247cc1bb46718b821b649f2891901a609ec1f892ee8caf0bfc008461d85561b742e08fc505fe0a7471386eb1c6e) (q (ReplayFast.packedGroup 6 0x420c8b3802d2301030e24281a10185022e0d2944f22fa45bc08094851bf501de76480d9000f420483e80051f823b2401b808720fe107c2d1848700da21b439a9227011601dc83c8fbd000e41ea045d07d093619f48424077a10241fc2d18ec9083e121c04380051f8200dc036873d0f1e12b422b91da807b3b24840907f083e00147e08087006e01b439a875d1f7e3fb40d3873d0f1e20142d18487016e41ec2798588807700147e0814320fe00147e0803b010e022c840803d00ee4bb4764931d1f9d01de202898320f500f60459081007a41fc06e80051f8200ec043874f20fa116c04b87430eb2044c0888ec902c60fec03b4163807a021c0028fc1007641fc840907d08b6044476480dd012e1d1c3c784830e9e12b428594a111f241ea088c41f05e1022e83f80dd000a3f0401d808702223b24045907d105a058a045c1111d9200f483f80dd000a3f0401d808b010e049c83d931d0c2d0446215803da0fe41e401e87430eb2021c0028fc1007604440bac0051f82050e07980f50f51049e2128728822b1d3c2358d8d01120e341bd81ea818703cc27f858f04bd02667de941f10a101263a7804911f201241c5859f20fe00147e080871d9200dc070809907e20344240842110ce02da04cd07f1d9203840028fc1006e167c043874f07f6109403687350e7a000c3ae878f013202dc240848901aa421413889f2816f000c3a784b3120219f483688372109026684080051f8206ac8418fbf034e3fb2024c04920f2167c83f874f0b5e420c243809912b63b2204cc08719a6026439e907d0f1e23c440a409999a60d9416a40659d92334c39b91f70229012683c9081000a3f042648087232e017c5144007886e05d2002c277000e41e40de80b70e9e37f400290830b6241fc12092f71d92030c0248f6c800b182481480052102021c3a789e723161cec0cb800720f2021c669907e80934efc8a28048800f41fc003907b000a42040de80870e9e101403287db0e72026483e81271eda3f3c0cb412788d60122032c00720f601940a180052102101424280b70b3e049c76480e1095a115c21a9392828706f44874099800a4204202926f033e514a032c4c720f600148408405090a02dc2cf8087033e314c2998de107821fcc913806507c9001e04c80071d91026683f80991eda1e54061c087000a420420f8fcf0e7a1e3c06c80b70b3e12b42448483210a41f404487490fc641b204cc1bd0186001e028874f11b9001605b8005038e001c04c907900a213941c58829272615d432a8f46813341fc0a1800781321d3c05b81bd08aa3b240e38f6d006a0364002859f010e0fec212806d20fe41e439e873904821e3c003827b096a41b484286790c2902660e38f6d000a1d3c22a8ec9010e08dc83f809907f61094444845f20f1026604c907d0e52001204cd07f046e1d3c05b84551d92071c7b680350b3e108404c41c7816e1d3c0de80490aea4efc6fe85b510b900163a780b708aa3b242cf907b061641fc0aa848501c2071c83c84e50626115c25680050fb50c4e0e3907901c206f405b859f010e1d3c6c693931eda0e347e7907d0e7a116c4a7430ba0f641fc05b8537037a243c1fd874f08aa3b242cf848501c2071c83c8051000a1f6c25684b31202115c33c867d20da0f5c84282712455071e0de80b70b3e021c1208cd306ca20520dec1bd031e3db20ded2f7037a41e40bc80b71d92167c0e3907e85030664043875d02ee1f1c3b1816104aa0cfc162830706ae41da0e3c03501b2021c21082f11f9e115c22d873d20fa1e3c8ed879d0902421433e84b2837b06f406c81c6837b05e405b859f0e9e06f4840828108864fbc83f907b07f612143e9428182f2021c1858ec8837b05e43a781bd1fda0a04043830b912241fa140c7f11d9106f60de84f709ea41ec4779082837b05e40de8745050106f6043918b1e2206f2178cfcf01b22f5a09bcec9010e3f3c4f9928b1ed90036913875d07c2003409b4277a7fe3fb212dd28b20d900161ed8ec9010e1d3c6fe926f0e723f3c0368f6d000a27cc40588170bb609c43b942418e9e115c22f80491ed9071e97b8ec8837b060c8144175810e334c39e878f05aa05d20cfc4f309ee420c6108fec832f115476441758e5241f20a1c14302a7021c50941438e9e0ff420a907b08863b22093c74f08a903c66698459070a496c39b40b7810e164c05b40cd9c823fb2032c065146902de9a89082810f41fc04380b704463b2205bc0b7019a021c3a780f1039216cc2ba908100921d82078c0b7019a021c0d481a7024e3fb40e581470686358c7e040b78e9e033405b812701e2071a093c0870446069c7f680871bfa3b242ee81470b6a3f042d4914523fd03c605b80cd010e1d3c6fe81bd01e23b2409391ff27063f0400b814702823fb2093cdfd010e02dc38d885c81e3360c4579282816f021c11180b720f61d3c06681c9034e3fb40d5908309fe0694814807d035241dc0cb91910396236c242805d010e3b240aa80e1028e3f042d491ff1ac6115c5e3906d0b8a096c84292730cea49bc4c740cd810e1d3c6fe818f03263f040668ec9028e05347f69081034e03c40e780f70366050c4d7890b09de150a07bcdfd01ee347c4f940f78e9e205a078c087031e3f040668ec9029a42040c9874f1bfa16d438780f1102e41e2078c087030a) (ReplayFast.packedGroup 6 0x16b44ba86990d1e0224038868a814f193c38b80470d1d026690f80690936520a045c6d11de5021e42181ed080501de4c282d080db11fc052933d132d0196100800480bb0f64145864f130237ac1cb845080af07bc3c888f4809b1b6c377404989760dc2022c8fd00dd01060eb938a807f4a34002403da27e3c74029885a8077109478e403791ca2e12003d28d0a5d001600380052105001e02b907920fe001c83e803f08b63db4026845712b240a40228ec901c201242a8803c800b00fc22b805720f200ec020907f000e41f422d8f6d1e8637f41c5804d010e011476483fb000a3f0401b80e100da1cdc8fb817912b240a407a8113098e0f5c2b4873d0f1e000c241804921021d3c0d5849d0b62035405b919304aa142c066403f810e0114764804107f600147e0803720fe0384036873d0f1e001c83e84830092420425684af0b46420c0d5803e80af0124840804107f600147e080451d9200dc003907d010e1324078907e809301041fd80451d9200ec003907d010e109483f907901c2334c22c83850efe1cf43c7861910f901060228ec9008241e41658152808300ec1c583f1093a420c83f93e3104a0114764800720fa021c0ba80411bda40a42a884211409010601d849d21060114764907f01c2421424085d9000a015c003907d0102021c7f681a100920104836868104ba068c23c9077058a4fc431a4049808a3b240709085000e41f40409063132a098c33391a6808300ec24e90831fda06840228ec901c2421406880d300ae001c83e8081000a3f0404380410e6a1ce43ae817712ba04d483b82c506ea366c1ab81692051010601d849d21063fb40d080451d9203842ec80051f8200dc02b800720fa0204043874f27ae010483b8269034619e425393f71fde08dc9048f6c80830344069837519ee39441218a1526ee167201dc03b000a20bc6fb403ba0f61d3c7f68049008213fc27b908321020fe40bc822300763db202cc31f04e90106003907d20f63fb4020805928a60fec187804880b300147e080f3000e41f41c3848b010e1d3c3df87c30876462c222813904be3c449f982c5210640a483b8085118a366c4ca40499fda41ec003907d000a3f040438ec9006e01640aa804928a5016676480411fda41ec27f84f7210642040aa85af035600147e08037000e41f483d83870916021c83f80e100da1cd439e92270f661e3ca378445095e197c4d8908480833fb4020907e80931f0c992918b0e7a02c49bd400d881a13dc036800d0e69010622b800720fa1d3c22d84591eda41e40268f4303d625640bc8193205201240718040809306640028fc101e641ec003907d00921d7c924922f0a26059412a8551210606ac46584a1210a0974131906d0486418a024c199000a3f04079800720fa41ec245805d0102021c9bd825f09ee420c84081ab08563b240aa803700da03dc140873480830934836403f80061d3c343867d20da393c8424007a0fe0444043803f20f201247648cd30e7a1e3c39a92270e72038402b80411eda001c41f80591fda37dc6f681a7002e40a403e8065033a420c24c8e6880cb121401f907901121d3c939825501aa126c84282950cc2097483182cf20da115c7324059890a001c0ba8087007e41e40248ec919a61cd43ae873901c2015c3a7825f210616bc90989672052095403e819924e501263b88041800a3f0404580071bda3fb44cc9083034200147e080f300b201ec01f9079010e1d3c83f803b01ba05e4020848720f6125c394899f07f610a412a9245026d01061fe848504be13fc3b29325137500fe00380051f82021c08a8f6d024e41ec83f803b01ba05ec814842b1d9205542cd87351bda3fb412c89992105001e03b8f6d0132001c83c846b0899001e0208179000e030c814803f210600147e080f500ee3db4840808710a201943aa4041813201dc7b68007008200fc8419081000a3f04043874f014e11ac88e907f20f210442d184c9020214cc27a804922de3fb2080c0051f821fcc032c75d1f7e019204cc0771eda001c020803f210642040028fc10e9e41ec2798099014e115c235907f20f22154a5183a8813300fc841908120f600147e080c3205203d403b8f6d010e05e404c811520f1001e01f90830872001c83f406582ce3fb201fcdbf00ee3db401f80a308de11b43a78dfd0356118a01fc0051f82420403b8f6d1b7e11ac83c84c9007e41fc2088457018640a407a80870e9e0194052817910a21d6c3c583ad0b9a35ea032c0051f824204043804100c9030e00280c3210606c4080817927e2486a080d07f210201dc7b680c3210612648f39079000a3f0404381011fda03cc4288755244e5154088cc8920f50406061908303621264044874f020206b45ea8353123d030e03b8f6d030a030c03b8f6d087241fc00390810b4616040028fc11b0611ac2369079223a132455185b70e263ce455586231551030e03b8f6d087241fc00390810b46121c0028fc1010e05e46c1845708d641e42648411018612b43ed87dd00be14d2061d07f00ee3db40bc80e304b5001e76480e1000d01de0028fc100ee022e814817b007501de21c808b00ee420c644907b093241fc01d8179289e45d40888fec8117322483d9081000a3f04043907f007605e40bd902901163fb408892132106168c0614111800a3f04043859f0186))) (q (ReplayFast.packedGroup 6 0x23dc02b835911c20ce481b405780fa01fc17f9034801b0024006807d00fe0a6448288f70f360c6a006c057001a02e405d80b28173062405c40bd8312306a05dc07b00fe0bfc7bd40b9983602ce48288f70672238202bc0090e4d0036004841b00fa01fc81f898b00fa01fc7b980092076377c2d1903d01ce0034956846f0152006c747400d80fa01fc373903480130024040807b001a164c0598fa4801b003403d800900fe164c0598f86801b015c05c8dd7001a015c004807d00f63d7448288f70672238417f8f5a8173015c98d40b581760652059c96b1316160c4be40578012015c05a80b91d0602ca05cc07d00f601fc05e80d102da3d5c4818a788167002402b80b50afa26b403e807b00fe02e47ab8f67032a32242698f6101fe039428080b31e9103969ce91fb0d5502e602b80b9063e49b487340b98e3e05bc02b89ad12da1b3a05ac9ad1131015e37d80b500ad02be160837a801300246ef80a3015e02d63888d6924ca01f4040807b12fa24e44a98d9d0ffe1ef405c8467074e02d205cc649016b07d44cd405780ae262a057c009131626f405180af095224e2057c07d010201fc82d903b04863f0c820867f20bd002600487111316028c02bc93900fa020403d89bd12fa25ac2328dbb0ea500260c6800910b9000638985770002002442e87130012074c2bb88a300ae02ba059c4ff12d502be850844d1efe1c4c03d807f1b7e4f1c7be8f830b6e0ff429e890d1211015e00482491c09003698d932923c50026040807b00fe1bec6ef80091b2e098c6d14009a582377a000c07b00fe00046ef92c72582365a000c25f0012000438986570a05002612f80010aee0b240068009288602bc0c2808100f601fc0e089611f023a147f380571eea084c7c640af8a7a1c4ca1885b68013097c164800d032626a429e83fb0002306c70285770b3e05e403d807f0012065433282a5015e02cc7c2874d11fe11347bb8fa90bca3e7a059c07b00fe02cc7be8f4f0e9a05247b8820110d502ce2648952815f020403d8f9d1f463d440a48116801314f40bc80af001201f403f80e5030a02cc1258fb9207a40e42a48eb6816702bc004807d010202d2006c53d05920004702871302f202bc004807d0102218c7bc82250382266c33b800d016606142378223016b417475f8fbb0a92415a059c4771912089c8c0400d8ca219b4040807b08d211cc4b08fa31f423e9c3328e851f1a1a040a68a508003381400680b30002063c23481830c0502ce0068123023e3814389808100f601fc2ea83cf07aa11a4239899b1f0219dc739400d83060034953807d00f601fc0598f571cee07043a680571eaa084c7ac40b38b5200349538e0500fa020411286510cae060c059846f208d02ce03e807b0c063d7c73b8f590e5202e40d8400d9c0a15dc38982c90a7a4bdc0009067085e0be466840018e2614f48e892f70b52060c0578001016a02cc03e807b0c063d9473b85011e9211340a5800d1ec109d629e871312ea05d209cc1390999098e99486e284bf271438a830304220c040ff89a900ca238212ec025005a0d04903425b83ea350a11fc2ad1d7505fe14c818b047d056e0bf877502b5096637d83c684a300c448e948e84834bb4188423d8e3e062a107c79903ea33320efc6331a2907760ef81dd268646720f2c20f01a60792113c3af005a15f450d8223085d083612892ac83ff3cdc947837e83d703a4439881a83cf15cc590853711c60d120ebcffd028e3bb208bc4c9022e14d43d2875a838f0bfca288010837b388c8ad41b198f60a143664111865a1be408841ad8a76195a0d5c28905062cda0d1c333107a220a0d0c2ff1b6e00420cfc2ff26ce00420cec5170b4903a64398684819b03340c28ae880cf15cc0748066832f48e49fd4193824610ca0bed2ed02f900f617f89da80774e9c01d803c81db158c07640e38e26038a066c1a5019905f6164859682f7379441c41778af621620aec33102b905d6023856a82d317243d741678ac205f20b2c6c10e95058e644847a82c31b7426a415d8c8e08f2094c1f9025105562ee8ec882a7014c3f741439092089a09cc53d004104de17f82c9002104d603a8b14824f195c3b3403d8c9e049c9d38671077200f2024d2d30ff60122093c6110ce1045631f916282270ecc89f41118c8e1df206cc3bb11f647fc27640958582025494b82ad00423aec08889f2812b4a5c08889f3012a044c0ee804f055a212437d89e30dba23b47228baf0b82319a04ac11303ba013c94b8111055a212437d830702f2048c0988115024e18240c78323026a278c17685311ace14642a290f321d6412c7ca90bb1dfa4024245819902c2036404a413582220ab401093750a32151485d860503ea2842093c127055a06cc0f3412785d60bbc4344115855a00840ae4113855a1824193411180421c7414e410190921beca33895081ef466c474847e81eb4a3403240f185fe1b6c15588e906221a9202ec711077a4f8402e40e38e2a14aa066c1850d41030e1de81fe816f083470040b1823a049409440a78b7a18da04ccd171c8902262ba8edc80e3193c38b80710b661a6498f8089014e46cc9de870f24220262053c0890e2e193c03886990b660dd468f80998a7e01a2044c7170c9e01c4347931f0d3216cc0fa91b30386347c9458099104501c63278717014e) (q (ReplayFast.packedGroup 6 0x4aac132807c804f005401282ff05690056029802505820bfc47480170556008416285d900a2005405683d5079e0b644af815300520e3c9a586590e0618b42c8858d00d21454633862f10be03cc1268695118a04ec379401580a2009402982c105fe005c47494870556005407d823703da060401385a110e20e34a33810b136e115c32c91810a8e0164a4d84410b1a4c542a685530cc64c64240849b04ae4b9c06e932280b319640c0802100b2018c984825281f7014c0b481fa804f0094028801500a60b0400b82ab004207b4013810128ce24b44ab806905ba217c489894d0bfd009e1558181002e00844a2802705ba018c37d86b7106a17fa031c2ff11ae151c32c8440804f0bfc46b85470cb201a4220401580a6009c00a81fb0af20d52028c025002e174c2ea8e0b0bea0b7402885550f3a01a40b04051802e009417f88e9198100964748af9002f052403180fb002e0e2c02888e9028249ac15580530fed005e1c5805111d20504935839f055600840128017130e20949f180c112260bec17a85eb0be60bfc07e884d096e48641ea85190a8a07d413686930946003c66685a71766381c6774141a4d60aac0108311032e057417d40fb829201441c5926b055600840a080fb020a261c39486c3122601a20a0c6b70d7a0524028838b24d60aac0108987104a4f8c07d89130be6170400b80f91b4a02b4a3389b705fe151c7438c6680c7018c0a440fb930e03440a040518df60e2c93582ab00a2018c0ad822f275604240b786c30ba626d2031c987093e0e2c03183f480a30e2c0a5838b10921bec93582ab0042058c1938051058607b44a8810902de1baa028c2ab064e0e2c424805101f62d2a0b1c38b24d608b40ad8017071607d47f280b9015a0f4c2bc8f4682b7212437d82ab125905260a4802f005a0aac014839500360e4c0ad8069112a0fdc069820b01a2247c06080731ace1b6c11985450a8e15cc25e415b8292006c010918f0ed60e4c016802905560b8416f8d670df6164490b8f2310be244c2a785e30332253439141498292052e06083f08293056c010815902c60d4c24f814b02920b7417f926b07ea15142a393e500c639144a5416382b600840aec91307e1056e163823307e20344394806902920bfc93585450a8e056c02a80611295056e0a482ff0a8a0fc4063872900d20fd49f1926b0556008417d85f3040a225c0c081f903de1a4c633414ba54e08ca0a4d2a70ed504de60f8a63181103de19e837e80cf08f4292404d80be34b40ae8c5b00ce0c0460a813702c6013468e853b01ed04de02f8d2d00ce1b6c17f8e1b06c604dc59981f5007903de07b8cce80cf2e3c0a48d2100ce080415e803e82932e3c0a48c1500be34b40ae8c5b0db2058c68e80f7199e36dc0ad4067a51a2e3c51c8149182a019c5ec868d19f5019e0a58b33171e3484100803f1472052460a805f1a5a057462d897f0de2062468e80f7199e06b467d81331fe2145c68c8067108607ac15c4189917a052e51c8b8f0292305402f8d2d02ba316c4bf81370e22052c6908cfb040204cc3038d1d00ba0adc327829b19362874667945b0c9a1a34364931317b21bc46e3418183e6225a0aec15d0c4e34b20aec3fb00420574407816383ea2ccc0a5813682bb184c69040f782ba056c1b18cfb1f8a2e3c07b83a71936500451c868d17b221e403740f782b603dc39586071a4103de67d84b901ee142426587e50f76365469340f781ee057602f8d2c81ef131c0df926502b628744bf855d0ca209d438b80f722a60c4470b819e82b718646954137982a08dc14e8d2b026e191c198828306da1eac0ad81cb06620a0c09b836d0f56191c0ae8ccf24ca1b249e9876e82bb06b41f786191a39056e7128e230ede072c3659264826f04dc6f0862518b504de09b82ba829730543a0872b026e06b49e98d2724ca333c320891082930b1402f8d2d0422047c1008d20823f0c0c108803e822f086446440e5842e3faa05ece25037902ee18088a10e2a02ec0ff89f30e2a2f0c26680bb049e1abc68f85b30b260c044508e4303fe07d426685b3000a0f9c10b8efe81772f0c35a90868173092491d40b18bbe43b2048c4d70a8900362b286f7138e004c0af800d0b02353c1db86c70ae614dc59088431ac20434321848d1bf630aa006c15f065e159437b89c7002602442c98bd310861154086854f0a3a056c8ea8d071a221dec006409182be05e44e380131bea37cc0488d4f039614744218d61021a21ba048c15f209a0bf457b85ed1fd1004e0fa83ff0026212419488b5113a25dc49a851b07c5004e009811d012202c2009c3c103f207c400984a507b902c608e80b1024a250c44d80b907820fac0b1839c81730f0416d82c1089502ce3299135135637fc34740818d9224ea03fc5610d4501f635786b71ede017c2fb8ec10e41000602f800080f74d6c304878080af04dc3a040018002227c12f80570666241202bc07d010201ec4be8181097e25aa006c6c72591002629b87848003271412f80010012062c02b82ff00ae003403e808100f63e4405e904680af23dc004800d120a0d6412c807d010201ec03f832b1172238419c831920a23e643cf818d09fa1f040ae89bd0e22251c4cd8db113650036004800d00f601fc14c890511721f843d5878702ba0abc4de400d801a484c03e807f120a) (ReplayFast.packedGroup 6 0x7de02f8c1083df017c69241eb80be22720ecc05f138d075602f89c08393017c5e741bf80be2dea0dec05f192106c602f8bfc8347017c65b41a180be328a0cfc05f1855066602f8d60832f017c65d418d80be2faa0c4c05f1a2905a602f8d3a82cb017c679416380be23ca0b0c05f15ad057602f8b2882b7017c677415980be357a0a9c05f05424f7c6a7414b80be2eaa0a4c05f16a9050618f932682771bec15986c2824f0a0c5b44125842e3bf208bc2fd001d041e903857b0246004c310410585fa0d02080c2ab05fa1b7412086c281b315ec09188be819721cc29b8082817314f426640b380260252052cbcb0ff10256010800b012a2002050c10f110a14449b640998056156a041c12307962dfc1e8404983ea353c024804b0c323582025c0b31c990126026804b18560124195875717d5012e051869d0026048c2a38a84809334ec2af8c2b19e621ec02487ab06da0da413f8337111d010e87290e10aa2411200cc2c91a15004e009853b099a00647bc8e190246072a00cc0131c32048c29d84cd0af2164c5e987130831004e02f80430096006402683bb0af22ae45298013076e34ec68a85171a2a026431c865906de020c3638d4e81332cbc4a0404380861c2432c88fa808715e41dd847d05b61ae429b80cb008612c44a480d88097010c0ea83ff0af20eec09184ef098612dc278850900860064026859300da012c4b48a1b0146017c69d855f03be34546b08d4f0bda2d545f585050d8e1f24088404b86b2012a036c05f076d018e1f4843080970c140f490de8033006402583bb135a15e423f80a30315012e00c804303a900661dd80190a6e0e2406c80cb0cb2018a00cc05f00da196432a8639009a2ae41db8d4f0d8e012c041850900322c22041c6f70ede204469d91d915ad00660368655077619642bc84e90d8205944258019017101b62bc805d077611f40418d4100da2292041c2ad00ba212c036cfe50df9018e092857908fa391415c806c80bb017c009404b95ae0cd45aa40438086196437e82230776040402186590dfa02841118579077611f46a0804b16fe13a2025c11d0556136490088948087041c2bc804300c63cec0ec80c100960ffc0524043820a0eec1b3810700860eec2bc847500ba1c143848117010615e418b82050d7a408a041c3bb0106026444941178776041c08280d908620f7c06080d1039237940e741078bde47fc08283bb06ce11da082c3bb0af2088c0318477256e19ac0ec405585560bf44c9404380aa0414021822322d61c1c6be410580aa0eec2188c8923fe017202ac3bb0af213bc2f786b30d721af4360923d156a01741118431127e0fb42f8947700aa152a080c431077615e4429409d8592027207ec60b00e900264e8800881f70e7c1d1835b00e90046005801081e71b6ca2840d981b20e22078c201023d0376009800a81571e841ac80aa81671c0c059407581ba01d404e82be80eb002c0108bf701ba0afc36c836301e203cc63580fb0e561d0403a8509034231dc0268b35189a0c7459640fb81e631ac30c8c7a81e703c41b182bf040600ec09381f518f649946268b0503621b24198812b0d463702078c363039501d612c807525fe076206ecc710bb2002c5bb820100160afc32b803e818b1bdc2c18b38815b1bdc62a405d877611da01dc03b0602193c0568303013604a4397802d0a3e0172056c02100773f1405681f5007607dc9d040ad8c9e1c4434c403b80761caa02ec071056e01742bf409d8e26195c7a54091822e149a03ec5bf077d01562fb923f00a9018e32a9252800300041c140598002268a029c00112b9010600093b2801f1704029827300b21c9c2eb87091e961c343828981001e000c9f086dd00c6081423d83ed07d611342f8809d00fa02441748041113502761f5804b26c600c408389be8123383c4d2830c80fb204c20990b5213a42e485f8f8908ba18c465940638b82014c2eb870500061b747b5921d07d6226a02cc5c100a6260413986dd164a0164175921d0bee0fb4a3b40598b82014c2eb86dd04e60acc406870505ee0814161804f020e11ea029c0530766000c1e289230dba17040b492ed062217540208e5a80a71b7497683110766000c1e289231c6e003c2e0842522e2226c08280fd1b0e294a020c0fd05850096851828505122bca00bc11913ad002e00b82ff004200940058c7b0c3231ac0fa81b10c3a274a014c5650099009e32186c70512068a012cfc5002f002c15f40158dba382c10385f48017005400b800a802b005400b88e9004a1b74013802905c64872014c5c10dba0aac1888e3723a60aac40f84df09b6000c28f4027804a1b744748017055605a40138311000624b412e86a4804f014c0128041002e00541718e0b0d6e0e44014802680a7009463380418dba23a415582ff01e245c4188897909ae112436140258082148402088e9002a014c01282e300fa0b9c00b82ab0ba61b0c048919480a7005c17f8af8808301040108fc5013a014603881ca80833f1415a40298a8e1c5c0298040804f23a400b9194802b009417f80150dba0ad42ea802505fe00544748017232a151427085470b6a385a00ac02111d2009400a82ff004e00a400b8cc0805317540f885d300a60aac1dc802905f639ac06280d3112e183a014c1f105820bfc155815905ba0d4444b810b0d86)))) (q (q (ReplayFast.packedGroup 6 0x17c6dc821b015a036c0cb863d04a5036e00480fe815b002407f80270df639340fa805f0d8e046c0ab80090052056431e80351b72086c2de8df1024210fc0f7848f08ae08dc0b48029015a1c043bd858502c2067c0ea806d1b5e24cc9e8826901b5048625f818882370714013c1f5001200a402f819f02c2009c0cc40ff82c20ccc0cf402783de009a06fce81110902fe031809481670ab4059402b855a2034015822f02e102d60ac81ef014d00ae01581dc81671f340b883268113024c14e82271b32392a03ec04d0af6059425d86c9033e15dc2be819700fa1bdc2ae808900be02cc0fa9313029102ce326809983ea0522044c16510f61b1203ec70d01120634195819e80c7013401880890c9e002442480b30692089c14e809900ba0ab40fc80b50e1a018c53c89bf27560b844a1802f098a04ea031c063006201740fb8849055a07e40b7894302ae022432780b3016a1bec03e8e370dba00546b384c480fb0564132820300f9018e0b78031011221240fc80c122d61754031889a816700240c581c3055a00c400480890c9e0a7411f81af017e0c1442089f28133003c1394089855a03b40cc86fb0012062c3fa819f009a02240b285610d921bdc06f80ff0e0202cc04c40ff8df600240c587f500fe0262076c0091ad902260048089006207e414880dd00ba0ee40f880210dc102ce14387b10f1a4f5203fc331033d00c6018807f016a026402f864b0d8e065c0f7804d0386158c45b819e80ff03b40cb89ed0332026437d87f5033e0a1c198804d0dee017c36380b300fe0592076c04d0ac627b40cc80990df61fd40cf828706621bdc02f86c70d45037e00480df049102d6384800902a5028e191832102ae013410d8252813300240a440898df62d6c3fa818a8063062c004c15900120b2c0e18089028201340b6815716b607d402f80311c92439c04c81e7032e062425f8401039e048c421409985961bec3378198806307d402f800902de01340ab86fb059619bc0e18b5b00620b440f38198811300240b7808905a20b2c0e193450113002402681570df60b2c33781c316b607d402f82ad0642056410d85bd03ee00c408a882b0fa245040cb400994f20b2c00480990b62022204cc2cb0012028c0fa805f038605642de8581009a2d6c04c86c1064e086c1168115112e20ac0b287d101da065a04cc2cb014615dc3158098814715dc65a40998df60b2c33781f5038600240db805f0b16137413286010331002616581c316b61bec33781f5016a03fc09080a3013209440178009012902662bb802b0236002404c40a38aee028c0ca919d02361b3a07fc2cb03862d6c37d866f006207d402f826303ea013402f80ff05660c9c10d81590b7a045441387e71b2903fe16581c3038203fc0268b5b0aee1bec33781f51c2216741af83050d6a1afc4a682791caa010c86a83d7071617fc6aa4115822a065a07fc1bb059502d616581bb0d820c9c35e86b3009a1bec165866f038607d470880ff03a202d41c784c11aaa017c131804305ba17ea05ac6c10596070c5ad8327045a091c2bb80b483a30e6422940ff8d820c9c2bb8659014603fc86a81d085a305dc00542cb83ea017c3ab8197059600d40ac85bd009a36e410d8115059a36840c442cb833209ee0fa820f8c32017a0f3c19702ca098c16541c5806a29e20d8c199095205a20d1c1a3051206c20b3c2d921e1037e31c820f03ea35b2018c0a30afa196431581f303da00c4287809480fb01f40cb40b984f60e8203bc077004202e40b280210172070c136810f02c101de03b84ab021a09b406f8021212614dc1688b21038a130c99589611b0d037e03b802103ce0de43494077821a008403b8573021a008406f801305ca0b4442186b90cb6367a0afc15f02cd0b6687c855120910b56132860700bd0b3e6aa94510db60b3c5cf8619172d0b3e306860717310b360b48583031106862af856303410b2e25d8400858f0fec1d542bf87f612ba03ac40700e90aee20280748573102403a42b5881a01d2157c42100e90a9620780748543107403a406b80d601d214dc61f00e90a5e20f8074852b189403a405580aa1e02147c719059905ee255817a80bb0adc02e42818ada134213dc5cd074909de35d829682cf1be479240c582ce0312083c107004109d600581e884a7158c2b74239821e09b2014c02902c1073e1d18074833710b4205807481cf3b1c76282391cf101b60b4819f115a0582023c6690d1d00d6721803503520a3c90f8e46806b011c01a81a91c8609d40d4871706e6073a023c0351c8601b415680470352194c0e780e704a60b0418f92db280d01b60238846806b09dc72181cb04ee06a4721827b039e47ec073815903da05e4721867913ee002c80b81f307f625c402685991caa01b487a90f91dfe3e5c21f843d006a066a13dc2770352390ca3142779c86011c38b81a904eb194c1ae40478e2e194c9de85ad0b66011c34a4273840650ca02fc05f1a9d012602f804881bb017c06e40ab80be02aa006c05f001909b602f8a5283bf017c0ef420f80be083a132c05f1ab1098e02f89a68457017c115425f80be14a212ec05f09cd095e02f84e2849b017c354424b80be17b2124c05f1699090e02f852c847b017c1b7423380be2e2a113c05f1025089602f9026840f017c589420380be3b020fdc05f15f5) (q (ReplayFast.packedGroup 6 0x3a41cf80470026032c0cf832b009a056411581a1014d011e0068001024621cc0f681810796151c0068009001602ac633402f801a00c40c6401f8d96007c008402980221b2a00fd207003d00360048047015a0634017819702c20144023804b000200a4026851d25560032014c00900be1b1c02380ad04be00a4119811b0eda46dc0c48169288a0132028c02f008e012c00480ad0466017c363811b000200d40058359026a1474036404b808e00bc0258009015a002412f825700be1b1c01482330e021ec4004822506d9012e004819e808f00bc02381490012017c36381610112065a023c02f040e002412e802900be02d40cb805f000203ec0154035801209d2017c05f0002004c14d402b8012072a013c04912cd0026000802100ba017c004804b00120004010805d004e130416a85c70201009e00482fd0002275403d8021020a01340428163001a07aa004c0010042017400482d4803f000402e801300c605dc06c40098002008402e8009240e007c031802a803f00040108013003e0564004805d020e00a402f86c703de08ac11e876d236e062402682cd2042065a004c0010042004c02e822b02b2007c02f86c704da390c0f68009004e21cc0bb814f024603a457b8181057a042c1cf8157009a0b342ac8196804f07bc0148189032e05840b4818d0362145c2234009809a00040f6884903020ab40ac8013059a164c01382c311521b5c004802d08a6065c21e824b203d002600081f3001221245a5895701660ec41f5839d1f8617e2013c001059a002401482ad03e621240c0805d00be05642de8013023a1a44722884b12ae0fac1ce821b0872045441587d12772062200fc0010e36008429b8573036a07641258087000205ec0b080210026065c03b93630292024c33282c11e990006013802f008e008400f814902ca0a14306861904ca017c9f08197000201dc13680350296077c0c4824b215e14443f287df0fd213f43c9876902a2085c18482d702c20aa4031818c806b045c0104001804e0084000818d00c605840b2826d00f600d2000c02f0c1a099401380210c32017c9f081970cf206c40b481650d92011c0a48285003e026437c832d022202043b787c50f921cc4419868900a231140a581df0312092c047826d10f604bc25c819d100e141c2c3800080a3009c17e8021005e19e400782028093033c8e1401f804e00bc33c92650092007c107404982ca15b40cb404783ea017c30c802f833200bc02380270e32012448b800510f6150c9768124809321ec0138e430092017c025d45f0c0e01541324049804e00843c081d90e32193c0f88129001e03e4647826d0a864bb40928154808f0664017804700e2017c0138e4302ca01240e1826d0052233435d82a71c9a065c1d38159058a077c11985bd031214443564049829600bc0cc804904823932024c0270332390c038866b28ba48ec0ac802f02ca017c1eb804902ba07240de821d074e4292024c159033201c402f802700ee12e41408196808f01c401380211c860ab403188cc805f05940cc804702d2009c1368077005e01240cb856d031204cc288936b215d01261a58026805f009c0ac807100be01dc17e89e1100606fc3288e4d051e21040174047804e09b40cc8047021e148c2b382fd0042077c0b0814b0312018c0c680490fda50fc026404989721b24969883b10ea16e41cf898100be16f40ac4047808e009c010826d0a46159c721809902c20524031804d0466063425d8422808f009c13682fd006b052c0508188805f48042c6401f8042007c06193e10446080c5004027805e06640b2803502c2067c3648035005200bc04c83330472011c013829d044e012476c80bd058236ca024c33714f2055c01a80290312037c1364047813208cc6ed87ab110d00d604c8035008e01240cf8165032e1b242b6827b029201fc0ac81ef02560cdc025818d0566028a025c19f04f6052403f815903de02043c6828704750126023803500921834132404980164f841074047805e066201ac035031a00bc05f4035833e052c01a804705520cac18381e9005e09b402581a30091012e136802f0ada056c1448049814a0932023c30706b207a40178099060a38ec1129494806b0c1c1ac81e9005e026401a8049044e0a7413e4035805e499401a865903ea1edc182837b0d62319a01ac02f044e05243998158805f0144056818d00a2194c07682ab024201f40a087170cde012c70b803500d2395422980d3008e00bc016820b1bee0bea0a0c121009a01440fa805f015a08cc0cf8165009221ec0cb832b0d350486026805103ea17f404c816502c208e42f440ed809a01440fa85fd015a02640f480ed0052097c0a5815f02c103b602881f50bfa02ac0cf9265013202b40f4823306562082055c0ad015501460cf805101da0504038897b0bfa052414181650466026409d8120828305240f7819f24ca026448881648277158402640ed84ba090c2be80ec80a304ec12e814902c201440cb8093033e0a0c0b2809900be098c49285cf0f1a1a9c040413b8132065c0cf814902ca15b414186c9029201f40768233048604860fd914881db1bec07680310e12251a08dc64903ea017a04cc09900be18f40ac409982b2190404c4089a6c6022207fcb591a15036e15280751df502b6026811b02ae0564013803503ea) (ReplayFast.packedGroup 6 0x3de00587a281eb002c9b940f1879a0002037c00b00dd03be005878281db002c93640e9801614aa070c00b0e59037e005841881bb002c37840db80160a6206cc00b13850356219800081a73d0400040d18c360002067c00b1185032e00588c68193002c45940c3801622ea060c00b0ef102fea548000817b002c9e240bb8016518a05cd451000102d600589f68167002c8fd40b19c0a0002057c2c9000102b67d980008157500400040a98ea20002053c72b000102968e68000814714f400040a18dd2000204fc7130001026e372800081331b6c00040958db20002049c53b0001023e38880008117002c60c40898016303a043c00b181102160058bf88103002c5fd407f80160d6203ec00b182d01ee00589f880ef002c4fe407380160a72038c00b15d901b60058aee80d3002c5b54065801630a2031c00b183d01860058c2480bf002c61140578016307202ac6e70001014e29c800080a33b4410a8eea809f0004005917f01a603040b9849f06c1009600580248097002c39240198032000200bc00b002d00be005802e8093002c6ba40478016005411f404580162672021c0010a7600f2020c001000606b4006403f8582000a01ec0010cae000a01cc0010006004c32b403782fa000201ac0350aae324c3468bc4806b012c689402d800200b401d829b1a6100b614a8d38804f002c57483448023002c0e5800b000200545c28cc918120ccc001801114560b240998037004e08a43cb87ad25be0dac678827f0506427c5914027801600040018011059214f419b877914f22e1c574899f01d63c4a00bcb870545005600082ff0005003e0e5800b80020c0c001400584323a52001c00100060aac00291d3009e1bd408c800b0db6275c3d3800f23764bb40a280af125a13ea002c003002a0112001c003002e246406486d48007000c00b8919000900760139364800b00740024017802e0132010c02100560d6200ec1fd042a150414590b2802f000400e801704222a5a00fd34f1481005e00b801f003a03d407f4027840203fa00bc0cf01a600742ca8016803f033c069801d0b2a4d9400bc00321be47bc002826f217a4bb41098efe8007000400e800304221c5419b8015002e10e41bf80ef004e013400f802d26ca5184058811e805b342c4f289411721007e000801d00061c5419b837f01de005c013804d002a2bdc10881ff056203c407f40178002000c01084cd003a007c46d80170a7600b473e91bb000202ec001402d8002000c01a82c2803f0134000802d0006007400f80490e2a0cdc1bf827104d6005457b821103fe176c07f82b104ce2e72016c00100061c5419b837f01de007400f80d302860124138828d04aa084400a809b0042133457b842508520f7c5e1802d00360e0433586b5108a02a42e682c325c201346c4811f145a1184021816700b600e416380e10f6a1ee402c805321fd007e00080030e2a0cdc0dc801501360084266837f01de035424080f7003e127421283e908522f0c1bd8e530d6a0a7c161867925c2063c026800100061c54010801515ee0cdc6c4821103fe047c1308a2d08c2059c02d80e100821e3c15f401f8002005c0018715066e01a41bf80ef0042007c14f8b351d221ad497684311afe0b0a00fc001066e01a4001801f006b1ad45e1401f8002000c38a833706fe0b0c12781911c59005e00080030e2a0cdc1bf80ef007648aa00ac3010001000e0008337003a000c36d82ab1f8a002c17982f5002e2c2c102853b18360cec027806102324f14098895701a20fac00a40178002000c15583370db60bd4000803d0002002c15586db001e0adc60d80170675000e9768001007e22cc00f803b062200d403581f5056e0a7400189f3251a1b647a584950b8207e438481db05862ebc0898130806b007c0fa8001003e00ec01f829d117600d4772401f800200fc461872d003e186446387411166011c614804b8d1a2fa2023c001007e230c00f8619118e1d045d44045803a072a01fc33727e236e419e81e325ee27ca00ec0011bc20074022803f0056011c14d88c2808f000400e803f008a00ac459806b254e00ec0fa809d053a22ec94688c71dca01941428126803b0074022c1390001007601f801d06b227dc9f882ad0259007601f801d05163bcc02282af21b501166f08000807f39b4000401d800200fc0fa809d008e4a3400e8501008a14f495389f2807f012c01f801d85861ff400e403f8002012c28080450a7a4a9c01f404b8096000401f8de1252d00fe000808b013a00fa025c00100961c4c71e914505861b0435a8ee30dda14f41e780b921ad012e903813f00960074023c0012166027c02b928d008d0076976801c809746ec0ed90b3008f08540024045a5ee040a01ac285208500ae000865727e24a5c0008657006a036c000865700563bda01ac0010cae00ac15282af21d100c62e58e570bce0914347402f8306072a015c01100020ab49f8804f0042002c11f884900561b641fb80c100e601144f9402b8df6359c3698e7f27c603446da8c6280530034280893709d50036000857b0019007e30388c2801b15cc26681ca8013448489482b51e51000600681f5001a0004038801f00550006000800d00ba03740048227053a025418280351d59007e000800d00ba00a2006c00d0002007c0178001001a00c4119805f0012))) (q (ReplayFast.packedGroup 6 0x30406584b90a2202bc9328dd8807301fc070803f1f9500b60068033005a4e1401c8cc900821b2409d86a2808300fc6d94039806600b4099801b0c1a2e82016c03f1f6100a60068073002a1bfc1988b23004a4e1406d8b2b0a2242bc02380330fd23fac3b4821702a1008609984b90a2237646e685011b65000600a800100420fcc007402180fe008c0398005a5da00fc0028fca80270084953806b0026008e4fa8064802700fc74a4001802a2ea4000803d001a028c03980470066344c09980130a2233c2009cffd042a3fc2000c065007a00044fa800d007a0004039807f002600fc0958fca802700f4051800100e601fc01f8fd51f960a0c025400d809a008c0098055005a024c029800d003602cc1fb917500521a7c09280ff01fa344a016c0230af600b4028400d808200b49538093001a13a2016c0550d66010c050402980ea44841578f1e80270054009859f008600f400688c1001d004e009802901d1004e00980291a05004e009802980a6006c2b980550b6e047c01e8107001a037c07584308027164c02a803d0152010c014803917b61be403f808d009a03cc25f80c701062e5407782a900aa00b45ca805d0152004c9688d311a6a329403885ba80ab009c02a819b007a009c0064055804e006c079809f0165014601f84ea8063011c047811b0bf217242e38693006201ba027c38b009d012e01d8511164d003601f83c30762012c006800f017a004c02881a900ce020a028c0bb0869003601f800d09d61acc05c404b8762006c1ef80d50165000e0f28002806b044400140339152000a017c09b0005009e02a80028047003c01380d2803f0054010401b8006015c00480550a12027400781170046399c00d870d0aba15ec2be804d030e1a6400a804914f2036c37b8417006600bc3b7801f09761eac0748121010a1b1403e40338d8e1b24671401f8dee105c017896f0976381c9b2801f006a046200dc015003500be043812b27a1006e04e81171232000c004809d0092003c05e8115022e008c73381790166015c02a818b007a45d457b8079005e0694066899f01760ddc06b870f003600cc33980ab00960fac0534033812a481c631401b8462006c019804b0ce6196c22b87cb0a5e025c06180c90e7e01ec0288d8501ce016c02c8ed480f7087c0a3821901c9012e0018377022a02ac87e80a7084a012a03cc003001200f457b809d0166012400781170046399c02b807924f645b203cc00300aa02f403d86730d321c140558115014e0fac03c40a7812a0734458843080f702542fb89550bc231744ab40798006015498a870f022a025433985e70ca226fc26280d0804702740598117001e025401186fb002a212436b82ad03e603d40c3899f02de02fc4c440238006002408a80030012027400780b300aa0054024807b014e083400182c10006002404e80b3022e008c081800f012a0054024805500f6029c06781f322da015c45880b503da082411a887f01b2012e03c852e8047000c004809d001e025405980150092015403d80a7019e07cc8b68057116202d492786530d320644026804b01da4b740d3807901c6008c286839b1949038e00f850c819f0af400140b5812a113c1c981cd0d2d029e72a810a80f744d4a4181d280f311dc0648023023901d603a82a51e51015e04e8117016600542e0803b012a19cc48c85f68013000c1608015012a028404f8117001207b410480a70206003c05e806d009202cc38187090ce617e413b85f703e6359c3e78067030a0b4a004c01500ae0254050809f001e048c04a80a1013e015c02480b322ea013400780790e1603c427581290bde041400983c907e2019c8cd800880e3157c2b18ca480db027c007870b0169015e0898087012a0284071809f001e02f40848057014e045c566801500da019404a80a1013e0124059800f050a186403d8523025a033c863406d80e218640364113812a0284071809f001e02f408480a7022604be671861919e1044e04a80a101c6027c0078057014e045c566801524ca044c198812e825b1b5c0968142825f0124059800f01b6277436b81430a4604b6075809082270254050809f017a04240538113025a1b24012812e825b0ed4291868316a5044e36480a705060db43d593d30ede4e54323812c8213000c38587030e1202542e090cd0226226c160810910c104b658793e11a99015e05380950142027c9328cdb0d92015c0968b3b050634e4323812fa7a64f42096c3311675015e04a80a1013e015a095c08705065222071c015012a029c05092a700e6027c024802b004a04ac07182a1218904ae77682af21a104a607884eb2886061408240618c760182093c0f7052502d628080d88013049c004812501c1012605a8048821304248df401180222ab2093c129024e0a5c15d8f0482533c2488482b5221d049e78582b92215047608e8b7c81c7038c95c80c0801300240938f1f05763caa093c2970572448a092c583005904860d5836a823f1274079c00d07be213c26084e88017002c0bf400181e6000208ec00b0279027604e8000807700ec000411b9ed2000208cc00b026d045e0058a9680f3002c03c4115835a0002088c1c70001042e0058258819b002c06640e381c60002083c19300010416000800b0ba1040e00588308203002c20940fb801605ca07cc00b03c1) (q (ReplayFast.packedGroup 5 0x1dc51b800f09722914003865d015a28643038a490062486436f89ee800f001401e8003000227a40518a41146e291400b8a4d0c7a16f40038a1904420132003c00500ee003c5228013015609fca4b89ef0022013406289ca800700f433d80090002029404c801d000602440038436803b10d401e4007800e013a006c00d02d500660068cda802f00349324013801a13e2008c0070ced003e0068a2a801700346644007811e0002002c03b0003006c0008a510c1a2922000c001021a0054002812700310016000810d00160ab402680110056011c00a80dd00264bb400380050112002c53c8157000204340088015055a037402386fb00f6024400d80b301f200bc737808b1b5216aa005c00b002a008c306801b0195002e0008015021a002c01a802f25da2bdc267400b802e040c00740078002001c144800b021a005c00c800f0036005430680cb25da033c08680170036005401580dd009a004c03d85931d8e00747774019802e005400f807f00920ab406e8012802f006c00a928c801f4bb4297400b802a0004081800f002d001e00a800100160064003827f0206003e01a8af7005e1abc0074007802a008c03f801b25da001a00cc00d0002043400580150df600ac156804701ba0044009801b01664bb42e18027005e0fcc79888b1119d004e05192ed0b85002e000800b021e2b52008c0150025002e006800b03ea04ba007c0b103820404420800e801700340008073025600f400580a300224bb40074011801a027c00a81b50aee0042007c10d001d002e006812b00e60054000810d001600bc9768af7001f075c0a6887680174bb4006812b00e60054000810d001614240a6887700da0282005c00d025601cc2f1800b0316003a005c00d24ca04ac0398087002a030403f8c0b11a6431c714915b004e18e43229153001d001600680870a220222000c0050002006c005860d04b5002e30c8005800a005402392ed0016004e022806e801700fc10f4005802a01fc0118005051603dc07d800b003603b40518f12801700540094001801600046a6800b0c0e006c6ab400b800200f400a80730016028c0578025059e006409980210a223f342808ffc804300340398015007e3ec40d9803301823f2a00cc60d0031002e000800b0c32018a005c07300020094006800b0c32338a005c00d24ca005430c8b431736191c19880211a1100060008295001a01cc00a80010052021c044802500c201a401680370016008201bc09d0c1a017a016c00d010e49942b68037013a18340404029805200040398015004a00b401c8add1656030c6188ae68073003403f8647007200fc6d98fcb0c1a) (ReplayFast.packedGroup 2 0x97680050002000c2848009000e29143038a48800f167c0068523001500060018509000e000401e80090eee05d2003c0191a0614445204003807a00140038003014600446848d31002a003c5cd40118022181c00d8d0a802300f400180a3000e181c00d80151a6a2e84007c0b70099001e00a80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39651 : (runProg 6 (evenMask 217) (s39651,get4 s39651 0) p39651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h80 h82 h84 h90 h94 h104 h107 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s39651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7248 u28 28),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R Z4839 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u52 Z1821 52),(R Z5608 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2667 52),Z6420,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R Z7593 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1183 20),Z4991,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨Z2888,Z6723,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4464,Z7769,(R u65 Z424 65)⟩,⟨Z1427,(R Z5254 u117 117),Z1427,Z1427⟩,⟨Z2208,(R Z5800 u107 107),Z2208,Z2208⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6847 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z676 u16 16),Z4654,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1659,(R Z5469 u117 117),Z1659,Z1659⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R Z7283 u104 104),(R u65 Z26 65)⟩,⟨Z1041,(R Z4862 u76 76),Z1041,Z1041⟩,⟨(R u52 Z1837 52),Z5644,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2683 52),Z6492,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z292,(R (R Z4120 u63 63) u127 127),Z7636,Z292⟩,⟨Z1232,(R Z5013 u109 109),Z1232,Z1232⟩,⟨(R u71 Z2023 71),Z5735,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6752,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,(R Z4500 u117 117),(R Z7824 u104 104),Z484⟩,⟨(R Z1495 u94 94),Z5275,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2254,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2254,Z2254⟩,⟨Z3319,Z6868,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4698,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R (R Z5502 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2456,Z6076,Z2456,Z2456⟩,⟨Z3595,(R Z7022 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7348 u104 104),(R u65 Z62 65)⟩,⟨(R u82 Z1103 82),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1888,(R Z5664 u109 109),Z1888,Z1888⟩,⟨(R u62 Z2781 62),(R Z6548 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4326,Z7697,(R u71 Z322 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5039,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 Z2117 121),(R Z5755 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6776,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4564,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨(R (R Z2290 u76 76) u107 107),Z5855,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4729 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1752,(R (R Z5531 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6160,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7097 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,Z7567,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4936 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1945,(R (R Z5692 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2832,Z6644,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4367 u63 63) u127 127),(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨Z1374,(R Z5231 u117 117),Z1374,Z1374⟩,⟨Z2173,Z5777,Z2173,Z2173⟩,⟨(R (R Z3094 u28 28) u64 64),Z6825,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z615,(R Z4604 u107 107),Z615,Z615⟩,⟨(R Z1605 u127 127),(R Z5427 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2354 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z6925,Z3425,Z3425⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4803 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1787,Z5578,Z1787,Z1787⟩,⟨Z2625,Z6248,Z2625,Z2625⟩,⟨Z3708,(R Z7158 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7253 u28 28),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z4843 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R (R Z5616 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u52 Z2671 52),Z6440,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4064,Z7599,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1200 20),Z4996,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2902 u64 64),Z6728,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4471,(R Z7777 u104 104),(R u65 Z431 65)⟩,⟨Z1449,(R Z5260 u109 109),Z1449,Z1449⟩,⟨Z2242,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z6851 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,(R (R Z4670 u63 63) u127 127),Z683,Z683⟩,⟨(R u1 Z1675 1),(R (R Z5477 u107 107) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2422 u63 63),Z6016,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3530,(R Z6982 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R Z7322 u28 28),(R u65 Z30 65)⟩,⟨Z1049,(R Z4866 u76 76),Z1049,Z1049⟩,⟨Z1853,(R (R Z5651 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2722,Z6497,Z2722,Z2722⟩⟩,⟨⟨Z296,Z4208,(R (R Z7647 u28 28) u104 104),Z296⟩,⟨(R u57 Z1248 57),Z5018,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨(R u57 Z2943 57),Z6756,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z493,(R (R Z4510 u63 63) u127 127),(R Z7843 u104 104),Z493⟩,⟨Z1499,(R Z5283 u107 107),Z1499,Z1499⟩,⟨Z2258,(R Z5835 u109 109),Z2258,Z2258⟩,⟨Z3326,(R Z6875 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1734,(R (R Z5507 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2479 u16 16) u64 64),Z6100,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3614,Z7033,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R (R Z7357 u28 28) u104 104),(R u65 Z66 65)⟩,⟨(R u82 Z1109 82),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1897,(R Z5668 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6572,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4334 u107 107),Z7704,(R u71 Z327 71)⟩,⟨Z1353,(R Z5047 u117 117),Z1353,Z1353⟩,⟨Z2151,(R (R (R Z5760 u63 63) u107 107) u127 127),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,Z4578,Z550,Z550⟩,⟨Z1580,(R (R Z5306 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2294 u76 76),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,Z6901,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4748 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1756,(R (R Z5550 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7107,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3990 u76 76),Z7572,(R u20 Z158 20)⟩,⟨(R u7 Z1149 7),Z4966,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1956,Z5696,Z1956,Z1956⟩,⟨Z2857,Z6672,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),(R Z4390 u109 109),(R (R Z7749 u28 28) u104 104),(R u71 Z363 71)⟩,⟨Z1378,Z5235,Z1378,Z1378⟩,⟨(R Z2183 u122 122),(R (R Z5782 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6832,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z625,(R (R (R Z4618 u63 63) u107 107) u127 127),Z625,Z625⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5440,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2362 62),Z5910,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,Z6959,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,(R (R Z5585 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2652,Z6264,Z2652,Z2652⟩,⟨Z3715,Z7185,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7261,(R u1 Z18 1)⟩,⟨Z969,(R Z4847 u76 76),Z969,Z969⟩,⟨Z1829,(R Z5625 u109 109),Z1829,Z1829⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6456 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z265,(R Z4092 u109 109),Z7612,Z265⟩,⟨Z1217,(R (R Z5001 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u7 Z1995 7),(R Z5723 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2926 u116 116),Z6737,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4482 u109 109),(R Z7790 u104 104),(R Z461 u26 26)⟩,⟨Z1459,Z5265,Z1459,Z1459⟩,⟨Z2246,(R Z5814 u107 107),Z2246,Z2246⟩,⟨(R u126 Z3301 126),Z6856,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4680 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),Z6036,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3550,(R Z6995 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R Z7327 u104 104),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R (R Z4870 u76 76) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5656,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2735,Z6512,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),Z7672,(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5027 u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2054,(R Z5747 u117 117),Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z6760,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z500,Z4536,Z500,Z500⟩,⟨(R u62 Z1515 62),(R Z5290 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2262,(R (R Z5842 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5517 u117 117),Z1740,Z1740⟩,⟨(R u80 Z2490 80),Z6124,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3619,Z7042,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7364,(R u65 Z70 65)⟩,⟨(R u82 Z1121 82),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5678 u107 107),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z6592,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4348,(R Z7723 u104 104),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2161,Z5768,Z2161,Z2161⟩,⟨(R u57 Z3022 57),(R Z6813 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4586 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1585,Z5310,Z1585,Z1585⟩,⟨Z2310,(R Z5863 u117 117),Z2310,Z2310⟩,⟨Z3388,Z6911,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4774 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1760,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1760,Z1760⟩,⟨(R u82 Z2593 82),(R Z6196 u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4008 u76 76),Z7581,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z4976,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1968,(R (R Z5701 u63 63) u127 127),Z1968,Z1968⟩,⟨(R Z2874 u117 117),Z6708,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z387,Z4412,(R (R Z7754 u28 28) u104 104),Z387⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨(R Z2188 u122 122),(R (R Z5787 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6838,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4636 u109 109) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1638 80),(R Z5450 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2368 62),Z5960,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,Z6963,Z3446,Z3446⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4826 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1813 u107 107),Z5592,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,Z6280,Z2658,Z2658⟩,⟨Z3722,Z7223,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z7267 u104 104),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6472,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z270,Z4112,Z7622,Z270⟩,⟨Z1228,Z5006,Z1228,Z1228⟩,⟨(R u71 Z2018 71),(R Z5729 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6743 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u90 Z472 90),Z4491,Z7799,(R u90 Z472 90)⟩,⟨Z1470,Z5270,Z1470,Z1470⟩,⟨Z2250,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3305 126),Z6863,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5496,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6059,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3579,Z7003,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z7335,(R u1 Z39 1)⟩,⟨Z1079,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z1079,Z1079⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨Z2772,Z6532,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4251 u63 63) u127 127),(R Z7691 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5034 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),(R Z6769 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z517,(R (R Z4551 u63 63) u127 127),Z517,Z517⟩,⟨Z1554,Z5296,Z1554,Z1554⟩,⟨Z2280,(R (R Z5851 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3353,(R Z6891 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z787 80),Z4724,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1746,Z5522,Z1746,Z1746⟩,⟨Z2507,Z6136,Z2507,Z2507⟩,⟨Z3635,Z7056,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R Z7378 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z4925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R Z5685 u109 109),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6620,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4358,(R Z7734 u28 28),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),Z5210,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u121 Z3046 121),Z6818,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,(R Z4598 u107 107),Z602,Z602⟩,⟨(R Z1601 u127 127),Z5420,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2319,(R (R Z5868 u63 63) u127 127),Z2319,Z2319⟩,⟨Z3415,Z6921,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z830 1),(R Z4781 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1764,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1764,Z1764⟩,⟨Z2613,(R Z6216 u104 104),Z2613,Z2613⟩,⟨Z3690,Z7146,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R Z4024 u76 76),(R Z7589 u28 28),Z194⟩,⟨(R u71 Z1172 71),Z4981,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1973 u104 104),Z5705,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,Z6718,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4420 u63 63) u127 127),(R (R Z7760 u28 28) u104 104),(R u65 Z415 65)⟩,⟨Z1392,(R Z5249 u107 107),Z1392,Z1392⟩,⟨Z2200,(R (R Z5793 u107 107) u109 109),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,(R (R (R Z4645 u63 63) u109 109) u127 127),Z652,Z652⟩,⟨(R u80 Z1649 80),(R Z5456 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2391 126),Z5984,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,Z6971,Z3456,Z3456⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4832 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1817 u107 107),Z5601,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2662 u116 116),Z6404,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3733,Z7235,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7249 u28 28),(R u1 Z6 1)⟩,⟨Z943,(R (R Z4840 u76 76) u107 107),Z943,Z943⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨(R u52 Z2668 52),Z6424,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7594 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1193 20),Z4992,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1981 7),Z5711,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2890 52),Z6724,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4466 u63 63) u127 127),(R Z7771 u104 104),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),Z5256,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2210,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2210,Z2210⟩,⟨(R u126 Z3195 126),Z6848,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4656,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),Z5471,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6004,Z2402,Z2402⟩,⟨Z3519,(R Z6977 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7289,(R u65 Z27 65)⟩,⟨Z1044,(R Z4863 u76 76),Z1044,Z1044⟩,⟨(R u52 Z1838 52),(R (R Z5646 u63 63) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6493 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z293,Z4194,Z7637,Z293⟩,⟨(R Z1233 u84 84),Z5014,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2024 u104 104),Z5736,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2940 57),Z6753,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4502,Z7827,(R u90 Z485 90)⟩,⟨(R Z1496 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2255,(R (R Z5832 u109 109) u117 117),Z2255,Z2255⟩,⟨Z3320,(R Z6869 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),Z4700,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z5503 u117 117),Z1724,Z1724⟩,⟨Z2459,Z6080,Z2459,Z2459⟩,⟨Z3609,Z7023,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7349,(R u65 Z63 65)⟩,⟨Z1105,(R Z4891 u76 76),Z1105,Z1105⟩,⟨Z1893,Z5665,Z1893,Z1893⟩,⟨(R u62 Z2783 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4328,Z7698,(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5040,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),(R (R Z5757 u107 107) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6778,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4566,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1577 u63 63),(R (R Z5302 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5856 u63 63) u127 127),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,(R Z6896 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4730 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1753,(R Z5534 u109 109),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6168,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z7100,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u107 107),(R Z7568 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z4954,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1946,Z5693,Z1946,Z1946⟩,⟨(R Z2849 u63 63),Z6652,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4368 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),(R u7 Z344 7)⟩,⟨Z1375,Z5232,Z1375,Z1375⟩,⟨Z2175,(R (R Z5778 u63 63) u127 127),Z2175,Z2175⟩,⟨Z3104,Z6826,Z3104,Z3104⟩⟩,⟨⟨Z620,(R Z4610 u107 107),Z620,Z620⟩,⟨Z1606,Z5428,Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z5890,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6926,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4804 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5580 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2630,Z6252,Z2630,Z2630⟩,⟨Z3710,Z7171,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7254 u28 28),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z4844 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1826 52),(R Z5618 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2672 52),Z6448,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z247,Z4076,Z7601,Z247⟩,⟨Z1206,Z4997,Z1206,Z1206⟩,⟨(R u7 Z1990 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2908,Z6730,Z2908,Z2908⟩⟩,⟨⟨Z436,Z4472,Z7778,Z436⟩,⟨Z1450,Z5261,Z1450,Z1450⟩,⟨Z2243,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2243,Z2243⟩,⟨(R u126 Z3202 126),Z6852,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z685,(R (R Z4671 u63 63) u127 127),Z685,Z685⟩,⟨(R u65 Z1689 65),(R Z5479 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z6020,Z2423,Z2423⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,Z7323,(R u65 Z31 65)⟩,⟨Z1051,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1051,Z1051⟩,⟨Z1859,(R (R Z5652 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2723,Z6500,Z2723,Z2723⟩⟩,⟨⟨Z297,Z4214,(R Z7648 u28 28),Z297⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5019,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2047,Z5741,Z2047,Z2047⟩,⟨(R u57 Z2945 57),Z6757,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z494,Z4516,(R Z7845 u104 104),Z494⟩,⟨(R u62 Z1504 62),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2259,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2259,Z2259⟩,⟨Z3328,Z6878,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4708 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1735,(R (R Z5508 u63 63) u127 127),Z1735,Z1735⟩,⟨(R (R Z2480 u16 16) u64 64),Z6104,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3615,Z7037,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3863,(R Z7358 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1112,(R (R Z4898 u76 76) u117 117),Z1112,Z1112⟩,⟨Z1898,Z5670,Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6576,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4338 u109 109),Z7708,(R u71 Z328 71)⟩,⟨Z1358,Z5048,Z1358,Z1358⟩,⟨Z2157,(R Z5761 u109 109),Z2157,Z2157⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4580,Z555,Z555⟩,⟨Z1581,(R Z5307 u117 117),Z1581,Z1581⟩,⟨Z2299,Z5860,Z2299,Z2299⟩,⟨Z3384,Z6905,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1757,(R (R Z5551 u107 107) u109 109),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,Z7119,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3991 u76 76),Z7577,(R u20 Z161 20)⟩,⟨(R u71 Z1158 71),Z4967,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,(R (R Z5697 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2858,(R Z6680 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4392 u109 109),(R Z7750 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1384,(R Z5238 u107 107),Z1384,Z1384⟩,⟨(R Z2185 u122 122),(R Z5783 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6834 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z626,(R (R (R Z4619 u63 63) u107 107) u127 127),Z626,Z626⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5442 u63 63) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2364 62),Z5918,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z6960,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R Z4814 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R (R Z5586 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2655,Z6268,Z2655,Z2655⟩,⟨Z3716,Z7216,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7262,(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u52 Z1830 52),(R Z5630 u109 109),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6460,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z267,Z4102,(R Z7613 u104 104),Z267⟩,⟨Z1222,Z5002,Z1222,Z1222⟩,⟨(R u7 Z1996 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6738 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z462,(R Z4484 u109 109),Z7791,Z462⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨Z2247,(R (R (R Z5815 u63 63) u107 107) u127 127),Z2247,Z2247⟩,⟨(R u126 Z3302 126),Z6857,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z693 80),Z4682,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6040,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3572,(R (R Z6996 u28 28) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z7332,Z35⟩,⟨(R Z1074 u117 117),(R (R Z4873 u76 76) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1868 u116 116),Z5657,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2740,(R Z6513 u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z308 7),Z4244,(R Z7688 u28 28),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,(R Z5748 u117 117),Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z6761,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z503,(R Z4540 u117 117),Z503,Z503⟩,⟨(R u62 Z1516 62),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2264,Z5844,Z2264,Z2264⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5518,Z1741,Z1741⟩,⟨(R u80 Z2493 80),Z6127,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3620,(R Z7043 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3873,Z7366,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1126 u94 94),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),Z6600,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4350,Z7727,(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5054,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2162,Z5769,Z2162,Z2162⟩,⟨(R u57 Z3032 57),Z6814,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4587 u63 63) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1590,(R (R Z5311 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2313,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2313,Z2313⟩,⟨Z3390,(R Z6912 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z4775 u76 76) u107 107),Z811,Z811⟩,⟨Z1761,(R Z5561 u109 109),Z1761,Z1761⟩,⟨(R u82 Z2596 82),Z6200,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3672,(R Z7134 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4012 u76 76),Z7584,(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),Z4977,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,(R Z5702 u117 117),Z1969,Z1969⟩,⟨(R (R Z2875 u117 117) u127 127),Z6713,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R Z7755 u28 28),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5246 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2194,(R (R Z5788 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3124,(R Z6839 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z649 u109 109),(R Z4640 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1639,Z5451,Z1639,Z1639⟩,⟨(R u126 Z2386 126),Z5964,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z6964,Z3449,Z3449⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4828 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1814,Z5595,Z1814,Z1814⟩,⟨Z2659,Z6281,Z2659,Z2659⟩,⟨Z3725,Z7224,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,Z7275,(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4859 u76 76) u107 107),Z1023,Z1023⟩,⟨(R u52 Z1834 52),(R Z5634 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2680 52),(R Z6476 u104 104),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z271,Z4114,Z7627,Z271⟩,⟨(R Z1229 u84 84),(R Z5008 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),Z6745,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z473,Z4494,(R Z7808 u104 104),Z473⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨Z2251,(R Z5825 u109 109),Z2251,Z2251⟩,⟨(R u126 Z3306 126),(R Z6864 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4691 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6060,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3589,Z7005,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R Z7338 u104 104),(R u1 Z40 1)⟩,⟨(R Z1098 u18 18),(R Z4884 u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1876,Z5661,Z1876,Z1876⟩,⟨(R u62 Z2774 62),(R Z6533 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4252 u63 63) u127 127),(R Z7693 u28 28),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z6770,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z519,(R (R Z4552 u63 63) u127 127),Z519,Z519⟩,⟨Z1555,(R (R Z5297 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2282,(R (R Z5852 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4725 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6144,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7062,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R Z7383 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4933 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1928,Z1928⟩,⟨(R Z2821 u117 117),Z6628,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R (R Z7736 u28 28) u104 104),(R u7 Z337 7)⟩,⟨Z1369,Z5219,Z1369,Z1369⟩,⟨Z2167,(R (R Z5773 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u121 Z3048 121),(R Z6819 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R Z4600 u107 107),Z605,Z605⟩,⟨(R Z1602 u127 127),(R Z5422 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2320,(R Z5869 u117 117),Z2320,Z2320⟩,⟨Z3420,(R Z6922 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4782 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1765,(R (R Z5571 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u52 Z2619 52),Z6224,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3691,(R Z7147 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4030 u76 76),(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z4988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2881,Z6719,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z418 65),Z4432,(R (R Z7762 u28 28) u104 104),(R u65 Z418 65)⟩,⟨Z1393,(R Z5250 u109 109),Z1393,Z1393⟩,⟨Z2202,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z2202,Z2202⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z657,(R (R (R Z4646 u63 63) u109 109) u127 127),Z657,Z657⟩,⟨(R u80 Z1651 80),Z5462,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2393 126),Z5988,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z4835 u76 76),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1818,Z5603,Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6408,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3735,Z7239,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R Z7250 u28 28),(R u1 Z7 1)⟩,⟨Z958,(R (R Z4841 u76 76) u109 109),Z958,Z958⟩,⟨Z1823,Z5611,Z1823,Z1823⟩,⟨(R u52 Z2669 52),Z6428,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1195 20),(R Z4994 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1984 7),(R Z5713 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2891 52),Z6725,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4467 u63 63) u127 127),Z7772,(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5257 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2212,(R Z5804 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3197 126),Z6849,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4660 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),(R (R Z5472 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2405,Z6008,Z2405,Z2405⟩,⟨Z3524,Z6978,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7291,(R u65 Z28 65)⟩,⟨Z1046,(R (R Z4864 u76 76) u117 117),Z1046,Z1046⟩,⟨Z1846,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1846,Z1846⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z6495 u28 28),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z294,Z4204,(R Z7644 u28 28),Z294⟩,⟨(R Z1234 u84 84),Z5015,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2041,(R (R Z5737 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z6754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4506,(R Z7833 u104 104),(R u90 Z486 90)⟩,⟨(R Z1497 u94 94),(R Z5278 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2256,(R (R Z5833 u109 109) u117 117),Z2256,Z2256⟩,⟨Z3321,Z6871,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4704,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1726,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1726,Z1726⟩,⟨(R Z2475 u64 64),(R Z6084 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7024,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3859,(R Z7354 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1106,(R (R (R Z4893 u63 63) u76 76) u127 127),Z1106,Z1106⟩,⟨Z1894,Z5666,Z1894,Z1894⟩,⟨(R u62 Z2786 62),(R Z6560 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R Z7700 u104 104),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5041 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5758 u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6806,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4570,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1578 u63 63),(R Z5303 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5857 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3376,Z6898,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4731 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1754,(R (R Z5541 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,Z7569,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z4963,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1948,(R Z5694 u117 117),Z1948,Z1948⟩,⟨(R Z2850 u63 63),(R Z6656 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4376,(R Z7745 u28 28),(R u71 Z361 71)⟩,⟨Z1376,Z5233,Z1376,Z1376⟩,⟨Z2177,(R Z5779 u117 117),Z2177,Z2177⟩,⟨Z3107,(R Z6829 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z621,(R Z4612 u107 107),Z621,Z621⟩,⟨Z1608,(R (R Z5430 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u62 Z2358 62),Z5902,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6928,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R Z4808 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z5581 u117 117),Z1790,Z1790⟩,⟨Z2632,(R Z6256 u28 28),Z2632,Z2632⟩,⟨Z3712,Z7175,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R Z7256 u28 28),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z4845 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z5622 u107 107),Z1827,Z1827⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6452,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z262,Z4080,Z7602,Z262⟩,⟨Z1210,Z4999,Z1210,Z1210⟩,⟨(R u7 Z1992 7),(R (R Z5717 u107 107) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2913,Z6731,Z2913,Z2913⟩⟩,⟨⟨Z440,Z4475,Z7779,Z440⟩,⟨Z1455,Z5262,Z1455,Z1455⟩,⟨Z2244,(R (R Z5811 u107 107) u117 117),Z2244,Z2244⟩,⟨(R u126 Z3207 126),Z6853,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,(R (R Z4672 u63 63) u127 127),Z687,Z687⟩,⟨(R u65 Z1692 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),Z6028,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3534,Z6986,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7325,(R u65 Z32 65)⟩,⟨Z1054,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1054,Z1054⟩,⟨(R (R Z1865 u104 104) u116 116),Z5653,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z298,Z4216,(R Z7649 u28 28),Z298⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5020 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2052,(R (R Z5742 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z6758,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z496,(R Z4524 u109 109),Z7850,Z496⟩,⟨(R u62 Z1509 62),(R Z5285 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2260,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2260,Z2260⟩,⟨Z3335,Z6882,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R Z4712 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,Z5509,Z1738,Z1738⟩,⟨(R u80 Z2484 80),Z6108,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3616,Z7040,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z7359 u28 28),(R u65 Z68 65)⟩,⟨(R u82 Z1114 82),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1919 u109 109),(R (R Z5671 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2792 62),Z6580,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4340 u109 109),Z7714,(R u71 Z329 71)⟩,⟨Z1359,(R (R Z5050 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2159,(R (R Z5764 u109 109) u117 117),Z2159,Z2159⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z561,Z4582,Z561,Z561⟩,⟨Z1582,(R Z5308 u117 117),Z1582,Z1582⟩,⟨Z2304,(R (R Z5861 u63 63) u127 127),Z2304,Z2304⟩,⟨Z3385,(R Z6907 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z808 80),(R Z4771 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1758,(R Z5556 u107 107),Z1758,Z1758⟩,⟨Z2560,Z6191,Z2560,Z2560⟩,⟨Z3666,Z7124,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z163,(R Z4000 u76 76),(R Z7578 u28 28),Z163⟩,⟨(R u71 Z1161 71),Z4969,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1959,Z5699,Z1959,Z1959⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6688 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4402,(R Z7751 u28 28),(R u71 Z366 71)⟩,⟨Z1385,Z5241,Z1385,Z1385⟩,⟨(R Z2186 u122 122),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3120 u122 122),Z6835,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z628,(R (R (R Z4620 u63 63) u107 107) u127 127),Z628,Z628⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5443,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z5930,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z6961 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4818 u76 76) u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1797,Z5588,Z1797,Z1797⟩,⟨Z2656,Z6272,Z2656,Z2656⟩,⟨Z3718,(R Z7217 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7264,(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4849 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1831,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1831,Z1831⟩,⟨(R u52 Z2677 52),Z6464,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z268,(R Z4108 u117 117),Z7615,Z268⟩,⟨Z1223,(R Z5004 u109 109),Z1223,Z1223⟩,⟨(R u7 Z1997 7),(R Z5725 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u104 104),Z6739,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z464 u26 26),Z4486,Z7793,(R Z464 u26 26)⟩,⟨Z1464,(R (R Z5267 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2248,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2248,Z2248⟩,⟨(R u126 Z3303 126),(R Z6858 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4684,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6052,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3574,(R Z6997 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7333 u28 28),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),(R (R Z4874 u76 76) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5658,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2741,(R Z6516 u104 104),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R Z7689 u28 28),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),(R Z5029 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2056,Z2056⟩,⟨(R u121 Z2957 121),Z6763,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4548,Z514,Z514⟩,⟨(R u62 Z1520 62),(R Z5294 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2268,(R (R Z5846 u63 63) u127 127),Z2268,Z2268⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5519,Z1743,Z1743⟩,⟨(R u80 Z2499 80),Z6128,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3632,Z7044,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z7367,Z88⟩,⟨Z1129,Z4923,Z1129,Z1129⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5680 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6604,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4352,Z7729,(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R Z5055 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2163,(R Z5770 u117 117),Z2163,Z2163⟩,⟨(R u57 Z3033 57),Z6815,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4590 u107 107) u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1591,(R (R Z5312 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2316,Z5866,Z2316,Z2316⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z823 1),(R Z4777 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R (R Z5562 u109 109) u117 117),Z1762,Z1762⟩,⟨(R u82 Z2605 82),Z6208,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3675,Z7141,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4014 u76 76) u107 107),Z7585,(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z4978 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1971 u104 104),(R Z5703 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2876 u127 127),Z6714,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u63 63) u127 127),(R Z7756 u28 28),(R u1 Z392 1)⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨Z2196,(R (R Z5791 u107 107) u109 109),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4642 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u80 Z1640 80),Z5452,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2388 126),Z5968,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6965,Z3451,Z3451⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4829 u76 76) u107 107),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1815 u107 107),Z5596,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2660 u116 116),Z6284,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3727,(R Z7228 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7278 u104 104),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z4860 u76 76) u109 109),Z1032,Z1032⟩,⟨(R u52 Z1835 52),(R (R Z5637 u63 63) u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6480,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨Z288,Z4116,(R Z7633 u28 28),Z288⟩,⟨(R Z1230 u84 84),Z5009,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2021 71),Z5732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z6748,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4496,Z7822,(R u90 Z476 90)⟩,⟨Z1472,(R Z5273 u117 117),Z1472,Z1472⟩,⟨Z2252,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2252,Z2252⟩,⟨(R Z3315 u127 127),Z6865,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4692 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5499 u117 117),Z1706,Z1706⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6064 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3591,Z7010,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,Z7339,(R u1 Z42 1)⟩,⟨Z1100,(R Z4886 u76 76),Z1100,Z1100⟩,⟨Z1879,(R (R Z5662 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R Z6536 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4316,(R Z7694 u28 28),(R u71 Z320 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5036,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u57 Z2091 57),(R (R Z5753 u107 107) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),Z6772,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,(R Z4554 u107 107),Z531,Z531⟩,⟨Z1556,(R Z5299 u117 117),Z1556,Z1556⟩,⟨Z2285,(R Z5853 u117 117),Z2285,Z2285⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4727 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1750,Z5529,Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7095,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,Z7384,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z4934,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z5690,Z1931,Z1931⟩,⟨Z2825,Z6632,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R Z7737 u28 28),(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5221 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2169,(R Z5775 u117 117),Z2169,Z2169⟩,⟨(R u121 Z3059 121),Z6820,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z606,(R Z4602 u107 107),Z606,Z606⟩,⟨(R Z1603 u127 127),(R Z5423 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2348,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2348,Z2348⟩,⟨Z3422,Z6923,Z3422,Z3422⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1773,(R (R Z5576 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u52 Z2620 52),Z6232,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3696,(R Z7153 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4032 u76 76),(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z4989,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1975,(R (R Z5707 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u52 Z2884 52),Z6720,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4440 u109 109),(R Z7763 u28 28),(R u65 Z421 65)⟩,⟨(R u90 Z1421 90),Z5251,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2206,(R Z5796 u107 107),Z2206,Z2206⟩,⟨(R u62 Z3192 62),(R Z6844 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z658,(R (R (R Z4647 u63 63) u109 109) u127 127),Z658,Z658⟩,⟨(R u80 Z1652 80),(R (R Z5463 u63 63) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2394 126),(R Z5992 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z6974,Z3501,Z3501⟩⟩,⟨⟨Z917,(R (R (R Z4837 u63 63) u76 76) u127 127),Z917,Z917⟩,⟨Z1819,Z5606,Z1819,Z1819⟩,⟨(R Z2664 u116 116),(R Z6412 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3737,Z7244,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3753,(R (R Z7252 u28 28) u104 104),(R u1 Z11 1)⟩,⟨Z961,(R Z4842 u76 76),Z961,Z961⟩,⟨(R u52 Z1824 52),Z5614,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6432 u104 104),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4062,Z7598,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z4995,Z1197,Z1197⟩,⟨(R u7 Z1986 7),Z5714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2897 52),(R Z6726 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4470,Z7775,(R u65 Z430 65)⟩,⟨Z1447,Z5258,Z1447,Z1447⟩,⟨Z2213,(R Z5805 u107 107),Z2213,Z2213⟩,⟨(R u126 Z3198 126),Z6850,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z682 80),Z4668,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1672 1),(R (R Z5473 u107 107) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,(R Z6012 u104 104),Z2408,Z2408⟩,⟨Z3528,Z6979,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,Z7320,(R u65 Z29 65)⟩,⟨Z1047,(R Z4865 u76 76),Z1047,Z1047⟩,⟨Z1848,Z5650,Z1848,Z1848⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6496 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z295,Z4206,(R Z7645 u28 28),Z295⟩,⟨Z1235,(R Z5017 u117 117),Z1235,Z1235⟩,⟨Z2042,(R Z5739 u117 117),Z2042,Z2042⟩,⟨(R u57 Z2942 57),Z6755,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4508,Z7837,(R Z488 u76 76)⟩,⟨(R Z1498 u94 94),(R Z5282 u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2257,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2257,Z2257⟩,⟨Z3322,(R Z6874 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4706 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1729,Z5506,Z1729,Z1729⟩,⟨(R (R Z2477 u16 16) u64 64),Z6092,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3613,Z7026,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7356 u28 28),(R u65 Z65 65)⟩,⟨(R u82 Z1108 82),(R Z4895 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1895,Z5667,Z1895,Z1895⟩,⟨(R u62 Z2787 62),(R Z6568 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4332,Z7701,(R u71 Z326 71)⟩,⟨Z1352,(R (R Z5046 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2136,(R Z5759 u107 107),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6807,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,(R Z4576 u117 117),Z548,Z548⟩,⟨(R Z1579 u63 63),Z5304,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5858 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3380,Z6900,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4732 u63 63) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1755,Z5544,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6183,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z7103,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u76 76),Z7571,Z141⟩,⟨(R u7 Z1148 7),(R (R Z4965 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1949,Z5695,Z1949,Z1949⟩,⟨(R Z2851 u63 63),Z6664,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4380,(R Z7747 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1377,(R (R Z5234 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2180,Z5780,Z2180,Z2180⟩,⟨Z3116,Z6830,Z3116,Z3116⟩⟩,⟨⟨Z623,(R Z4614 u107 107),Z623,Z623⟩,⟨(R (R Z1628 u28 28) u64 64),Z5431,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z5906,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,Z6929,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z853 65),(R Z4811 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1791,Z1791⟩,⟨Z2651,Z6260,Z2651,Z2651⟩,⟨Z3713,Z7179,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,Z7258,(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z4846 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u52 Z1828 52),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2674 52),(R Z6453 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z263,(R Z4086 u107 107),Z7604,Z263⟩,⟨Z1212,Z5000,Z1212,Z1212⟩,⟨(R u7 Z1993 7),(R Z5718 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6735,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z453,(R Z4478 u107 107),(R Z7787 u104 104),Z453⟩,⟨Z1458,(R Z5264 u117 117),Z1458,Z1458⟩,⟨Z2245,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2245,Z2245⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6855,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4676,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z6032,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3545,(R Z6993 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z7326,(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z4869 u76 76) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1866 u104 104),(R Z5654 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2732,Z6508,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z302 7),(R Z4224 u109 109),Z7654,(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5022 u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2053,Z5744,Z2053,Z2053⟩,⟨(R u121 Z2954 121),(R Z6759 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z499,Z4528,Z499,Z499⟩,⟨(R u62 Z1510 62),(R (R Z5288 u109 109) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2261,Z5840,Z2261,Z2261⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R Z4716 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,Z5511,Z1739,Z1739⟩,⟨(R u80 Z2487 80),Z6120,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3618,Z7041,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3866,Z7363,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1115 82),(R Z4901 u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1920 u117 117),(R Z5673 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2809 126),(R Z6584 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4344,Z7719,(R u71 Z330 71)⟩,⟨Z1360,(R Z5051 u117 117),Z1360,Z1360⟩,⟨Z2160,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2160,Z2160⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4584,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1584,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1584,Z1584⟩,⟨Z2308,(R (R Z5862 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3386,Z6909,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4772 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1759,(R Z5557 u107 107),Z1759,Z1759⟩,⟨(R Z2585 u18 18),Z6192,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3668,(R Z7128 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z180,(R Z4002 u76 76),Z7579,Z180⟩,⟨(R u71 Z1163 71),(R Z4975 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1960,Z5700,Z1960,Z1960⟩,⟨(R (R Z2873 u117 117) u127 127),Z6692,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4408 u117 117),(R Z7753 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1387,Z5244,Z1387,Z1387⟩,⟨(R Z2187 u122 122),Z5786,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6836,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z631,(R Z4624 u109 109),Z631,Z631⟩,⟨Z1637,(R Z5445 u107 107),Z1637,Z1637⟩,⟨(R u62 Z2367 62),Z5956,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,Z6962,Z3445,Z3445⟩⟩,⟨⟨(R u82 Z897 82),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1803,(R Z5589 u107 107),Z1803,Z1803⟩,⟨Z2657,(R Z6276 u104 104),Z2657,Z2657⟩,⟨Z3719,Z7218,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7266,(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4853 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u52 Z1832 52),Z5632,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2678 52),Z6468,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z269,Z4110,Z7617,Z269⟩,⟨Z1224,Z5005,Z1224,Z1224⟩,⟨(R u71 Z2016 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6741,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R Z466 u26 26),Z4490,(R Z7798 u104 104),(R Z466 u26 26)⟩,⟨Z1469,(R Z5268 u107 107),Z1469,Z1469⟩,⟨Z2249,(R Z5821 u109 109),Z2249,Z2249⟩,⟨(R u126 Z3304 126),Z6859,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6056,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3575,(R Z6998 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7334,(R u1 Z37 1)⟩,⟨Z1076,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z1076,Z1076⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5659 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2744,Z6524,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4250 u63 63) u127 127),(R Z7690 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5033 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z6767,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z515,(R (R Z4550 u63 63) u127 127),Z515,Z515⟩,⟨Z1553,Z5295,Z1553,Z1553⟩,⟨Z2279,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2279,Z2279⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4722,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R (R Z5520 u63 63) u127 127),Z1744,Z1744⟩,⟨(R Z2501 u104 104),(R Z6132 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3633,Z7049,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,Z7371,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z5684 u109 109),Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6616,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R Z4356 u117 117),(R Z7733 u28 28),Z334⟩,⟨(R Z1365 u28 28),(R (R Z5056 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2164,Z5771,Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6817,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R Z4594 u107 107),Z599,Z599⟩,⟨Z1600,Z5419,Z1600,Z1600⟩,⟨Z2318,(R (R Z5867 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z828 1),(R Z4778 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,(R Z5563 u109 109),Z1763,Z1763⟩,⟨(R (R Z2607 u116 116) u122 122),Z6212,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3689,Z7144,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4022 u76 76),(R Z7588 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z4979,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1972 u104 104),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6715,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4419 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R u1 Z398 1)⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2198,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4644 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1641,(R (R Z5453 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u126 Z2390 126),Z5980,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,Z6967,Z3454,Z3454⟩⟩,⟨⟨(R u82 Z909 82),(R Z4831 u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1816 u107 107),(R (R Z5597 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2661 u116 116),Z6292,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3732,Z7232,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z7280,(R u65 Z25 65)⟩,⟨Z1038,(R Z4861 u76 76),Z1038,Z1038⟩,⟨Z1836,(R (R Z5642 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6484,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z291,(R (R Z4119 u63 63) u127 127),Z7634,Z291⟩,⟨(R Z1231 u84 84),(R (R Z5011 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5734 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),Z6751,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4498 u117 117),(R Z7823 u104 104),(R u90 Z483 90)⟩,⟨Z1487,Z5274,Z1487,Z1487⟩,⟨Z2253,(R (R Z5828 u109 109) u117 117),Z2253,Z2253⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R Z4696 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3594,Z7018,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,Z7340,(R u1 Z44 1)⟩,⟨(R Z1102 u18 18),(R Z4887 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1885,(R Z5663 u107 107),Z1885,Z1885⟩,⟨(R u62 Z2780 62),(R Z6544 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R Z7696 u28 28),(R u71 Z321 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5038 u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u57 Z2095 57),(R Z5754 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6773,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4560 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1564,Z5300,Z1564,Z1564⟩,⟨(R Z2289 u107 107),Z5854,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4728 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1751,Z5530,Z1751,Z1751⟩,⟨(R u57 Z2518 57),(R Z6152 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R Z7391 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨Z2826,(R Z6636 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4366 u63 63) u127 127),(R Z7738 u28 28),(R u7 Z340 7)⟩,⟨Z1373,Z5222,Z1373,Z1373⟩,⟨Z2171,Z5776,Z2171,Z2171⟩,⟨Z3071,Z6822,Z3071,Z3071⟩⟩,⟨⟨Z609,(R Z4603 u107 107),Z609,Z609⟩,⟨(R Z1604 u127 127),Z5426,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2351 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,Z6924,Z3424,Z3424⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4801 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1779,(R Z5577 u117 117),Z1779,Z1779⟩,⟨(R u52 Z2623 52),Z6244,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3707,Z7154,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4036 u76 76) u117 117),(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z4990 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z1976 u104 104),(R Z5709 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u52 Z2885 52),Z6722,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4452,(R Z7767 u28 28),(R u65 Z422 65)⟩,⟨(R u90 Z1424 90),Z5253,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2207,(R Z5799 u107 107),Z2207,Z2207⟩,⟨(R u62 Z3193 62),(R Z6845 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1654 u94 94),(R Z5464 u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2396 u109 109),Z5996,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,Z6975,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z922 20),(R Z4838 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1820,(R (R Z5607 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3738,Z7245,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39651 ok39651)
